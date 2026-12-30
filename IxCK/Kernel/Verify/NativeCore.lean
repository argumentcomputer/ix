module

public import IxCK.Kernel.Checker.Native
public import IxCK.Kernel.Verify.NativeTypes
public import IxCK.Kernel.Verify.FinalEnv
public import IxCK.Kernel.Verify.CoreFast
public import IxCK.Kernel.Verify.PropRead
public import IxCK.Kernel.Verify.Rules.StoreClosed
public import IxCK.Kernel.Rules.Derived
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Rules.Annot
import all IxCK.Kernel.Verify.Level

set_option linter.unusedSimpArgs false

public section

/-!
# Soundness of `Native` Core Engine (`whnf`, `infer`, `defeq`, `annotate`)

Proves direct soundness of all three mutual blocks of `IxCK/Kernel/Checker/Native.lean`
into `Ix.Kernel.Rules.{Red,Infer,DefEq,Certs,DefEqList,EtaProjCerts,Annot}`, preserving
`HExpr.Wf`, `constsResolve env = true`, and `CheckCache.Ok env` across every cache probe,
cache insert, telescope batch, delayed substitution, and `InternCache` hash-consing step.
-/

namespace Ix.Kernel

open Ix.Kernel.Rules

/-! ## Section 1: Basic `Rules`, spine, and classifier lemmas over `HExpr` -/

theorem Rules.Infer.toIO {md : Mode} {env : Env md} :
    ∀ {g : Grade} {d : Nat} {e t : Expr md}, Infer env g d e t → Infer env .io d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const hf ht hl => .const hf ht hl
  | _, _, _, _, .natLit h => .natLit h
  | _, _, _, _, .strLit h => .strLit h
  | _, _, _, _, .forallE hty hrty hb hrb hpw =>
    .forallE hty.toIO hrty hb.toIO hrb hpw
  | _, _, _, _, .lam _ _ hb hpw h1 h2 h3 =>
    .lam (s := .sort .zero) (u := .zero) (fun h => nomatch h) (fun h => nomatch h) hb.toIO hpw h1 h2 h3
  | _, _, _, _, .lamPW _ _ hb hnone hpw =>
    .lamPW (s := .sort .zero) (u := .zero) (fun h => nomatch h) (fun h => nomatch h) hb.toIO hnone hpw
  | _, _, _, _, .app hf hrf ha hde =>
    .app hf.toIO hrf ha.toIO hde
  | _, _, _, _, .appSkip hf hrf hnev =>
    .appSkip hf.toIO hrf hnev
  | _, _, _, _, .proj hp hr hfn hfp hlen hlus hfire =>
    .proj hp.toIO hr hfn hfp hlen hlus hfire

theorem hListRevFast_eq {md : Mode} (xs : List (HExpr md)) : hListRevFast xs = xs.reverse := by
  unfold hListRevFast
  cases xs with
  | nil => rfl
  | cons x0 r0 =>
    cases r0 with
    | nil => rfl
    | cons x1 r1 => rfl

theorem hGetAppFn_spec {md : Mode} : ∀ {e : HExpr md}, e.Wf →
    (hGetAppFn e).Wf ∧ (hGetAppFn e).toExpr = e.toExpr.getAppFn
  | .app _ _ f _, he => by
    obtain ⟨hf, _⟩ := he.inv_app
    exact hGetAppFn_spec (e := f) hf
  | .bvar _ _ _, he | .fvar _ _ _ _, he | .sort _ _ _, he | .const _ _ _ _, he
  | .lam _ _ _ _ _, he | .forallE _ _ _ _ _, he | .letE _ _ _ _ _ _, he
  | .lit _ _ _, he | .proj _ _ _ _ _, he => ⟨he, rfl⟩

theorem hGetAppArgsAcc_spec {md : Mode} :
    ∀ {e : HExpr md} {acc : List (HExpr md)}, e.Wf → (∀ a ∈ acc, a.Wf) →
      (∀ a ∈ hGetAppArgsAcc e acc, a.Wf) ∧
      (hGetAppArgsAcc e acc).map HExpr.toExpr = e.toExpr.getAppArgs ++ acc.map HExpr.toExpr
  | .app _ _ f a, acc, he, hacc => by
    obtain ⟨hf, ha⟩ := he.inv_app
    have hacc' : ∀ x ∈ a :: acc, x.Wf := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hmem; exact ha; exact hacc x hmem
    obtain ⟨hwf, hto⟩ := hGetAppArgsAcc_spec (e := f) hf hacc'
    refine ⟨hwf, ?_⟩
    rw [hGetAppArgsAcc, hto]
    simp [HExpr.toExpr, Expr.getAppArgs, List.append_assoc]
  | .bvar _ _ _, acc, _, hacc | .fvar _ _ _ _, acc, _, hacc | .sort _ _ _, acc, _, hacc
  | .const _ _ _ _, acc, _, hacc | .lam _ _ _ _ _, acc, _, hacc | .forallE _ _ _ _ _, acc, _, hacc
  | .letE _ _ _ _ _ _, acc, _, hacc | .lit _ _ _, acc, _, hacc | .proj _ _ _ _ _, acc, _, hacc =>
    ⟨hacc, by simp [hGetAppArgsAcc, HExpr.toExpr, Expr.getAppArgs]⟩

theorem hGetAppArgs_spec {md : Mode} {e : HExpr md} (he : e.Wf) :
    (∀ a ∈ hGetAppArgs e, a.Wf) ∧ (hGetAppArgs e).map HExpr.toExpr = e.toExpr.getAppArgs := by
  obtain ⟨hwf, hto⟩ := hGetAppArgsAcc_spec he (acc := []) (fun _ h => nomatch h)
  exact ⟨hwf, by simpa [hGetAppArgs] using hto⟩

theorem hNumArgsAcc_eq {md : Mode} :
    ∀ (e : HExpr md) (n : Nat), hNumArgsAcc e n = e.toExpr.getAppArgs.length + n
  | .app _ _ f _, n => by
    simp only [hNumArgsAcc, hNumArgsAcc_eq f (n + 1), HExpr.toExpr, Expr.getAppArgs,
      List.length_append, List.length_singleton]
    omega
  | .bvar _ _ _, n | .fvar _ _ _ _, n | .sort _ _ _, n | .const _ _ _ _, n
  | .lam _ _ _ _ _, n | .forallE _ _ _ _ _, n | .letE _ _ _ _ _ _, n
  | .lit _ _ _, n | .proj _ _ _ _ _, n => by
    simp [hNumArgsAcc, HExpr.toExpr, Expr.getAppArgs]

theorem hNumArgs_eq {md : Mode} (e : HExpr md) : hNumArgs e = e.toExpr.getAppArgs.length := by
  simp [hNumArgs, hNumArgsAcc_eq]

theorem hCollectAppSpineAcc_spec {md : Mode} :
    ∀ {e : HExpr md} {acc : List (HExpr md)}, e.Wf → (∀ a ∈ acc, a.Wf) →
      let sp := hCollectAppSpineAcc e acc
      sp.fn.Wf ∧ (∀ a ∈ sp.args, a.Wf) ∧
      sp.fn.toExpr = e.toExpr.getAppFn ∧
      sp.args.map HExpr.toExpr = e.toExpr.getAppArgs ++ acc.map HExpr.toExpr
  | .app _ _ f a, acc, he, hacc => by
    obtain ⟨hf, ha⟩ := he.inv_app
    have hacc' : ∀ x ∈ a :: acc, x.Wf := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hmem; exact ha; exact hacc x hmem
    obtain ⟨hfw, haw, hft, hat⟩ := hCollectAppSpineAcc_spec (e := f) hf hacc'
    refine ⟨hfw, haw, hft, ?_⟩
    simp only [hCollectAppSpineAcc, HExpr.toExpr, Expr.getAppArgs, List.append_assoc,
      List.singleton_append] at hat ⊢
    exact hat
  | .bvar _ _ _, acc, he, hacc | .fvar _ _ _ _, acc, he, hacc | .sort _ _ _, acc, he, hacc
  | .const _ _ _ _, acc, he, hacc | .lam _ _ _ _ _, acc, he, hacc | .forallE _ _ _ _ _, acc, he, hacc
  | .letE _ _ _ _ _ _, acc, he, hacc | .lit _ _ _, acc, he, hacc | .proj _ _ _ _ _, acc, he, hacc =>
    ⟨he, hacc, rfl, by simp [hCollectAppSpineAcc, HExpr.toExpr, Expr.getAppArgs]⟩

theorem hCollectAppSpineRev_spec {md : Mode} :
    ∀ {e : HExpr md}, e.Wf →
      let sp := hCollectAppSpineRev e
      sp.fn.Wf ∧ (∀ a ∈ sp.argsRev, a.Wf) ∧
      sp.fn.toExpr = e.toExpr.getAppFn ∧
      sp.argsRev.map HExpr.toExpr = e.toExpr.getAppArgs.reverse
  | .app _ _ f a, he => by
    obtain ⟨hf, ha⟩ := he.inv_app
    obtain ⟨hfw, haw, hft, hat⟩ := hCollectAppSpineRev_spec (e := f) hf
    refine ⟨hfw, ?_, hft, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact ha; exact haw x hm
    · simp only [hCollectAppSpineRev, HExpr.toExpr, Expr.getAppArgs, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons,
        hat]
  | .bvar _ _ _, he | .fvar _ _ _ _, he | .sort _ _ _, he | .const _ _ _ _, he
  | .lam _ _ _ _ _, he | .forallE _ _ _ _ _, he | .letE _ _ _ _ _ _, he
  | .lit _ _ _, he | .proj _ _ _ _ _, he =>
    ⟨he, (fun _ h => nomatch h), rfl, rfl⟩

theorem hCollectAppSpineArrGo_spec {md : Mode} :
    ∀ {e : HExpr md} {acc : Array (HExpr md)}, e.Wf → (∀ a ∈ acc.toList, a.Wf) →
      let sp := hCollectAppSpineArrGo e acc
      sp.fn.Wf ∧ (∀ a ∈ sp.argsRev.toList, a.Wf) ∧
      sp.fn.toExpr = e.toExpr.getAppFn ∧
      sp.argsRev.toList.map HExpr.toExpr = acc.toList.map HExpr.toExpr ++ e.toExpr.getAppArgs.reverse
  | .app _ _ f a, acc, he, hacc => by
    obtain ⟨hf, ha⟩ := he.inv_app
    have hacc' : ∀ x ∈ (acc.push a).toList, x.Wf := by
      intro x hx; rw [Array.toList_push] at hx
      rcases List.mem_append.mp hx with hm | hm
      · exact hacc x hm
      · rw [List.mem_singleton.mp hm]; exact ha
    obtain ⟨hfw, haw, hft, hat⟩ := hCollectAppSpineArrGo_spec (e := f) (acc := acc.push a) hf hacc'
    refine ⟨hfw, haw, hft, ?_⟩
    simpa [hCollectAppSpineArrGo, Array.toList_push, List.map_append, List.append_assoc,
      HExpr.toExpr, Expr.getAppArgs, List.reverse_append] using hat
  | .bvar _ _ _, acc, he, hacc | .fvar _ _ _ _, acc, he, hacc | .sort _ _ _, acc, he, hacc
  | .const _ _ _ _, acc, he, hacc | .lam _ _ _ _ _, acc, he, hacc
  | .forallE _ _ _ _ _, acc, he, hacc | .letE _ _ _ _ _ _, acc, he, hacc
  | .lit _ _ _, acc, he, hacc | .proj _ _ _ _ _, acc, he, hacc =>
    ⟨he, hacc, rfl, by simp [hCollectAppSpineArrGo, HExpr.toExpr, Expr.getAppArgs]⟩

theorem hCollectAppSpineArr_spec {md : Mode} {e : HExpr md} (he : e.Wf) :
    let sp := hCollectAppSpineArr e
    sp.fn.Wf ∧ (∀ a ∈ sp.argsRev.toList, a.Wf) ∧
    sp.fn.toExpr = e.toExpr.getAppFn ∧
    sp.argsRev.toList.map HExpr.toExpr = e.toExpr.getAppArgs.reverse := by
  unfold hCollectAppSpineArr
  cases e with
  | app _ _ f a =>
    obtain ⟨hf, ha⟩ := he.inv_app
    cases f with
    | app _ _ f1 a1 =>
      have hacc : ∀ x ∈ ((Array.emptyWithCapacity 4).push a).toList, x.Wf := by
        intro x hx; simp [Array.toList_push] at hx; rwa [hx]
      obtain ⟨hfw, haw, hft, hat⟩ := hCollectAppSpineArrGo_spec (e := .app _ _ f1 a1) hf hacc
      refine ⟨hfw, haw, hft, ?_⟩
      simpa [Array.toList_push, HExpr.toExpr, Expr.getAppArgs, List.reverse_append] using hat
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      refine ⟨hf, ?_, rfl, ?_⟩
      · intro x hx; simp [Array.toList_push] at hx; rwa [hx]
      · simp [Array.toList_push, HExpr.toExpr, Expr.getAppArgs]
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨he, (fun _ h => by simp at h), rfl, rfl⟩

theorem hMkAppN_spec {md : Mode} :
    ∀ {f : HExpr md} {args : List (HExpr md)}, f.Wf → (∀ a ∈ args, a.Wf) →
      (hMkAppN f args).Wf ∧ (hMkAppN f args).toExpr = Expr.mkAppN f.toExpr (args.map HExpr.toExpr)
  | _, [], hf, _ => ⟨hf, rfl⟩
  | f, a :: rest, hf, hargs =>
    hMkAppN_spec (f := HExpr.mkApp f a) (args := rest)
      (.app hf (hargs a (List.mem_cons_self ..)))
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem hAllBVarClosed_iff {md : Mode} :
    ∀ {es : List (HExpr md)}, (∀ e ∈ es, e.Wf) →
      (hAllBVarClosed es = true ↔ ∀ e ∈ es, e.toExpr.bvarBound = 0)
  | [], _ => by simp [hAllBVarClosed]
  | e :: rest, hwf => by
    have he := hwf e (List.mem_cons_self ..)
    have hr := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    simp only [hAllBVarClosed, Bool.and_eq_true, natBeq_eq_true, he.bvarBound_eq,
      hAllBVarClosed_iff hr, List.mem_cons, forall_eq_or_imp]

theorem hPiResult_spec {md : Mode} :
    ∀ {e : HExpr md}, e.Wf → (hPiResult e).Wf ∧ (hPiResult e).toExpr = e.toExpr.piResult
  | .forallE _ _ _ b _, he => hPiResult_spec (e := b) he.inv_forallE.2
  | .bvar _ _ _, he | .fvar _ _ _ _, he | .sort _ _ _, he | .const _ _ _ _, he
  | .app _ _ _ _, he | .lam _ _ _ _ _, he | .letE _ _ _ _ _ _, he
  | .lit _ _ _, he | .proj _ _ _ _ _, he => ⟨he, rfl⟩

theorem hPeelNeverPis_spec {md : Mode} :
    ∀ (e : HExpr md) (n : Nat),
      (hPeelNeverPis e n).map HExpr.toExpr = Expr.peelNeverPis n e.toExpr
  | e, 0 => by simp [hPeelNeverPis, Expr.peelNeverPis]
  | .forallE _ _ _ b mb, n + 1 => by
    simp only [hPeelNeverPis, HExpr.toExpr, Expr.peelNeverPis]
    cases h : mb.pw.isNever
    · rfl
    · simpa using hPeelNeverPis_spec b n
  | .bvar _ _ _, _ + 1 | .fvar _ _ _ _, _ + 1 | .sort _ _ _, _ + 1 | .const _ _ _ _, _ + 1
  | .app _ _ _ _, _ + 1 | .lam _ _ _ _ _, _ + 1 | .letE _ _ _ _ _ _, _ + 1
  | .lit _ _ _, _ + 1 | .proj _ _ _ _ _, _ + 1 => rfl

theorem hResidualPW_eq {md : Mode} :
    ∀ (o : Option (HExpr md)), hResidualPW o = residualPW (o.map HExpr.toExpr)
  | none => rfl
  | some (.sort _ _ _) => rfl
  | some (.bvar _ _ _) | some (.fvar _ _ _ _) | some (.const _ _ _ _)
  | some (.app _ _ _ _) | some (.lam _ _ _ _ _) | some (.forallE _ _ _ _ _)
  | some (.letE _ _ _ _ _ _) | some (.lit _ _ _) | some (.proj _ _ _ _ _) => rfl

theorem hLamPw_eq {md : Mode} : ∀ (e : HExpr md), hLamPw e = e.toExpr.lamPw
  | .lam _ _ _ _ _ => rfl
  | .bvar _ _ _ | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _
  | .app _ _ _ _ | .forallE _ _ _ _ _ | .letE _ _ _ _ _ _
  | .lit _ _ _ | .proj _ _ _ _ _ => rfl

theorem hStripPis_eq {md : Mode} :
    ∀ (n : Nat) (e : HExpr md), hStripPis n e = (Expr.stripPis n e.toExpr).isSome
  | 0, _ => rfl
  | k + 1, .forallE _ _ _ b _ => by
    simp only [hStripPis, HExpr.toExpr, Expr.stripPis, Option.isSome_map]
    exact hStripPis_eq k b
  | _ + 1, .bvar _ _ _ | _ + 1, .fvar _ _ _ _ | _ + 1, .sort _ _ _ | _ + 1, .const _ _ _ _
  | _ + 1, .app _ _ _ _ | _ + 1, .lam _ _ _ _ _ | _ + 1, .letE _ _ _ _ _ _
  | _ + 1, .lit _ _ _ | _ + 1, .proj _ _ _ _ _ => rfl

/-! ## Clean `exprSlotsNever` helper (invariant under `instantiate1`) -/

def exprSlotsNever {md : Mode} : Expr md → Nat → Bool
  | _, 0 => true
  | .forallE _ b mb, n + 1 => mb.pw.isNever && exprSlotsNever b n
  | _, _ + 1 => false

theorem hSlotsNever_eq_expr {md : Mode} :
    ∀ (T : HExpr md) (n : Nat), hSlotsNever T n = exprSlotsNever T.toExpr n
  | T, 0 => by simp [hSlotsNever, exprSlotsNever]
  | .forallE _ _ _ b _, n + 1 => by
    simp only [hSlotsNever, HExpr.toExpr, exprSlotsNever, hSlotsNever_eq_expr b n]
  | .bvar _ _ _, _ + 1 | .fvar _ _ _ _, _ + 1 | .sort _ _ _, _ + 1 | .const _ _ _ _, _ + 1
  | .app _ _ _ _, _ + 1 | .lam _ _ _ _ _, _ + 1 | .letE _ _ _ _ _ _, _ + 1
  | .lit _ _ _, _ + 1 | .proj _ _ _ _ _, _ + 1 => rfl

theorem exprSlotsNever_inst1 {md : Mode} :
    ∀ (n : Nat) (e v : Expr md) (k : Nat),
      exprSlotsNever e n = true → exprSlotsNever (e.instantiate1 v k) n = true
  | 0, _, _, _, _ => by simp [exprSlotsNever]
  | n + 1, .forallE ty b mb, v, k, h => by
    simp only [exprSlotsNever, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, exprSlotsNever, Bool.and_eq_true]
    exact ⟨h.1, exprSlotsNever_inst1 n b v (k + 1) h.2⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h =>
    nomatch h

theorem exprSlotsNever_instLevelParams {md : Mode} (ks : List LevelParam) (us : List Level) :
    ∀ (n : Nat) (e : Expr md),
      exprSlotsNever e n = true → exprSlotsNever (e.instantiateLevelParams ks us) n = true
  | 0, _, _ => by simp [exprSlotsNever]
  | n + 1, .forallE ty b mb, h => by
    simp only [exprSlotsNever, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, exprSlotsNever, Bool.and_eq_true]
    refine ⟨?_, exprSlotsNever_instLevelParams ks us n b h.2⟩
    have hnev : mb.pw = .never := PropWhen.isNever_iff.mp h.1
    rw [hnev, Level.substPW_never]; exact PropWhen.isNever_never
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _ _, h
  | _ + 1, .letE _ _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h =>
    nomatch h

theorem certs_of_exprSlotsNever {md : Mode} {env : Env md} {d : Nat} :
    ∀ {T : Expr md} {args : List (Expr md)},
      exprSlotsNever T args.length = true → Certs env d true T args
  | _, [], _ => .nil
  | .forallE ty body mb, arg :: rest, h => by
    simp only [List.length_cons, exprSlotsNever, Bool.and_eq_true] at h
    exact .skip rfl h.1 (certs_of_exprSlotsNever (exprSlotsNever_inst1 _ body arg 0 h.2))
  | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .sort _, _ :: _, h
  | .const _ _, _ :: _, h | .app _ _, _ :: _, h | .lam _ _ _, _ :: _, h
  | .letE _ _ _ _, _ :: _, h | .lit _, _ :: _, h | .proj _ _ _, _ :: _, h =>
    nomatch h

theorem certs_of_hSlotsNever {md : Mode} {env : Env md} {d : Nat}
    {T : HExpr md} {args : List (Expr md)}
    (hs : hSlotsNever T args.length = true) : Certs env d true T.toExpr args :=
  certs_of_exprSlotsNever (hSlotsNever_eq_expr T args.length ▸ hs)

theorem certs_of_hSlotsNever_instLevelParams {md : Mode} {env : Env md} {d : Nat}
    {T : HExpr md} {ks : List LevelParam} {us : List Level} {args : List (Expr md)}
    (hs : hSlotsNever T args.length = true) :
    Certs env d true (T.toExpr.instantiateLevelParams ks us) args :=
  certs_of_exprSlotsNever
    (exprSlotsNever_instLevelParams ks us args.length T.toExpr (hSlotsNever_eq_expr T args.length ▸ hs))

private theorem expr_inst1_of_bvarBound_le {md : Mode} {v : Expr md} :
    ∀ {d : Nat} {e : Expr md}, e.bvarBound ≤ d → e.instantiate1 v d = e
  | d, .bvar i, h => by
    simp only [Expr.bvarBound] at h
    simp only [Expr.instantiate1]
    have h1 : i ≠ d := by omega
    have h2 : ¬ (d < i) := by omega
    simp [h1, h2]
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | d, .app f a, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp [Expr.instantiate1, expr_inst1_of_bvarBound_le h.1, expr_inst1_of_bvarBound_le h.2]
  | d, .lam ty b bm, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp [Expr.instantiate1, expr_inst1_of_bvarBound_le h.1,
      expr_inst1_of_bvarBound_le (by omega : b.bvarBound ≤ d + 1)]
  | d, .forallE ty b bm, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp [Expr.instantiate1, expr_inst1_of_bvarBound_le h.1,
      expr_inst1_of_bvarBound_le (by omega : b.bvarBound ≤ d + 1)]
  | d, .letE ty val b lm, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp [Expr.instantiate1, expr_inst1_of_bvarBound_le h.1.1, expr_inst1_of_bvarBound_le h.1.2,
      expr_inst1_of_bvarBound_le (by omega : b.bvarBound ≤ d + 1)]
  | d, .proj s i sub, h => by
    simp only [Expr.bvarBound] at h
    simp [Expr.instantiate1, expr_inst1_of_bvarBound_le h]

theorem hInst1Go0_spec {md : Mode} {v : HExpr md} (hv : v.Wf) :
    ∀ {e : HExpr md}, e.Wf →
      (hInst1Go0 v e).Wf ∧ (hInst1Go0 v e).toExpr = e.toExpr.instantiate1 v.toExpr 0
  | e, he => by
    rw [hInst1Go0_eq]
    exact hInst1Go_spec hv 0 he

theorem hInstSpine_spec {md : Mode} :
    ∀ {args : List (HExpr md)} {top : Nat} {e : HExpr md},
      (∀ a ∈ args, a.Wf) → e.Wf →
      (hInstSpine args top e).Wf ∧
      (hInstSpine args top e).toExpr = Expr.instSpine (args.map HExpr.toExpr) top e.toExpr
  | [], _, _, _, he => ⟨he, rfl⟩
  | a :: rest, top, e, hargs, he => by
    obtain ⟨hw1, ht1⟩ := hInst1_spec (hargs a (List.mem_cons_self ..)) top he
    obtain ⟨hw2, ht2⟩ := hInstSpine_spec (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) hw1 (top := top - 1)
    exact ⟨hw2, by simpa [hInstSpine, Expr.instSpine, ht1] using ht2⟩

theorem hPiResidual_spec {md : Mode} :
    ∀ {e : HExpr md} {args : List (HExpr md)} {r : HExpr md},
      e.Wf → (∀ a ∈ args, a.Wf) →
      hPiResidual e args = some r →
      r.Wf ∧ piResidual e.toExpr (args.map HExpr.toExpr) = some r.toExpr
  | e, [], r, he, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨he, rfl⟩
  | .forallE _ _ _ b _, a :: rest, r, he, hargs, h => by
    obtain ⟨hw1, ht1⟩ := hInst1_spec (hargs a (List.mem_cons_self ..)) 0 he.inv_forallE.2
    obtain ⟨hwr, htr⟩ := hPiResidual_spec hw1 (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
    exact ⟨hwr, by simp only [HExpr.toExpr, List.map_cons, piResidual, ← ht1]; exact htr⟩
  | .bvar _ _ _, _ :: _, _, _, _, h | .fvar _ _ _ _, _ :: _, _, _, _, h
  | .sort _ _ _, _ :: _, _, _, _, h | .const _ _ _ _, _ :: _, _, _, _, h
  | .app _ _ _ _, _ :: _, _, _, _, h | .lam _ _ _ _ _, _ :: _, _, _, _, h
  | .letE _ _ _ _ _ _, _ :: _, _, _, _, h | .lit _ _ _, _ :: _, _, _, _, h
  | .proj _ _ _ _ _, _ :: _, _, _, _, h => nomatch h

private theorem level_subst_nil (ks : List LevelParam) : ∀ (u : Level), Level.subst ks [] u = u
  | .zero => rfl
  | .succ u => by simp [Level.subst, level_subst_nil ks u]
  | .max u v => by simp [Level.subst, level_subst_nil ks u, level_subst_nil ks v]
  | .imax u v => by simp [Level.subst, level_subst_nil ks u, level_subst_nil ks v]
  | .param p => by
    unfold Level.subst
    cases ks <;> rfl

private theorem level_subst_nil_list (ks : List LevelParam) :
    ∀ (us : List Level), us.map (Level.subst ks []) = us
  | [] => rfl
  | u :: us => by simp [level_subst_nil ks u, level_subst_nil_list ks us]

private theorem level_substPW_nil (ks : List LevelParam) (pw : PropWhen) :
    Level.substPW ks [] pw = pw := by
  cases pw with
  | never => exact Level.substPW_never ks []
  | ifAllZero ps =>
    simp only [Level.substPW, PropWhen.bindZ_ifAllZero]
    apply PropWhen.eq_of_holds
    intro φ
    rw [PropWhen.holds_bindZ_go, PropWhen.holds_ifAllZero]
    have h1 : ∀ p : LevelParam,
        (Level.zeronessOf (Level.subst.go ks [] p)).holds φ = (φ p == 0) := by
      intro p
      have hgo : Level.subst.go ks [] p = .param p := by cases ks <;> rfl
      simp [hgo, Level.zeronessOf, PropWhen.holds_ifAllZero]
    simp only [h1]

private theorem expr_instLP_nil {md : Mode} (ks : List LevelParam) :
    ∀ (e : Expr md), e.instantiateLevelParams ks [] = e
  | .bvar _ | .lit _ => rfl
  | .fvar _ ty => by simp [Expr.instantiateLevelParams, expr_instLP_nil ks ty]
  | .sort u => by simp [Expr.instantiateLevelParams, level_subst_nil]
  | .const _ us => by simp [Expr.instantiateLevelParams, level_subst_nil_list]
  | .app f a => by simp [Expr.instantiateLevelParams, expr_instLP_nil ks f, expr_instLP_nil ks a]
  | .lam ty b bm => by
    cases bm; simp [Expr.instantiateLevelParams, expr_instLP_nil ks ty, expr_instLP_nil ks b, level_substPW_nil]
  | .forallE ty b bm => by
    cases bm; simp [Expr.instantiateLevelParams, expr_instLP_nil ks ty, expr_instLP_nil ks b, level_substPW_nil]
  | .letE ty v b lm => by
    simp [Expr.instantiateLevelParams, expr_instLP_nil ks ty, expr_instLP_nil ks v, expr_instLP_nil ks b]
  | .proj _ _ sub => by simp [Expr.instantiateLevelParams, expr_instLP_nil ks sub]

theorem hInstLevelParams_spec {md : Mode} (ks : List LevelParam) (us : List Level)
    {e : HExpr md} (he : e.Wf) :
    (hInstLevelParams ks us e).Wf ∧
    (hInstLevelParams ks us e).toExpr = e.toExpr.instantiateLevelParams ks us := by
  unfold hInstLevelParams
  cases ks with
  | nil => exact ⟨he, (exprInstLevelParams_nil us e.toExpr).symm⟩
  | cons k ks' =>
    by_cases h0 : Nat.beq e.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hmp : exprMaxLevelParamFO e.toExpr = 0 := he.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      exact ⟨he, (Expr.instantiateLevelParams_eq_self ((exprMaxLevelParamFO_eq_zero_iff _).mp hmp)).symm⟩
    · rw [ite_eq_right h0]
      exact hInstLevelParamsGo_spec (k :: ks') us he

theorem hRecFireComparands_eq {md : Mode} {rl : HRecRule md} (hrl : rl.Wf)
    (hni : rl.fire ≠ .inert)
    (lps : List LevelParam) (us : List Level) (cvjLps : List LevelParam)
    {args : List (HExpr md)} (hargs : ∀ a ∈ args, a.Wf) (rP : Nat) :
    let r := hRecFireComparands rl lps us cvjLps args rP
    (∀ x ∈ r.2, x.Wf) ∧
    r.1 = (recFireComparands rl.toRecRule lps us cvjLps (args.map HExpr.toExpr) rP).1 ∧
    r.2.map HExpr.toExpr =
      (recFireComparands rl.toRecRule lps us cvjLps (args.map HExpr.toExpr) rP).2 := by
  have hpins : ∀ {pins : List (HExpr md)} {pref : List (HExpr md)} {top : Nat},
      (∀ p ∈ pins, p.Wf) → (∀ a ∈ pref, a.Wf) →
      (∀ x ∈ hRecFirePins lps us pref top pins, x.Wf) ∧
      (hRecFirePins lps us pref top pins).map HExpr.toExpr =
        (pins.map HExpr.toExpr).map (fun p =>
          Expr.instSpine (pref.map HExpr.toExpr) top (p.instantiateLevelParams lps us)) := by
    intro pins pref top hp hpr
    induction pins with
    | nil => exact ⟨(fun _ h => nomatch h), rfl⟩
    | cons p ps ih =>
      obtain ⟨hpl, ht1⟩ := hInstLevelParams_spec lps us (hp p (List.mem_cons_self ..))
      obtain ⟨hs, ht2⟩ := hInstSpine_spec hpr hpl (top := top)
      obtain ⟨ihw, iht⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hs; exact ihw x hm
      · simp only [hRecFirePins, List.map_cons, ht2, ht1, iht]
  unfold hRecFireComparands recFireComparands HRecRule.toRecRule
  cases hf : rl.fire with
  | inert => exact absurd hf hni
  | plain =>
    refine ⟨fun x hx => hargs x (List.mem_of_mem_take hx), ?_, ?_⟩
    · simp only [HRecRuleFire.toRecRuleFire, levelSubstParamsFO_eq]
    · simp only [HRecRuleFire.toRecRuleFire, List.map_take]
  | nested lvls pins =>
    have hpw : ∀ p ∈ pins, p.Wf := by
      have := hrl.1; rw [hf] at this; exact this
    have htake : ∀ a ∈ args.take rP, a.Wf := fun a ha => hargs a (List.mem_of_mem_take ha)
    obtain ⟨hwf, hto⟩ := hpins hpw htake (top := rP - 1)
    refine ⟨hwf, ?_, ?_⟩
    · simp only [HRecRuleFire.toRecRuleFire, levelSubstListFO_eq]
    · simp only [HRecRuleFire.toRecRuleFire, hto, List.map_take, List.map_map]

theorem hPeelBetaNever_spec {md : Mode} {env : Env md} {d : Nat} :
    ∀ {e : HExpr md} {subsRev args : List (HExpr md)},
      e.Wf →
      (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, a.Wf ∧ a.toExpr.bvarBound = 0) →
      let bp := hPeelBetaNever e subsRev args
      bp.expr.Wf ∧
      (∀ s ∈ bp.subsRev, s.Wf ∧ s.toExpr.bvarBound = 0) ∧
      (∀ a ∈ bp.rest, a.Wf ∧ a.toExpr.bvarBound = 0) ∧
      Red env d
        (Expr.mkAppN (e.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) (args.map HExpr.toExpr))
        (Expr.mkAppN (bp.expr.toExpr.instantiateList (bp.subsRev.map HExpr.toExpr) 0)
          (bp.rest.map HExpr.toExpr))
  | e, subsRev, [], he, hsubs, _ => by
    simp only [hPeelBetaNever]
    exact ⟨he, hsubs, (fun _ h => nomatch h), .refl⟩
  | .lam _ _ ty body mb, subsRev, arg :: rest, he, hsubs, hargs => by
    obtain ⟨hty, hb⟩ := he.inv_lam
    have ha := hargs arg (List.mem_cons_self ..)
    have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    have hsubs' : ∀ s ∈ arg :: subsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := by
      intro s hs; rcases List.mem_cons.mp hs with rfl | hm; exact ha; exact hsubs s hm
    unfold hPeelBetaNever; dsimp only
    by_cases hnev : mb.pw.isNever = true
    · simp only [hnev, ↓reduceIte]
      have hstep : Red env d
          (.app ((Expr.lam ty.toExpr body.toExpr mb).instantiateList (subsRev.map HExpr.toExpr) 0)
            arg.toExpr)
          (body.toExpr.instantiateList ((arg :: subsRev).map HExpr.toExpr) 0) := by
        have hstep1 : Red env d
            (.app (.lam (ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0)
              (body.toExpr.instantiateList (subsRev.map HExpr.toExpr) 1) mb) arg.toExpr)
            ((body.toExpr.instantiateList (subsRev.map HExpr.toExpr) 1).instantiate1 arg.toExpr 0) :=
          .betaGate hnev
        rw [List.map_cons, Expr.instantiateList_cons]
        simpa [Expr.instantiateList] using hstep1
      have hmk : ∀ {f₁ f₂ : Expr md} (rs : List (Expr md)),
          Red env d f₁ f₂ → Red env d (Expr.mkAppN f₁ rs) (Expr.mkAppN f₂ rs) := by
        intro f₁ f₂ rs hr
        induction rs generalizing f₁ f₂ with
        | nil => exact hr
        | cons x xs ih => exact ih (.appFn hr)
      cases rest with
      | nil =>
        refine ⟨hb, hsubs', (fun _ h => nomatch h), ?_⟩
        simpa [hPeelBetaNever, HExpr.toExpr, Expr.mkAppN] using hstep
      | cons r1 rs =>
        obtain ⟨hw1, hs1, hr1, hred1⟩ := hPeelBetaNever_spec (e := body) hb hsubs' hrest
        refine ⟨hw1, hs1, hr1, .trans ?_ hred1⟩
        exact hmk ((r1 :: rs).map HExpr.toExpr) hstep
    · simp only [hnev, Bool.false_eq_true, ↓reduceIte]
      exact ⟨he, hsubs, hargs, .refl⟩
  | .bvar _ _ _, _, _ :: _, he, hsubs, hargs
  | .fvar _ _ _ _, _, _ :: _, he, hsubs, hargs
  | .sort _ _ _, _, _ :: _, he, hsubs, hargs
  | .const _ _ _ _, _, _ :: _, he, hsubs, hargs
  | .app _ _ _ _, _, _ :: _, he, hsubs, hargs
  | .forallE _ _ _ _ _, _, _ :: _, he, hsubs, hargs
  | .letE _ _ _ _ _ _, _, _ :: _, he, hsubs, hargs
  | .lit _ _ _, _, _ :: _, he, hsubs, hargs
  | .proj _ _ _ _ _, _, _ :: _, he, hsubs, hargs =>
    ⟨he, hsubs, hargs, .refl⟩

private theorem fvarBoundDeep_mkAppN_le {md : Mode} {d : Nat} :
    ∀ (args : List (Expr md)) (f : Expr md),
      fvarBoundDeep f ≤ d → (∀ a ∈ args, fvarBoundDeep a ≤ d) →
      fvarBoundDeep (f.mkAppN args) ≤ d
  | [], _, hf, _ => hf
  | a :: rest, f, hf, hargs =>
    fvarBoundDeep_mkAppN_le rest (.app f a)
      (Nat.max_le.mpr ⟨hf, hargs a (List.mem_cons_self ..)⟩)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem fvarBoundDeep_getAppFn_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, fvarBoundDeep e ≤ d → fvarBoundDeep e.getAppFn ≤ d
  | .app f _, h => fvarBoundDeep_getAppFn_le (e := f) (Nat.max_le.mp h).1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem fvarBoundDeep_getAppArgs_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, fvarBoundDeep e ≤ d → ∀ a ∈ e.getAppArgs, fvarBoundDeep a ≤ d
  | .app f a, h => fun x hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxf | rfl
    · exact fvarBoundDeep_getAppArgs_le (e := f) (Nat.max_le.mp h).1 x hxf
    · exact (Nat.max_le.mp h).2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => fun _ hx => nomatch hx

private theorem fvarBoundDeep_instantiate1_le {md : Mode} {d : Nat} {v : Expr md}
    (hv : fvarBoundDeep v ≤ d) :
    ∀ (e : Expr md) (k : Nat), fvarBoundDeep e ≤ d → fvarBoundDeep (e.instantiate1 v k) ≤ d
  | .bvar i, k, _ => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> exact Nat.zero_le _
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => Nat.zero_le _
  | .app f a, k, h => by
    simp only [Expr.instantiate1, fvarBoundDeep, Nat.max_le] at h ⊢
    exact ⟨fvarBoundDeep_instantiate1_le hv f k h.1, fvarBoundDeep_instantiate1_le hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.instantiate1, fvarBoundDeep, Nat.max_le] at h ⊢
    exact ⟨fvarBoundDeep_instantiate1_le hv t k h.1, fvarBoundDeep_instantiate1_le hv b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.instantiate1, fvarBoundDeep, Nat.max_le] at h ⊢
    exact ⟨fvarBoundDeep_instantiate1_le hv t k h.1, fvarBoundDeep_instantiate1_le hv b (k + 1) h.2⟩
  | .letE t v0 b _, k, h => by
    simp only [Expr.instantiate1, fvarBoundDeep, Nat.max_le] at h ⊢
    exact ⟨⟨fvarBoundDeep_instantiate1_le hv t k h.1.1, fvarBoundDeep_instantiate1_le hv v0 k h.1.2⟩,
      fvarBoundDeep_instantiate1_le hv b (k + 1) h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.instantiate1, fvarBoundDeep] at h ⊢
    exact fvarBoundDeep_instantiate1_le hv e k h

private theorem fvarBoundDeep_instantiateList_le {md : Mode} {d : Nat} :
    ∀ (vs : List (Expr md)) (e : Expr md) (k : Nat),
      fvarBoundDeep e ≤ d → (∀ v ∈ vs, fvarBoundDeep v ≤ d) →
      fvarBoundDeep (e.instantiateList vs k) ≤ d
  | [], e, k, he, _ => by rw [Expr.instantiateList_nil]; exact he
  | v :: rest, e, k, he, hvs => by
    rw [Expr.instantiateList_cons]
    exact fvarBoundDeep_instantiate1_le (hvs v (List.mem_cons_self ..)) _ k
      (fvarBoundDeep_instantiateList_le rest e (k + 1) he (fun x hx => hvs x (List.mem_cons_of_mem _ hx)))

private theorem fvarBoundDeep_instLevelParams {md : Mode} (ks : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), fvarBoundDeep (e.instantiateLevelParams ks us) = fvarBoundDeep e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => by
    simp only [Expr.instantiateLevelParams, fvarBoundDeep, fvarBoundDeep_instLevelParams ks us ty]
  | .app f a => by
    simp only [Expr.instantiateLevelParams, fvarBoundDeep,
      fvarBoundDeep_instLevelParams ks us f, fvarBoundDeep_instLevelParams ks us a]
  | .lam t b _ => by
    simp only [Expr.instantiateLevelParams, fvarBoundDeep,
      fvarBoundDeep_instLevelParams ks us t, fvarBoundDeep_instLevelParams ks us b]
  | .forallE t b _ => by
    simp only [Expr.instantiateLevelParams, fvarBoundDeep,
      fvarBoundDeep_instLevelParams ks us t, fvarBoundDeep_instLevelParams ks us b]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, fvarBoundDeep,
      fvarBoundDeep_instLevelParams ks us t, fvarBoundDeep_instLevelParams ks us v,
      fvarBoundDeep_instLevelParams ks us b]
  | .proj _ _ e => by
    simp only [Expr.instantiateLevelParams, fvarBoundDeep, fvarBoundDeep_instLevelParams ks us e]

private theorem fvarBoundDeep_of_hasFvar_false {md : Mode} (e : Expr md) :
    e.hasFvar = false → fvarBoundDeep e = 0 := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ _ => intro h; exact nomatch h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [fvarBoundDeep, ihf h.1, iha h.2, Nat.max_self]
  | lam _ _ _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [fvarBoundDeep, iht h.1, ihb h.2, Nat.max_self]
  | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [fvarBoundDeep, iht h.1, ihb h.2, Nat.max_self]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [fvarBoundDeep, iht h.1.1, ihv h.1.2, ihb h.2, Nat.max_self]
  | proj _ _ _ ihe => intro h; exact ihe h

private theorem bvarBound_getAppArgs_zero {md : Mode} :
    ∀ (e : Expr md), e.bvarBound = 0 → ∀ a ∈ e.getAppArgs, a.bvarBound = 0
  | .app f a, h => fun x hx => by
    simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxf | rfl
    · exact bvarBound_getAppArgs_zero f h.1 x hxf
    · exact h.2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => fun _ hx =>
    False.elim (List.not_mem_nil hx)

private theorem hPeelBetaNever_consts_fvar {md : Mode} {env : Env md} {d : Nat} :
    ∀ {e : HExpr md} {subsRev args : List (HExpr md)},
      e.toExpr.constsResolve env = true →
      (∀ s ∈ subsRev, s.toExpr.constsResolve env = true) →
      (∀ a ∈ args, a.toExpr.constsResolve env = true) →
      let bp := hPeelBetaNever e subsRev args
      bp.expr.toExpr.constsResolve env = true ∧
      (∀ s ∈ bp.subsRev, s.toExpr.constsResolve env = true) ∧
      (∀ a ∈ bp.rest, a.toExpr.constsResolve env = true) ∧
      ((fvarBoundDeep e.toExpr ≤ d ∧ (∀ s ∈ subsRev, fvarBoundDeep s.toExpr ≤ d) ∧
        (∀ a ∈ args, fvarBoundDeep a.toExpr ≤ d)) →
        fvarBoundDeep bp.expr.toExpr ≤ d ∧ (∀ s ∈ bp.subsRev, fvarBoundDeep s.toExpr ≤ d) ∧
        (∀ a ∈ bp.rest, fvarBoundDeep a.toExpr ≤ d))
  | e, subsRev, [], heC, hsubsC, _ => by
    simp only [hPeelBetaNever]
    exact ⟨heC, hsubsC, (fun _ h => nomatch h), fun h => h⟩
  | .lam _ _ ty body mb, subsRev, arg :: rest, heC, hsubsC, hargsC => by
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    have haC := hargsC arg (List.mem_cons_self ..)
    have hrestC := fun x hx => hargsC x (List.mem_cons_of_mem _ hx)
    have hsubsC' : ∀ s ∈ arg :: subsRev, s.toExpr.constsResolve env = true := fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hm; exact haC; exact hsubsC s hm
    unfold hPeelBetaNever; dsimp only
    by_cases hnev : mb.pw.isNever = true
    · rw [ite_eq_left hnev]
      cases rest with
      | nil =>
        dsimp only
        refine ⟨heC.2, hsubsC', (fun _ h => nomatch h), fun ⟨hfve, hfvs, hfva⟩ => ⟨?_, ?_, fun _ h => nomatch h⟩⟩
        · simp only [HExpr.toExpr, fvarBoundDeep, Nat.max_le] at hfve; exact hfve.2
        · intro s hs; rcases List.mem_cons.mp hs with rfl | hm
          · exact hfva s (List.mem_cons_self ..)
          · exact hfvs s hm
      | cons r0 rs0 =>
        dsimp only
        obtain ⟨h1, h2, h3, hfv⟩ := hPeelBetaNever_consts_fvar (d := d) heC.2 hsubsC' hrestC
        refine ⟨h1, h2, h3, fun ⟨hfve, hfvs, hfva⟩ => hfv ⟨?_, ?_, ?_⟩⟩
        · simp only [HExpr.toExpr, fvarBoundDeep, Nat.max_le] at hfve; exact hfve.2
        · intro s hs; rcases List.mem_cons.mp hs with rfl | hm
          · exact hfva s (List.mem_cons_self ..)
          · exact hfvs s hm
        · intro a ha; exact hfva a (List.mem_cons_of_mem _ ha)
    · rw [ite_eq_right hnev]
      exact ⟨by simp only [HExpr.toExpr, Expr.constsResolve, heC.1, heC.2, Bool.and_self],
        hsubsC, hargsC, fun h => h⟩
  | .bvar _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .fvar _ _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .sort _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .const _ _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .app _ _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .forallE _ _ _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .letE _ _ _ _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .lit _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC
  | .proj _ _ _ _ _, subsRev, arg :: rest, heC, hsubsC, hargsC => by
    simp only [hPeelBetaNever]; exact ⟨heC, hsubsC, hargsC, fun h => h⟩

/-! ## Section 1.2: Cached level & constant instantiation helpers -/

theorem isEquivLvlCached_sound {md : Mode} {env : Env md} {fuel : Nat} {u v : Level}
    {c c' : CheckCache md} {b : Bool} (hc : c.Ok env)
    (h : isEquivLvlCached fuel u v c = .ok b c') :
    (b = true → ∀ φ, Level.eval φ u = Level.eval φ v) ∧ c'.Ok env := by
  unfold isEquivLvlCached at h
  by_cases heq : levelEqFO u v = true
  · rw [ite_eq_left heq] at h
    cases h
    have huv : u = v := beq_iff_eq.mp (levelEqFO_eq u v ▸ heq)
    exact ⟨(fun _ φ => by rw [huv]), hc⟩
  · rw [ite_eq_right heq] at h
    dsimp only at h
    by_cases h2 : (c.lvlEquivC.getRaw u v == (2 : UInt8)) = true
    · rw [ite_eq_left h2] at h; cases h
      exact ⟨(fun _ => c.lvlEquivC.getRaw_sound hc.lvlEquivOk (beq_iff_eq.mp h2)), hc⟩
    · rw [ite_eq_right h2] at h
      by_cases h1 : (c.lvlEquivC.getRaw u v == (1 : UInt8)) = true
      · rw [ite_eq_left h1] at h; cases h
        exact ⟨(fun hb => nomatch hb), hc⟩
      · rw [ite_eq_right h1] at h
        cases hp : Level.isEquivPure fuel u v with
        | none => rw [hp] at h; exact nomatch h
        | some res =>
          rw [hp] at h; cases h
          have hsound : b = true → ∀ φ, Level.eval φ u = Level.eval φ v := by
            intro hres
            subst hres
            exact Level.isEquivPure_sound hp
          exact ⟨hsound, hc.setLvlEquiv hsound⟩

theorem isEquivLvlListCached_sound {md : Mode} {env : Env md} {fuel : Nat} :
    ∀ {us vs : List Level} {c c' : CheckCache md} {b : Bool},
      c.Ok env → isEquivLvlListCached fuel us vs c = .ok b c' →
      (b = true → ∀ φ, Level.EvalEqList φ us vs) ∧ c'.Ok env
  | [], [], c, c', b, hc, h => by
    unfold isEquivLvlListCached at h; cases h
    exact ⟨(fun _ _ => trivial), hc⟩
  | l :: ls, r :: rs, c, c', b, hc, h => by
    unfold isEquivLvlListCached at h
    cases h1 : isEquivLvlCached fuel l r c with
    | err => rw [h1] at h; exact nomatch h
    | ok b1 c1 =>
      rw [h1] at h
      obtain ⟨hlr, hc1⟩ := isEquivLvlCached_sound hc h1
      cases b1 with
      | false => cases h; exact ⟨(fun hb => nomatch hb), hc1⟩
      | true =>
        obtain ⟨hrest, hc'⟩ := isEquivLvlListCached_sound hc1 h
        exact ⟨(fun hb φ => ⟨hlr rfl φ, hrest hb φ⟩), hc'⟩
  | [], _ :: _, c, c', b, hc, h | _ :: _, [], c, c', b, hc, h => by
    unfold isEquivLvlListCached at h; cases h
    exact ⟨(fun hb => nomatch hb), hc⟩

theorem constTyAtH_spec {md : Mode} {env : Env md} (hwf : EnvWF env)
    {cv : HConstantVal md} {ci : ConstantInfo md} {us : List Level} {c : CheckCache md}
    (hc : c.Ok env) (hfind : env.find? cv.name = some ci)
    (htow : ci.isTowerEntry = false)
    (hcv : cv.toConstantVal = ci.toConstantVal) (htywf : cv.type.Wf) :
    let r := constTyAtH cv us c
    r.1.Wf ∧
    r.1.toExpr = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us ∧
    r.1.toExpr.constsResolve env = true ∧
    r.2.Ok env := by
  have hcr : (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us).constsResolve env = true :=
    constsResolve_const_type hwf hfind us
  have hlps : cv.levelParams = ci.toConstantVal.levelParams := congrArg ConstantVal.levelParams hcv
  have htyeq : cv.type.toExpr = ci.toConstantVal.type := congrArg ConstantVal.type hcv
  unfold constTyAtH
  cases us with
  | nil =>
    refine ⟨htywf, ?_, ?_, hc⟩
    · rw [htyeq, expr_instLP_nil]
    · rw [htyeq]; exact (hwf _ (List.mem_of_find?_eq_some hfind)).2.2.1
  | cons u us' =>
    by_cases h0 : Nat.beq cv.type.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hmp : exprMaxLevelParamFO cv.type.toExpr = 0 :=
        htywf.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      have hself := Expr.instantiateLevelParams_eq_self ((exprMaxLevelParamFO_eq_zero_iff _).mp hmp)
        (ks := ci.toConstantVal.levelParams) (us := u :: us')
      refine ⟨htywf, ?_, ?_, hc⟩
      · rw [← htyeq, hself]
      · rw [← htyeq] at hcr; rw [hself] at hcr; exact hcr
    · rw [ite_eq_right h0]
      cases hg : c.constTyC.get? cv.name (u :: us') with
      | some ty =>
        have hgs := c.constTyC.get?_sound hc.constTyOk hg
        unfold ConstTyRel at hgs
        obtain ⟨htyWf, ci', hf', _, heq, hcr'⟩ := hgs
        rw [hfind] at hf'; obtain rfl := Option.some.inj hf'
        exact ⟨htyWf, heq, hcr', hc⟩
      | none =>
        obtain ⟨h1, h2, hc1⟩ := c.instLevelParamsC_spec hc cv.levelParams (u :: us') htywf
        have h2' : (c.instLevelParamsC cv.levelParams (u :: us') cv.type).val.toExpr =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams (u :: us') := by
          rw [h2, hlps, htyeq]
        have hcr' : (c.instLevelParamsC cv.levelParams (u :: us') cv.type).val.toExpr.constsResolve env = true := by
          rw [h2']; exact hcr
        have hrel : ConstTyRel env cv.name (u :: us') (c.instLevelParamsC cv.levelParams (u :: us') cv.type).val :=
          ⟨ci, hfind, htow, h2', hcr'⟩
        exact ⟨h1, h2', hcr', hc1.setConstTy h1 hrel⟩

theorem constValAtH_spec {md : Mode} {env : Env md} (hwf : EnvWF env)
    {k : Key md} {cv : ConstantVal md} {val : Expr md} {hint : ReducibilityHint}
    {valH : HExpr md} {us : List Level} {c : CheckCache md}
    (hc : c.Ok env) (hfind : env.find? k = some (.defnInfo cv val hint))
    (hvwf : valH.Wf) (hveq : valH.toExpr = val) :
    let r := constValAtH k cv.levelParams us valH c
    r.1.Wf ∧
    r.1.toExpr = val.instantiateLevelParams cv.levelParams us ∧
    r.1.toExpr.constsResolve env = true ∧
    r.2.Ok env := by
  have hvcr0 : val.constsResolve env = true :=
    ((hwf _ (List.mem_of_find?_eq_some hfind)).2.2.2.2.1 _ _ _ rfl).2.2.1
  have hvcr : (val.instantiateLevelParams cv.levelParams us).constsResolve env = true := by
    rw [Expr.constsResolve_instantiateLevelParams]; exact hvcr0
  unfold constValAtH
  cases us with
  | nil =>
    refine ⟨hvwf, ?_, ?_, hc⟩
    · rw [hveq, expr_instLP_nil]
    · rw [hveq]; exact hvcr0
  | cons u us' =>
    by_cases h0 : Nat.beq valH.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hmp : exprMaxLevelParamFO valH.toExpr = 0 :=
        hvwf.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      have hself := Expr.instantiateLevelParams_eq_self ((exprMaxLevelParamFO_eq_zero_iff _).mp hmp)
        (ks := cv.levelParams) (us := u :: us')
      refine ⟨hvwf, ?_, ?_, hc⟩
      · rw [← hveq, hself]
      · rw [hveq]; exact hvcr0
    · rw [ite_eq_right h0]
      cases hg : c.constValC.get? k (u :: us') with
      | some v =>
        have hgs := c.constValC.get?_sound hc.constValOk hg
        unfold ConstValRel at hgs
        obtain ⟨hvWf, cv', val', hint', hf', heq, hcr'⟩ := hgs
        rw [hfind] at hf'; cases hf'
        exact ⟨hvWf, heq, hcr', hc⟩
      | none =>
        obtain ⟨h1, h2, hc1⟩ := c.instLevelParamsC_spec hc cv.levelParams (u :: us') hvwf
        rw [hveq] at h2
        have hvcr' : (c.instLevelParamsC cv.levelParams (u :: us') valH).val.toExpr.constsResolve env = true := by
          rw [h2]; exact hvcr
        have hrel : ConstValRel env k (u :: us') (c.instLevelParamsC cv.levelParams (u :: us') valH).val :=
          ⟨cv, val, hint, hfind, h2, hvcr'⟩
        exact ⟨h1, h2, hvcr', hc1.setConstVal h1 hrel⟩

private theorem findRecRuleByCtor_mem {md : Mode} {cj : Key md} :
    ∀ {rs : List (RecRule md)} {rl : RecRule md}, findRecRuleByCtor cj rs = some rl → rl ∈ rs
  | [], _, h => nomatch h
  | r :: rest, rl, h => by
    unfold findRecRuleByCtor at h
    by_cases heq : keyEqFO r.ctor cj = true
    · rw [ite_eq_left heq] at h; obtain rfl := Option.some.inj h; exact List.mem_cons_self ..
    · rw [ite_eq_right heq] at h; exact List.mem_cons_of_mem _ (findRecRuleByCtor_mem h)

theorem ruleBodyAtH_spec {md : Mode} {env : Env md} (hwf : EnvWF env)
    {rk : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    {rl : RecRule md} {rhsH : HExpr md} {us : List Level} {c : CheckCache md}
    (hc : c.Ok env) (hfind : env.find? rk = some (.recInfo cv mI rP rules))
    (hrl : findRecRuleByCtor rl.ctor rules = some rl)
    (hrwf : rhsH.Wf) (hreq : rhsH.toExpr = rl.rhs) :
    let r := ruleBodyAtH rk rl.ctor cv.levelParams us rhsH c
    r.1.Wf ∧
    r.1.toExpr = rl.rhs.instantiateLevelParams cv.levelParams us ∧
    r.1.toExpr.constsResolve env = true ∧
    r.2.Ok env := by
  have hmem : rl ∈ rules := findRecRuleByCtor_mem hrl
  have hrcr0 : rl.rhs.constsResolve env = true :=
    ((hwf _ (List.mem_of_find?_eq_some hfind)).2.2.2.2.2.1 _ _ _ _ rfl rl hmem).2.2.1
  have hrcr : (rl.rhs.instantiateLevelParams cv.levelParams us).constsResolve env = true := by
    rw [Expr.constsResolve_instantiateLevelParams]; exact hrcr0
  unfold ruleBodyAtH
  cases us with
  | nil =>
    refine ⟨hrwf, ?_, ?_, hc⟩
    · rw [hreq, expr_instLP_nil]
    · rw [hreq]; exact hrcr0
  | cons u us' =>
    by_cases h0 : Nat.beq rhsH.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hmp : exprMaxLevelParamFO rhsH.toExpr = 0 :=
        hrwf.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      have hself := Expr.instantiateLevelParams_eq_self ((exprMaxLevelParamFO_eq_zero_iff _).mp hmp)
        (ks := cv.levelParams) (us := u :: us')
      refine ⟨hrwf, ?_, ?_, hc⟩
      · rw [← hreq, hself]
      · rw [hreq]; exact hrcr0
    · rw [ite_eq_right h0]
      cases hg : c.ruleBodyC.get? rk rl.ctor (u :: us') with
      | some v =>
        have hgs := c.ruleBodyC.get?_sound hc.ruleBodyOk hg
        unfold RuleBodyRel at hgs
        obtain ⟨hvWf, cv', mI', rP', rules', rl', hf', hrl', heq, hcr'⟩ := hgs
        rw [hfind] at hf'; cases hf'
        rw [hrl] at hrl'; cases hrl'
        exact ⟨hvWf, heq, hcr', hc⟩
      | none =>
        obtain ⟨h1, h2, hc1⟩ := c.instLevelParamsC_spec hc cv.levelParams (u :: us') hrwf
        rw [hreq] at h2
        have hrcr' : (c.instLevelParamsC cv.levelParams (u :: us') rhsH).val.toExpr.constsResolve env = true := by
          rw [h2]; exact hrcr
        have hrel : RuleBodyRel env rk rl.ctor (u :: us')
            (c.instLevelParamsC cv.levelParams (u :: us') rhsH).val :=
          ⟨cv, mI, rP, rules, rl, hfind, hrl, h2, hrcr'⟩
        exact ⟨h1, h2, hrcr', hc1.setRuleBody h1 hrel⟩

/-! ## Section 1.3: `FinalHEnv` helper soundness under `FinalHEnvAgree ∧ EnvWF` -/

private theorem keyEqFO_sound {md : Mode} {a b : Key md} (h : keyEqFO a b = true) : a = b :=
  beq_iff_eq.mp (keyEqFO_eq a b ▸ h)

private theorem keyEqFO_refl {md : Mode} (a : Key md) : keyEqFO a a = true := by
  rw [keyEqFO_eq]; exact beq_self_eq_true a

private theorem litEqFO_sound {a b : Literal} (h : litEqFO a b = true) : a = b :=
  beq_iff_eq.mp (litEqFO_eq a b ▸ h)

private theorem HRecRule.toList_eq_map {md : Mode} :
    ∀ rs : List (HRecRule md), HRecRule.toList rs = rs.map HRecRule.toRecRule
  | [] => rfl
  | r :: rest => by simp only [HRecRule.toList, List.map_cons, HRecRule.toList_eq_map rest]

private theorem DefEqList_append {md : Mode} {env : Env md} {d : Nat} :
    ∀ {x1 y1 x2 y2 : List (Expr md)},
      DefEqList env d x1 y1 → DefEqList env d x2 y2 → DefEqList env d (x1 ++ x2) (y1 ++ y2)
  | [], [], _, _, .nil, h2 => h2
  | _ :: _, _ :: _, _, _, .cons h hr, h2 => .cons h (DefEqList_append hr h2)

private theorem DefEqList_reverse {md : Mode} {env : Env md} {d : Nat} :
    ∀ {xs ys : List (Expr md)},
      DefEqList env d xs ys → DefEqList env d xs.reverse ys.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => by
    simp only [List.reverse_cons]
    exact DefEqList_append (DefEqList_reverse hr) (.cons h .nil)

theorem HProjEntry.fireOk_sound {md : Mode} {e : HProjEntry md} {us : List Level}
    (h : e.fireOk us = true) : FireSem e.toProjEntry us := by
  apply fireOkPure_sem
  unfold HProjEntry.fireOk at h
  unfold ProjEntry.fireOkPure HProjEntry.toProjEntry
  simpa [levelSubstFO_eq] using h

theorem hFindRecRuleByCtor_eq {md : Mode} (cj : Key md) :
    ∀ (rs : List (HRecRule md)),
      (hFindRecRuleByCtor cj rs).map HRecRule.toRecRule =
        findRecRuleByCtor cj (rs.map HRecRule.toRecRule)
  | [] => rfl
  | r :: rest => by
    unfold hFindRecRuleByCtor findRecRuleByCtor
    by_cases h : keyEqArr r.ctor cj = true
    · rw [ite_eq_left h]
      have heq : r.ctor = cj := keyEqArr_sound h
      have hfo : keyEqFO r.ctor cj = true := by rw [keyEqFO_eq, heq, beq_self_eq_true]
      simp only [List.map_cons, HRecRule.toRecRule, hfo, ↓reduceIte]
      rfl
    · rw [ite_eq_right h]
      have hne : r.ctor ≠ cj := fun heq => h (heq ▸ keyEqArr_refl cj)
      have hfo : keyEqFO r.ctor cj = false := by rw [keyEqFO_eq]; exact beq_false_of_ne hne
      simp only [List.map_cons, HRecRule.toRecRule, hfo, Bool.false_eq_true, ↓reduceIte]
      exact hFindRecRuleByCtor_eq cj rest

theorem hLitToCtorIfNat_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {d : Nat} {e : HExpr md}
    (he : e.Wf) (hcr : e.toExpr.constsResolve env = true) :
    (hLitToCtorIfNat ctx e).Wf ∧
    (hLitToCtorIfNat ctx e).toExpr.constsResolve env = true ∧
    Red env d e.toExpr (hLitToCtorIfNat ctx e).toExpr := by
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
          exact ⟨.const _ _, constsResolve_natLitToConstructor hns 0, .natLit hns⟩
        | succ m =>
          unfold hNatLitToCtor
          exact ⟨.app (.const _ _) (.lit _), constsResolve_natLitToConstructor hns (m + 1), .natLit hns⟩
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact ⟨he, hcr, .refl⟩
    | strVal _ => exact ⟨he, hcr, .refl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
  | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _
  | proj _ _ _ _ _ => exact ⟨he, hcr, .refl⟩

theorem hIsUnitLikeTy_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {e : HExpr md}
    (h : hIsUnitLikeTy ctx e = true) : isUnitLikeTy env e.toExpr = true := by
  cases e with
  | const _ _ c us =>
    unfold hIsUnitLikeTy at h
    simp only [Bool.and_eq_true] at h
    have hc : c = punitName := keyEqArr_sound h.1
    have hp : punitReady env = true := hfa.caps.2.2 ▸ h.2
    subst hc
    unfold isUnitLikeTy
    simp only [HExpr.toExpr, beq_self_eq_true, Bool.true_and]
    exact hp
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _
  | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

theorem hNatOpStored_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {c : Key md}
    (hc : (env.find? c).isSome = true) (h : hNatOpStored ctx c = true) :
    natOpStored env c = true := by
  unfold hNatOpStored at h
  by_cases hno : ctx.natOps = true
  · rw [ite_eq_left hno] at h
    cases hf : env.find? c with
    | none => rw [hf] at hc; exact nomatch hc
    | some ci =>
      obtain ⟨hci, hcf, _, hto⟩ := hfa.find_some hf
      rw [hcf] at h
      cases hci with
      | defnInfo cv v hi =>
        dsimp only [HConstInfo.toConstInfo] at hto
        unfold natOpStored; rw [hf, ← hto]
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch h
  · rw [ite_eq_right hno] at h; exact nomatch h

theorem hNatAddTyOk_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hadd : (env.find? natAddName).isSome = true)
    (h : hNatAddTyOk ctx = true) : natAddTyOk (env.find? natAddName) = true := by
  unfold hNatAddTyOk at h
  by_cases hno : ctx.natOps = true
  · rw [ite_eq_left hno] at h
    cases hf : env.find? natAddName with
    | none => rw [hf] at hadd; exact nomatch hadd
    | some ci =>
      obtain ⟨hci, hcf, _, hto⟩ := hfa.find_some hf
      rw [hcf] at h
      cases hci with
      | defnInfo cv v hi =>
        dsimp only at h
        cases hlps : cv.levelParams with
        | cons _ _ => rw [hlps] at h; exact nomatch h
        | nil =>
          rw [hlps] at h
          cases hty : cv.type with
          | forallE _ _ d1 b1 mb =>
            rw [hty] at h
            cases d1 with
            | const _ _ n1 us1 =>
              cases us1 with
              | cons _ _ => exact nomatch h
              | nil =>
                cases b1 with
                | forallE _ _ d2 c2 mb2 =>
                  cases d2 with
                  | const _ _ n2 us2 =>
                    cases us2 with
                    | cons _ _ => exact nomatch h
                    | nil =>
                      cases c2 with
                      | const _ _ nc usc =>
                        cases usc with
                        | cons _ _ => exact nomatch h
                        | nil =>
                          simp only [Bool.and_eq_true] at h
                          have hn1 := keyEqArr_sound h.1.1.1
                          have hn2 := keyEqArr_sound h.1.1.2
                          have hnc := keyEqArr_sound h.1.2
                          subst hn1 hn2 hnc
                          rw [← hto]
                          simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal,
                            hlps, hty, HExpr.toExpr, natAddTyOk, List.isEmpty_nil,
                            beq_self_eq_true, Bool.true_and, h.2]
                      | _ => exact nomatch h
                  | _ => exact nomatch h
                | _ => exact nomatch h
            | _ => exact nomatch h
          | _ => rw [hty] at h; exact nomatch h
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch h
  · rw [ite_eq_right hno] at h; exact nomatch h

theorem hTowerSlotsAll_eq {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true) :
    ∀ n : Nat, hTowerSlotsAll ctx T n = towerSlotsAll env T n
  | 0 => rfl
  | n + 1 => by
    unfold hTowerSlotsAll towerSlotsAll
    rw [hTowerSlotsAll_eq hfa hT n]
    unfold towerSlotsAll
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    congr 1
    have hp := hfa.findProj_of_isSome n hT
    rw [← hp]
    cases ctx.findProj? T n <;> rfl

theorem hRecSlotsAll_eq {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true) :
    ∀ n : Nat, hRecSlotsAll ctx T n = recSlotsAll env T n
  | 0 => rfl
  | n + 1 => by
    unfold hRecSlotsAll recSlotsAll
    rw [hRecSlotsAll_eq hfa hT n]
    unfold recSlotsAll
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    congr 1
    have hp := hfa.projFn_of_isSome n hT
    rw [← hp]
    cases h1 : ctx.find? (projFnName T n) with
    | none => rfl
    | some hci => cases hci <;> rfl

theorem hEtaProjs_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true)
    (us : List Level) {targs : List (HExpr md)} {b : HExpr md}
    (htw : ∀ a ∈ targs, a.Wf) (hb : b.Wf)
    (htcr : ∀ a ∈ targs, a.toExpr.constsResolve env = true)
    (hbcr : b.toExpr.constsResolve env = true)
    (nF : Nat) (hslots : (towerSlotsAll env T nF || recSlotsAll env T nF) = true) :
    let ps := hEtaProjs ctx T us targs b nF
    (∀ p ∈ ps, p.Wf ∧ p.toExpr.constsResolve env = true) ∧
    ps.map HExpr.toExpr = etaProjs env T us (targs.map HExpr.toExpr) b.toExpr nF := by
  have htowerAcc : ∀ (k : Nat) (acc : List (HExpr md)),
      (∀ p ∈ acc, p.Wf) →
      (∀ p ∈ hEtaProjsTowerAcc T b k acc, p.Wf) ∧
      (hEtaProjsTowerAcc T b k acc).map HExpr.toExpr =
        (List.range k).map (fun i => Expr.proj T i b.toExpr) ++ acc.map HExpr.toExpr := by
    intro k
    induction k with
    | zero => intro acc ha; exact ⟨ha, rfl⟩
    | succ k ih =>
      intro acc ha
      have ha' : ∀ p ∈ HExpr.mkProj T k b :: acc, p.Wf := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm; exact .proj _ _ hb; exact ha p hm
      obtain ⟨hw, hm⟩ := ih _ ha'
      refine ⟨hw, ?_⟩
      simp only [hEtaProjsTowerAcc, hm, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append, List.map_cons, HExpr.toExpr_mkProj]
      rfl
  have hrecAcc : ∀ (k : Nat) (acc : List (HExpr md)),
      (∀ p ∈ acc, p.Wf) →
      (∀ p ∈ hEtaProjsRecAcc T us targs b k acc, p.Wf) ∧
      (hEtaProjsRecAcc T us targs b k acc).map HExpr.toExpr =
        (List.range k).map (fun i =>
          Expr.mkAppN (.const (projFnName T i) us) (targs.map HExpr.toExpr ++ [b.toExpr])) ++
          acc.map HExpr.toExpr := by
    intro k
    induction k with
    | zero => intro acc ha; exact ⟨ha, rfl⟩
    | succ k ih =>
      intro acc ha
      have htb : ∀ x ∈ targs ++ [b], x.Wf := by
        intro x hx; rcases List.mem_append.mp hx with h1 | h2
        · exact htw x h1
        · rcases List.mem_singleton.mp h2; exact hb
      obtain ⟨hwmk, htmk⟩ := hMkAppN_spec (.const (projFnName T k) us) htb
      have ha' : ∀ p ∈ hMkAppN (HExpr.mkConst (projFnName T k) us) (targs ++ [b]) :: acc, p.Wf := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm; exact hwmk; exact ha p hm
      obtain ⟨hw, hm⟩ := ih _ ha'
      refine ⟨hw, ?_⟩
      simp only [hEtaProjsRecAcc, hm, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append, List.map_cons, htmk, HExpr.toExpr_mkConst,
        List.map_append, List.map_singleton]
      rfl
  have hcrList : ∀ e ∈ etaProjs env T us (targs.map HExpr.toExpr) b.toExpr nF,
      e.constsResolve env = true := by
    intro e he
    have hcrAll := constsResolve_etaProjs hT (us := us)
      (targs := targs.map HExpr.toExpr) (b := b.toExpr) (nF := nF)
      (fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact htcr x hx)
      hbcr ((Bool.or_eq_true ..).mp hslots)
    exact hcrAll e he
  unfold hEtaProjs etaProjs
  rw [hTowerSlotsAll_eq hfa hT nF]
  by_cases ht : towerSlotsAll env T nF = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    obtain ⟨hw, hm⟩ := htowerAcc nF [] (fun _ h => nomatch h)
    rw [List.map_nil, List.append_nil] at hm
    refine ⟨fun p hp => ⟨hw p hp, hcrList p.toExpr ?_⟩, hm⟩
    unfold etaProjs; rw [ite_eq_left ht, ← hm]; exact List.mem_map_of_mem hp
  · rw [ite_eq_right ht, ite_eq_right ht]
    obtain ⟨hw, hm⟩ := hrecAcc nF [] (fun _ h => nomatch h)
    rw [List.map_nil, List.append_nil] at hm
    refine ⟨fun p hp => ⟨hw p hp, hcrList p.toExpr ?_⟩, hm⟩
    unfold etaProjs; rw [ite_eq_right ht, ← hm]; exact List.mem_map_of_mem hp

theorem hNumArgsAcc_eq_numArgs {md : Mode} :
    ∀ (e : HExpr md) (n : Nat), hNumArgsAcc e n = e.toExpr.numArgs + n
  | .app _ _ f _, n => by
    simp only [hNumArgsAcc, hNumArgsAcc_eq_numArgs f (n + 1), HExpr.toExpr, Expr.numArgs]
    omega
  | .bvar _ _ _, n | .fvar _ _ _ _, n | .sort _ _ _, n | .const _ _ _ _, n
  | .lam _ _ _ _ _, n | .forallE _ _ _ _ _, n | .letE _ _ _ _ _ _, n
  | .lit _ _ _, n | .proj _ _ _ _ _, n => by
    simp [hNumArgsAcc, HExpr.toExpr, Expr.numArgs]

theorem hNumArgs_eq_numArgs {md : Mode} (e : HExpr md) : hNumArgs e = e.toExpr.numArgs := by
  simp [hNumArgs, hNumArgsAcc_eq_numArgs]

theorem hTypeSortPW_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {e : HExpr md} {pw : PropWhen}
    (hcr : e.toExpr.constsResolve env = true)
    (h : hTypeSortPW ctx e = some pw) : typeSortPW env.find? e.toExpr = some pw := by
  have hhead : ∀ {hd : HExpr md} (n : Nat),
      hd.toExpr.constsResolve env = true →
      hHeadTypePW ctx hd n = some pw → headTypePW env.find? hd.toExpr n = some pw := by
    intro hd n hdcr hh
    cases hd with
    | const _ _ I us =>
      unfold hHeadTypePW at hh
      dsimp only at hh
      cases hf : env.find? I with
      | none => simp [HExpr.toExpr, Expr.constsResolve, hf] at hdcr
      | some ci =>
        obtain ⟨hci, hcf, _, hto⟩ := hfa.find_some hf
        rw [hcf] at hh; dsimp only at hh
        unfold headTypePW; dsimp only [HExpr.toExpr]; rw [hf]; dsimp only
        have htow : hci.isTowerEntry = ci.isTowerEntry := hto ▸ hci.toConstInfo_isTowerEntry
        have hcv : hci.toConstantVal.toConstantVal = ci.toConstantVal :=
          hto ▸ hci.toConstInfo_toConstantVal
        have hlps : hci.toConstantVal.levelParams = ci.toConstantVal.levelParams :=
          congrArg ConstantVal.levelParams hcv
        have hty : hci.toConstantVal.type.toExpr = ci.toConstantVal.type :=
          congrArg ConstantVal.type hcv
        rw [htow] at hh
        cases hte : ci.isTowerEntry with
        | true => rw [hte] at hh; exact nomatch hh
        | false =>
          rw [hte] at hh
          rw [hlps] at hh
          by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
          · rw [ite_eq_left hlen] at hh
            rw [ite_eq_left (Nat.eq_of_beq_eq_true hlen)]
            rw [hResidualPW_eq, hPeelNeverPis_spec, hty] at hh
            cases hr : residualPW (Expr.peelNeverPis n ci.toConstantVal.type) with
            | none => rw [hr] at hh; exact nomatch hh
            | some pw0 =>
              rw [hr] at hh; obtain rfl := Option.some.inj hh
              rw [substPWFO_eq]; rfl
          · rw [ite_eq_right hlen] at hh; exact nomatch hh
    | fvar _ _ _ ty =>
      unfold hHeadTypePW at hh
      dsimp only at hh
      unfold headTypePW; dsimp only [HExpr.toExpr]
      rwa [hResidualPW_eq, hPeelNeverPis_spec] at hh
    | bvar _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _
    | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch hh
  cases e with
  | forallE _ _ _ _ m => exact h
  | sort _ _ _ => exact h
  | const _ _ I us => exact hhead 0 hcr h
  | fvar _ _ i ty => exact hhead 0 hcr h
  | app _ _ f a =>
    have h' : hHeadTypePW ctx (hGetAppFn f) (hNumArgs f + 1) = some pw := h
    unfold typeSortPW
    simp only [HExpr.toExpr, Expr.getAppFn, Expr.numArgs]
    have hcrF : f.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hcr).1
    have hfn : (hGetAppFn f).toExpr = f.toExpr.getAppFn := by
      clear h h' hcr hcrF hhead
      induction f with
      | app _ _ f1 _ ih => exact ih
      | _ => rfl
    have hcrFn : (hGetAppFn f).toExpr.constsResolve env = true := by
      rw [hfn]; exact constsResolve_getAppFn hcrF
    have hres := hhead (hNumArgs f + 1) hcrFn h'
    rwa [hfn, hNumArgs_eq_numArgs f] at hres
  | bvar _ _ _ | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact nomatch h

theorem hProofPW_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {e : HExpr md} {pw : PropWhen}
    (hwf : EnvWF env) (hcr : e.toExpr.constsResolve env = true)
    (h : hProofPW ctx e = some pw) : proofPW env.find? e.toExpr = some pw := by
  have hhead : ∀ {hd : HExpr md},
      hd.toExpr.constsResolve env = true →
      hHeadProofPW ctx hd = some pw → headProofPW env.find? hd.toExpr = some pw := by
    intro hd hdcr hh
    cases hd with
    | const _ _ c us =>
      unfold hHeadProofPW at hh
      dsimp only at hh
      cases hf : env.find? c with
      | none => simp [HExpr.toExpr, Expr.constsResolve, hf] at hdcr
      | some ci =>
        obtain ⟨hci, hcf, _, hto⟩ := hfa.find_some hf
        rw [hcf] at hh; dsimp only at hh
        unfold headProofPW; dsimp only [HExpr.toExpr]; rw [hf]; dsimp only
        have htow : hci.isTowerEntry = ci.isTowerEntry := hto ▸ hci.toConstInfo_isTowerEntry
        have hcv : hci.toConstantVal.toConstantVal = ci.toConstantVal :=
          hto ▸ hci.toConstInfo_toConstantVal
        have hlps : hci.toConstantVal.levelParams = ci.toConstantVal.levelParams :=
          congrArg ConstantVal.levelParams hcv
        have hty : hci.toConstantVal.type.toExpr = ci.toConstantVal.type :=
          congrArg ConstantVal.type hcv
        rw [htow] at hh
        cases hte : ci.isTowerEntry with
        | true => rw [hte] at hh; exact nomatch hh
        | false =>
          rw [hte] at hh
          rw [hlps] at hh
          by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
          · rw [ite_eq_left hlen] at hh
            rw [ite_eq_left (Nat.eq_of_beq_eq_true hlen)]
            have htycr : hci.toConstantVal.type.toExpr.constsResolve env = true := by
              rw [hty]; exact (hwf _ (List.mem_of_find?_eq_some hf)).2.2.1
            cases ht : hTypeSortPW ctx hci.toConstantVal.type with
            | none => rw [ht] at hh; exact nomatch hh
            | some pw0 =>
              rw [ht] at hh; obtain rfl := Option.some.inj hh
              have hts := hTypeSortPW_sound hfa htycr ht
              rw [hty] at hts
              rw [hts, substPWFO_eq]; rfl
          · rw [ite_eq_right hlen] at hh; exact nomatch hh
    | fvar _ _ _ ty =>
      unfold hHeadProofPW at hh; dsimp only at hh
      exact hTypeSortPW_sound hfa hdcr hh
    | sort _ _ _ | forallE _ _ _ _ _ | lit _ _ _ => exact hh
    | bvar _ _ _ | app _ _ _ _ | lam _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
      exact nomatch hh
  cases e with
  | lam _ _ _ _ _ => exact h
  | const _ _ c us => exact hhead hcr h
  | fvar _ _ i ty => exact hhead hcr h
  | sort _ _ _ | forallE _ _ _ _ _ | lit _ _ _ => exact h
  | app _ _ f a =>
    have h' : hHeadProofPW ctx (hGetAppFn f) = some pw := h
    unfold proofPW
    have hcrF : f.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hcr).1
    have hfn : (hGetAppFn f).toExpr = f.toExpr.getAppFn := by
      clear h h' hcr hcrF hhead
      induction f with
      | app _ _ f1 _ ih => exact ih
      | _ => rfl
    have hcrFn : (hGetAppFn f).toExpr.constsResolve env = true := by
      rw [hfn]; exact constsResolve_getAppFn hcrF
    have hres := hhead hcrFn h'
    rwa [hfn] at hres
  | bvar _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact nomatch h

theorem hProofFastPair_yes {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {a b : HExpr md}
    (ha : a.toExpr.constsResolve env = true) (hb : b.toExpr.constsResolve env = true)
    (h : hProofFastPair ctx a b = .yes) :
    isProofFast env.find? a.toExpr = true ∧ isProofFast env.find? b.toExpr = true := by
  unfold hProofFastPair at h
  cases hpa : hProofPW ctx a with
  | none =>
    rw [hpa] at h; dsimp only at h
    cases hpb : hProofPW ctx b with
    | none => rw [hpb] at h; exact nomatch h
    | some pwb =>
      rw [hpb] at h; dsimp only at h
      by_cases h1 : pwIsPropFO pwb = true
      · rw [ite_eq_left h1] at h; exact nomatch h
      · rw [ite_eq_right h1] at h; exact nomatch h
  | some pwa =>
    rw [hpa] at h; dsimp only at h
    by_cases h1 : pwIsPropFO pwa = true
    · rw [ite_eq_left h1] at h
      cases hpb : hProofPW ctx b with
      | none => rw [hpb] at h; exact nomatch h
      | some pwb =>
        rw [hpb] at h; dsimp only at h
        by_cases h2 : pwIsPropFO pwb = true
        · have hsa := hProofPW_sound hfa hwf ha hpa
          have hsb := hProofPW_sound hfa hwf hb hpb
          have h1' : pwa.isProp = true := pwIsPropFO_eq pwa ▸ h1
          have h2' : pwb.isProp = true := pwIsPropFO_eq pwb ▸ h2
          unfold isProofFast
          rw [hsa, hsb]; simp [h1', h2']
        · rw [ite_eq_right h2] at h; exact nomatch h
    · rw [ite_eq_right h1] at h; exact nomatch h

theorem hUnfoldInfo_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {e : HExpr md} {info : HUnfoldInfo md}
    (hcr : e.toExpr.constsResolve env = true)
    (h : hUnfoldInfo ctx e = some info) :
    ∃ (cv : ConstantVal md) (val : Expr md),
      e.toExpr.getAppFn = .const info.key info.us ∧
      env.find? info.key = some (.defnInfo cv val info.hint) ∧
      info.us.length = cv.levelParams.length ∧
      info.levelParams = cv.levelParams ∧
      info.value.Wf ∧ info.value.toExpr = val := by
  have hfn : (hGetAppFn e).toExpr = e.toExpr.getAppFn := by
    clear h hcr; induction e with | app _ _ f _ ih => exact ih | _ => rfl
  unfold hUnfoldInfo at h
  cases hgf : hGetAppFn e with
  | const _ _ n us =>
    rw [hgf] at h hfn
    dsimp only at h
    have hcrn : (env.find? n).isSome = true := by
      have := constsResolve_getAppFn hcr; rw [← hfn] at this; exact this
    cases hf : env.find? n with
    | none => rw [hf] at hcrn; exact nomatch hcrn
    | some ci =>
      obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
      rw [hcf] at h
      cases hci with
      | defnInfo cvH valH hint =>
        dsimp only at h
        by_cases hlen : Nat.beq us.length cvH.levelParams.length = true
        · rw [ite_eq_left hlen] at h
          obtain rfl := Option.some.inj h
          refine ⟨cvH.toConstantVal, valH.toExpr, hfn.symm, ?_, Nat.eq_of_beq_eq_true hlen, rfl, hwfci.2, rfl⟩
          rw [hf, ← hto]; rfl
        · rw [ite_eq_right hlen] at h; exact nomatch h
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hgf] at h; exact nomatch h

theorem hApplyUnfoldInfo_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {e : HExpr md} {info : HUnfoldInfo md}
    {c : CheckCache md} (he : e.Wf) (hcr : e.toExpr.constsResolve env = true)
    (hc : c.Ok env) (h : hUnfoldInfo ctx e = some info) :
    let r := hApplyUnfoldInfo info e c
    r.1.Wf ∧ r.1.toExpr.constsResolve env = true ∧
    (∀ d, Red env d e.toExpr r.1.toExpr) ∧
    fvarBoundDeep r.1.toExpr ≤ fvarBoundDeep e.toExpr ∧
    r.2.Ok env := by
  obtain ⟨cv, val, hfn, hfind, hlen, hlps, hvWf, hvEq⟩ := hUnfoldInfo_sound hfa hcr h
  have hSC := StoreClosed.of_envWF hwf
  unfold hApplyUnfoldInfo
  rw [hlps]
  obtain ⟨hv1W, hv1E, hv1C, hc1⟩ := constValAtH_spec hwf hc hfind hvWf hvEq (us := info.us)
  cases hpv : constValAtH info.key cv.levelParams info.us info.value c with
  | mk v c1 =>
    rw [hpv] at hv1W hv1E hv1C hc1
    dsimp only at hv1W hv1E hv1C hc1 ⊢
    have hunf0 : unfoldDefinition env e.toExpr = some (Expr.mkAppN v.toExpr e.toExpr.getAppArgs) := by
      unfold unfoldDefinition
      rw [hfn]; dsimp only; rw [hfind]
      simp only [hlen, beq_self_eq_true, ↓reduceIte, hv1E]
    have hvFv0 : fvarBoundDeep v.toExpr = 0 := by
      rw [hv1E, fvarBoundDeep_instLevelParams, fvarBoundDeep_of_hasFvar_false val (hSC.defn hfind)]
    have hcrArgs : ∀ a ∈ e.toExpr.getAppArgs, a.constsResolve env = true := constsResolve_getAppArgs hcr
    cases e with
    | app hh mm f a =>
      dsimp only
      obtain ⟨_, hspAW, _, hspAE⟩ := hCollectAppSpineArr_spec he
      have hspAE' : (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse.map HExpr.toExpr =
          (HExpr.app hh mm f a).toExpr.getAppArgs := by
        rw [List.map_reverse, hspAE, List.reverse_reverse]
      have hmkAppOk :
          let r := c1.mkAppNArrRevC v (hCollectAppSpineArr (.app hh mm f a)).argsRev
          r.val.Wf ∧ r.val.toExpr.constsResolve env = true ∧
          (∀ d, Red env d (HExpr.app hh mm f a).toExpr r.val.toExpr) ∧
          fvarBoundDeep r.val.toExpr ≤ fvarBoundDeep (HExpr.app hh mm f a).toExpr ∧
          r.cache.Ok env := by
        obtain ⟨hrW, hrE, hc2⟩ := CheckCache.mkAppNArrRevC_spec hc1 hv1W hspAW
        refine ⟨hrW, ?_, fun _ => ?_, ?_, hc2⟩
        · rw [hrE, hspAE']; exact constsResolve_mkAppN _ _ hv1C hcrArgs
        · rw [hrE, hspAE']; exact .delta hunf0
        · rw [hrE, hspAE']
          exact fvarBoundDeep_mkAppN_le _ _ (hvFv0 ▸ Nat.zero_le _)
            (fvarBoundDeep_getAppArgs_le (Nat.le_refl _))
      by_cases hcond : (hExprIsLam v && Nat.beq (HExpr.bvarBound (.app hh mm f a)) 0) = true
      · rw [ite_eq_left hcond]
        have hbb0 : (HExpr.app hh mm f a).toExpr.bvarBound = 0 :=
          he.bvarBound_eq ▸ Nat.eq_of_beq_eq_true (Bool.and_eq_true .. |>.mp hcond).2
        have hargsClRev : ∀ x ∈ (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList,
            x.Wf ∧ x.toExpr.bvarBound = 0 := fun x hx =>
          ⟨hspAW x hx, bvarBound_getAppArgs_zero _ hbb0 x.toExpr
            (hspAE' ▸ List.mem_map_of_mem (List.mem_reverse.mpr hx))⟩
        have hargsCl : ∀ x ∈ (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse,
            x.Wf ∧ x.toExpr.bvarBound = 0 := fun x hx => hargsClRev x (List.mem_reverse.mp hx)
        have hargsC : ∀ x ∈ (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse,
            x.toExpr.constsResolve env = true := fun x hx =>
          hcrArgs x.toExpr (hspAE' ▸ List.mem_map_of_mem hx)
        have hargsFv : ∀ x ∈ (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse,
            fvarBoundDeep x.toExpr ≤ fvarBoundDeep (HExpr.app hh mm f a).toExpr := fun x hx =>
          fvarBoundDeep_getAppArgs_le (Nat.le_refl _) x.toExpr (hspAE' ▸ List.mem_map_of_mem hx)
        have hbpCF := hPeelBetaNever_consts_fvar (env := env) (d := fvarBoundDeep (HExpr.app hh mm f a).toExpr)
          hv1C (fun _ hx => False.elim (List.not_mem_nil hx)) hargsC
        obtain ⟨hbpExprC, hbpSubsC, hbpRestC, hbpFvFn⟩ := hbpCF
        obtain ⟨hbpExprFv, hbpSubsFv, hbpRestFv⟩ := hbpFvFn ⟨hvFv0 ▸ Nat.zero_le _, fun _ hx => False.elim (List.not_mem_nil hx), hargsFv⟩
        have hbpSpec : ∀ d,
            (hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).expr.Wf ∧
            (∀ s ∈ (hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).subsRev,
              s.Wf ∧ s.toExpr.bvarBound = 0) ∧
            (∀ x ∈ (hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).rest,
              x.Wf ∧ x.toExpr.bvarBound = 0) ∧
            Red env d
              (Expr.mkAppN v.toExpr (HExpr.app hh mm f a).toExpr.getAppArgs)
              (Expr.mkAppN
                ((hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).expr.toExpr.instantiateList
                  ((hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).subsRev.map HExpr.toExpr) 0)
                ((hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).rest.map HExpr.toExpr)) := fun d => by
          have hs := hPeelBetaNever_spec (env := env) (d := d) hv1W (fun _ hx => False.elim (List.not_mem_nil hx)) hargsCl
          rw [List.map_nil, Expr.instantiateList_nil, hspAE'] at hs
          exact hs
        obtain ⟨hbpExprW, _, _, _⟩ := hbpSpec 0
        obtain ⟨hbaExpr, hbaCons, hbaLe, hbpSubsEq, hbpRestEq⟩ :=
          hPeelBetaNeverArr_eq v (hCollectAppSpineArr (.app hh mm f a)).argsRev
        by_cases hcons0 : Nat.beq (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed 0 = true
        · rw [ite_eq_left hcons0]; exact hmkAppOk
        · rw [ite_eq_right hcons0]
          have hbound :
              ((hCollectAppSpineArr (.app hh mm f a)).argsRev.size -
                (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed) +
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed ≤
              (hCollectAppSpineArr (.app hh mm f a)).argsRev.size := by omega
          obtain ⟨hbdW, hbdE, hc2⟩ := CheckCache.instArrRevRangeC_spec hc1 hbound
            (hbaExpr.symm ▸ hbpExprW) hspAW (fun x hx => (hargsClRev x hx).2) 0
          have hbdE' : (c1.instArrRevRangeC
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).expr
              (hCollectAppSpineArr (.app hh mm f a)).argsRev
              ((hCollectAppSpineArr (.app hh mm f a)).argsRev.size -
                (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed)
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed 0).val.toExpr =
              (hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).expr.toExpr.instantiateList
                ((hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).subsRev.map HExpr.toExpr) 0 := by
            rw [hbdE, hbaExpr, ← hbpSubsEq]
          have hbdC : (c1.instArrRevRangeC
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).expr
              (hCollectAppSpineArr (.app hh mm f a)).argsRev
              ((hCollectAppSpineArr (.app hh mm f a)).argsRev.size -
                (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed)
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed 0).val.toExpr.constsResolve env = true := by
            rw [hbdE']
            exact constsResolve_instantiateList _ _ 0 hbpExprC (fun x hx => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hbpSubsC y hy)
          have hbdFv : fvarBoundDeep (c1.instArrRevRangeC
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).expr
              (hCollectAppSpineArr (.app hh mm f a)).argsRev
              ((hCollectAppSpineArr (.app hh mm f a)).argsRev.size -
                (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed)
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed 0).val.toExpr ≤
              fvarBoundDeep (HExpr.app hh mm f a).toExpr := by
            rw [hbdE']
            exact fvarBoundDeep_instantiateList_le _ _ 0 hbpExprFv (fun x hx => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hbpSubsFv y hy)
          by_cases hrem0 : Nat.beq ((hCollectAppSpineArr (.app hh mm f a)).argsRev.size -
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed) 0 = true
          · rw [ite_eq_left hrem0]
            have hremEq : (hCollectAppSpineArr (.app hh mm f a)).argsRev.size -
                (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed = 0 :=
              Nat.eq_of_beq_eq_true hrem0
            have hrestNil : (hPeelBetaNever v [] (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.reverse).rest = [] := by
              rw [hbpRestEq]
              exact List.drop_eq_nil_of_le (by rw [List.length_reverse, Array.length_toList]; omega)
            refine ⟨hbdW, hbdC, fun d => ?_, hbdFv, hc2⟩
            have hred1 := (hbpSpec d).2.2.2
            rw [hrestNil, List.map_nil, Expr.mkAppN] at hred1
            rw [hbdE']
            exact .trans (.delta hunf0) hred1
          · rw [ite_eq_right hrem0]
            dsimp only
            obtain ⟨hrW, hrE, hc3⟩ := CheckCache.mkAppNArrRevDropC_spec hc2
              (hPeelBetaNeverArr v (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).consumed hbdW hspAW
            refine ⟨hrW, ?_, fun d => ?_, ?_, hc3⟩
            · rw [hrE, ← hbpRestEq]
              exact constsResolve_mkAppN _ _ hbdC (fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hbpRestC y hy)
            · have hred1 := (hbpSpec d).2.2.2
              rw [hrE, ← hbpRestEq, hbdE']
              exact .trans (.delta hunf0) hred1
            · rw [hrE, ← hbpRestEq]
              exact fvarBoundDeep_mkAppN_le _ _ hbdFv (fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hbpRestFv y hy)
      · rw [ite_eq_right hcond]; exact hmkAppOk
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      dsimp only
      exact ⟨hv1W, hv1C, fun _ => .delta hunf0, hvFv0 ▸ Nat.zero_le _, hc1⟩

theorem hUnfoldDefinition_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {e : HExpr md} {c : CheckCache md}
    (he : e.Wf) (hcr : e.toExpr.constsResolve env = true) (hc : c.Ok env) :
    let r := hUnfoldDefinition ctx e c
    r.2.Ok env ∧
    ∀ out, r.1 = some out →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (∀ d, Red env d e.toExpr out.toExpr) ∧
      fvarBoundDeep out.toExpr ≤ fvarBoundDeep e.toExpr := by
  unfold hUnfoldDefinition
  cases hu : hUnfoldInfo ctx e with
  | none => exact ⟨hc, fun _ h => nomatch h⟩
  | some info =>
    obtain ⟨hw, hcr', hred, hfv, hc'⟩ := hApplyUnfoldInfo_spec hfa hwf he hcr hc hu
    exact ⟨hc', fun out h => by obtain rfl := Option.some.inj h; exact ⟨hw, hcr', hred, hfv⟩⟩

theorem hUnfoldConstHead_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {e : HExpr md} {c : CheckCache md}
    (hcr : e.toExpr.constsResolve env = true) (hc : c.Ok env) :
    let r := hUnfoldConstHead ctx e c
    r.2.Ok env ∧
    ∀ out, r.1 = some out →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ unfoldDefinition env e.toExpr = some out.toExpr := by
  cases e with
  | const _ _ n us =>
    unfold hUnfoldConstHead
    dsimp only
    cases hf : env.find? n with
    | none => simp [HExpr.toExpr, Expr.constsResolve, hf] at hcr
    | some ci =>
      obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
      rw [hcf]
      cases hci with
      | defnInfo cvH valH hint =>
        dsimp only
        by_cases hlen : Nat.beq us.length cvH.levelParams.length = true
        · rw [ite_eq_left hlen]
          have hf' : env.find? n = some (.defnInfo cvH.toConstantVal valH.toExpr hint) := by
            rw [hf, ← hto]; rfl
          obtain ⟨hw, heq, hcr', hc1⟩ := constValAtH_spec hwf hc hf' hwfci.2 rfl (us := us)
          refine ⟨hc1, fun out ho => ?_⟩
          obtain rfl := Option.some.inj ho
          refine ⟨hw, hcr', ?_⟩
          unfold unfoldDefinition
          simp only [HExpr.toExpr, Expr.getAppFn, Expr.getAppArgs, hf',
            HConstantVal.toConstantVal, Nat.eq_of_beq_eq_true hlen, beq_self_eq_true,
            ↓reduceIte, Expr.mkAppN]
          exact congrArg some heq.symm
        · rw [ite_eq_right hlen]; exact ⟨hc, fun _ h => nomatch h⟩
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact ⟨hc, fun _ h => nomatch h⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨hc, fun _ h => nomatch h⟩

/-- Well-formedness and resolution invariant for a matched `HIotaRecHead`. -/
def HIotaRecHeadOk {md : Mode} (env : Env md) (h : HIotaRecHead md) : Prop :=
  env.find? h.recName = some (.recInfo h.cv.toConstantVal h.majorIdx h.ruleParams (h.rules.map HRecRule.toRecRule)) ∧
  h.cv.type.Wf ∧ (∀ rl ∈ h.rules, rl.Wf) ∧
  h.args.length = h.majorIdx + 1 ∧
  h.us.length = h.cv.levelParams.length ∧
  (∀ a ∈ h.args, a.Wf ∧ a.toExpr.constsResolve env = true)

theorem hRecHeadArr_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {n : Key md} {us : List Level} {argsRev : Array (HExpr md)}
    {h : HIotaRecHead md}
    (hn : (env.find? n).isSome = true)
    (hargs : ∀ a ∈ argsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true)
    (hr : hRecHeadArr ctx n us argsRev = some h) :
    HIotaRecHeadOk env h ∧
    h.recName = n ∧ h.us = us ∧
    h.args = argsRev.toList.reverse.take (h.majorIdx + 1) ∧
    h.majorIdx + 1 ≤ argsRev.size := by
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
        refine ⟨⟨?_, hwfci.1.1, hwfci.1.2, ?_, hlen, ?_⟩, rfl, rfl, htakeEq, hle⟩
        · rw [hf, ← hto]; simp [HConstInfo.toConstInfo, HRecRule.toList_eq_map]
        · rw [htakeEq, List.length_take, List.length_reverse, Array.length_toList]; exact Nat.min_eq_left hle
        · intro a ha; rw [htakeEq] at ha
          exact hargs a (List.mem_reverse.mp (List.mem_of_mem_take ha))
      · rw [ite_eq_right hcond] at hr; exact nomatch hr
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ =>
      exact nomatch hr

theorem hRecHead_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {n : Key md} {us : List Level} {argsRev : List (HExpr md)}
    {h : HIotaRecHead md}
    (hn : (env.find? n).isSome = true)
    (hargs : ∀ a ∈ argsRev, a.Wf ∧ a.toExpr.constsResolve env = true)
    (hr : hRecHead ctx n us argsRev = some h) :
    HIotaRecHeadOk env h ∧
    h.recName = n ∧ h.us = us ∧
    h.args = argsRev.reverse.take (h.majorIdx + 1) ∧
    h.majorIdx + 1 ≤ argsRev.length := by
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
        refine ⟨⟨?_, hwfci.1.1, hwfci.1.2, ?_, hlen, ?_⟩, rfl, rfl, htakeEq, hle⟩
        · rw [hf, ← hto]; simp [HConstInfo.toConstInfo, HRecRule.toList_eq_map]
        · rw [htakeEq, List.length_take, List.length_reverse]; exact Nat.min_eq_left hle
        · intro a ha; rw [htakeEq] at ha
          exact hargs a (List.mem_reverse.mp (List.mem_of_mem_take ha))
      · rw [ite_eq_right hcond] at hr; exact nomatch hr
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ =>
      exact nomatch hr

theorem hIotaMajorRule_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {rules : List (HRecRule md)} {major : HExpr md}
    {mr : HIotaMajorRule md}
    (hmWf : major.Wf) (hmCr : major.toExpr.constsResolve env = true)
    (h : hIotaMajorRule ctx rules major = some mr) :
    ∃ cnP cnF : Nat,
      major.toExpr.getAppFn = .const mr.ctorName mr.usj ∧
      major.toExpr.getAppArgs = mr.margs.map HExpr.toExpr ∧
      env.find? mr.ctorName = some (.ctorInfo mr.cvj.toConstantVal cnP cnF) ∧
      mr.cvj.type.Wf ∧
      findRecRuleByCtor mr.ctorName (rules.map HRecRule.toRecRule) = some mr.rule.toRecRule ∧
      mr.rule ∈ rules ∧
      mr.margs.length = mr.rule.ctorParams + mr.rule.nfields ∧
      (∀ a ∈ mr.margs, a.Wf ∧ a.toExpr.constsResolve env = true) := by
  unfold hIotaMajorRule at h
  dsimp only at h
  obtain ⟨hfnW, hargsW, hfnE, hargsE⟩ := hCollectAppSpineAcc_spec hmWf (acc := []) (fun _ h0 => nomatch h0)
  rw [List.map_nil, List.append_nil] at hargsE
  cases hsp : (hCollectAppSpineAcc major []).fn with
  | const _ _ cn usj =>
    rw [hsp] at h hfnE
    dsimp only [hExprAsConst?] at h
    have hcn : (env.find? cn).isSome = true := by
      have := constsResolve_getAppFn hmCr; rw [← hfnE] at this; exact this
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
              have hgo : ∀ {rs : List (HRecRule md)}, hFindRecRuleByCtor cn rs = some rl → rl ∈ rs := by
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
            have hcrArgs : ∀ a ∈ (hCollectAppSpineAcc major []).args, a.toExpr.constsResolve env = true := by
              intro a ha
              exact constsResolve_getAppArgs hmCr a.toExpr (hargsE ▸ List.mem_map_of_mem ha)
            refine ⟨nP, nF, hfnE.symm, hargsE.symm, ?_, hwfci.1, hfr'.symm, hmem,
              Nat.eq_of_beq_eq_true hlen, fun a ha => ⟨hargsW a ha, hcrArgs a ha⟩⟩
            rw [hf, ← hto]; rfl
          · rw [ite_eq_right hlen] at h; exact nomatch h
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hsp] at h; exact nomatch h

theorem hRescuePlan_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {rules : List (HRecRule md)}
    (hrc : ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true) {major : HExpr md} :
    (∀ rl cvj cnP T, hRescuePlan ctx rules major = .k rl cvj cnP T →
      ∃ cnF tus cvT caps,
        rules = [rl] ∧ rl.k = true ∧
        env.find? rl.ctor = some (.ctorInfo cvj.toConstantVal cnP cnF) ∧ cvj.type.Wf ∧
        (cvj.toConstantVal.type.piResult).getAppFn = .const T tus ∧
        env.find? T = some (.indInfo cvT caps)) ∧
    (∀ rl cvj T cvT caps, hRescuePlan ctx rules major = .eta rl cvj T cvT caps →
      ∃ cnP cnF tus,
        rules = [rl] ∧ rl.eta = true ∧
        env.find? rl.ctor = some (.ctorInfo cvj.toConstantVal cnP cnF) ∧ cvj.type.Wf ∧
        (cvj.toConstantVal.type.piResult).getAppFn = .const T tus ∧
        env.find? T = some (.indInfo cvT.toConstantVal caps) ∧ cvT.type.Wf) ∧
    (∀ rl cvj cnP, hRescuePlan ctx rules major = .andR rl cvj cnP →
      ∃ cnF tus cvT caps,
        rules = [rl] ∧
        env.find? rl.ctor = some (.ctorInfo cvj.toConstantVal cnP cnF) ∧ cvj.type.Wf ∧
        (cvj.toConstantVal.type.piResult).getAppFn = .const andName tus ∧
        env.find? andName = some (.indInfo cvT caps)) := by
  have hmain : ∀ res, hRescuePlan ctx rules major = res →
      match res with
      | .none => True
      | .k rl cvj cnP T =>
        ∃ cnF tus cvT caps, rules = [rl] ∧ rl.k = true ∧
          env.find? rl.ctor = some (.ctorInfo cvj.toConstantVal cnP cnF) ∧ cvj.type.Wf ∧
          (cvj.toConstantVal.type.piResult).getAppFn = .const T tus ∧
          env.find? T = some (.indInfo cvT caps)
      | .eta rl cvj T cvT caps =>
        ∃ cnP cnF tus, rules = [rl] ∧ rl.eta = true ∧
          env.find? rl.ctor = some (.ctorInfo cvj.toConstantVal cnP cnF) ∧ cvj.type.Wf ∧
          (cvj.toConstantVal.type.piResult).getAppFn = .const T tus ∧
          env.find? T = some (.indInfo cvT.toConstantVal caps) ∧ cvT.type.Wf
      | .andR rl cvj cnP =>
        ∃ cnF tus cvT caps, rules = [rl] ∧
          env.find? rl.ctor = some (.ctorInfo cvj.toConstantVal cnP cnF) ∧ cvj.type.Wf ∧
          (cvj.toConstantVal.type.piResult).getAppFn = .const andName tus ∧
          env.find? andName = some (.indInfo cvT caps) := by
    intro res h
    unfold hRescuePlan at h
    by_cases hca : hIsCtorApp ctx major = true
    · rw [ite_eq_left hca] at h; subst h; trivial
    · rw [ite_eq_right hca] at h
      cases rules with
      | nil => subst h; trivial
      | cons rl rest =>
        cases rest with
        | cons _ _ => subst h; trivial
        | nil =>
          dsimp only at h
          have hrl : (env.find? rl.ctor).isSome = true := hrc rl (List.mem_cons_self ..)
          cases hf : env.find? rl.ctor with
          | none => rw [hf] at hrl; exact nomatch hrl
          | some ci =>
            obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
            rw [hcf] at h
            cases hci with
            | ctorInfo cvC nP nF ind _ =>
              have hcvW := hwfci.1
              have hind := hwfci.2.1
              have hfc : env.find? rl.ctor = some (.ctorInfo cvC.toConstantVal nP nF) := by
                rw [hf, ← hto]; rfl
              cases ind with
              | none => subst h; trivial
              | some T =>
                dsimp only at h
                unfold hCtorInduct? at hind
                obtain ⟨hprW, hprE⟩ := hPiResult_spec hcvW
                obtain ⟨hfnW, hfnE⟩ := hGetAppFn_spec hprW
                rw [hprE] at hfnE
                cases hhd : hGetAppFn (hPiResult cvC.type) with
                | const _ _ T' tus =>
                  rw [hhd] at hind hfnE
                  obtain rfl := Option.some.inj hind
                  have hTcr : (env.find? T).isSome = true := by
                    have h1 : cvC.toConstantVal.type.constsResolve env = true :=
                      (hwf _ (List.mem_of_find?_eq_some hfc)).2.2.1
                    have h2 := constsResolve_getAppFn (constsResolve_piResult _ h1)
                    dsimp only [HConstantVal.toConstantVal] at h2
                    rw [← hfnE] at h2; exact h2
                  cases hfT : env.find? T with
                  | none => rw [hfT] at hTcr; exact nomatch hTcr
                  | some ciT =>
                    obtain ⟨hciT, hcfT, hwfT, htoT⟩ := hfa.find_some hfT
                    rw [hcfT] at h
                    cases hciT with
                    | indInfo cvT caps =>
                      dsimp only at h
                      have hfT' : env.find? T = some (.indInfo cvT.toConstantVal caps) := by
                        rw [hfT, ← htoT]; rfl
                      by_cases hk : rl.k = true
                      · rw [ite_eq_left hk] at h; subst h
                        exact ⟨nF, tus, cvT.toConstantVal, caps, rfl, hk, hfc, hcvW, hfnE.symm, hfT'⟩
                      · rw [ite_eq_right hk] at h
                        by_cases heta : rl.eta = true
                        · rw [ite_eq_left heta] at h; subst h
                          exact ⟨nP, nF, tus, rfl, heta, hfc, hcvW, hfnE.symm, hfT', hwfT⟩
                        · rw [ite_eq_right heta] at h
                          by_cases hand : keyEqArr T andName = true
                          · rw [ite_eq_left hand] at h; subst h
                            have hTeq : T = andName := keyEqArr_sound hand
                            subst hTeq
                            exact ⟨nF, tus, cvT.toConstantVal, caps, rfl, hfc, hcvW, hfnE.symm, hfT'⟩
                          · rw [ite_eq_right hand] at h; subst h; trivial
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
                      subst h; trivial
                | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
                | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
                  rw [hhd] at hind; exact nomatch hind
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
              subst h; trivial
  exact ⟨fun rl cvj cnP T h => hmain _ h, fun rl cvj T cvT caps h => hmain _ h,
    fun rl cvj cnP h => hmain _ h⟩

theorem hAndRescueSlots_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hand : (env.find? andName).isSome = true)
    {ctor : Key md} {nP : Nat} {ust : List Level}
    (h : hAndRescueSlots ctx ctor nP ust = true) :
    AndRescueSlotsSem env ctor nP ust := by
  have hone : ∀ j, hAndRescueSlotOk ctx ctor nP ust j = true →
      ∃ e : ProjEntry md, env.findProj? andName j = some e ∧
        e.ctor = ctor ∧ e.numParams = nP ∧ e.numFields = 2 ∧ FireSem e ust := by
    intro j hj
    unfold hAndRescueSlotOk at hj
    have hfp := hfa.findProj_of_isSome j hand
    cases hp : ctx.findProj? andName j with
    | none => rw [hp] at hj; exact nomatch hj
    | some he =>
      rw [hp] at hj hfp
      simp only [Bool.and_eq_true] at hj
      refine ⟨he.toProjEntry, hfp.symm, keyEqArr_sound hj.1.1.1, Nat.eq_of_beq_eq_true hj.1.1.2,
        Nat.eq_of_beq_eq_true hj.1.2, he.fireOk_sound hj.2⟩
  unfold hAndRescueSlots at h
  simp only [Bool.and_eq_true] at h
  intro j hj
  match j with
  | 0 => exact hone 0 h.1
  | 1 => exact hone 1 h.2
  | _ + 2 => omega

theorem hStructEtaHead_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {a wtb : HExpr md} {h : HStructEtaHead md}
    (haW : a.Wf) (hwW : wtb.Wf)
    (haC : a.toExpr.constsResolve env = true) (hwC : wtb.toExpr.constsResolve env = true)
    (hsh : hStructEtaHead ctx a wtb = some h) :
    ∃ (c : Key md) (cvc : ConstantVal md) (cnP cnF : Nat),
      a.toExpr.getAppFn = .const c h.us ∧
      a.toExpr.getAppArgs = h.aArgs.map HExpr.toExpr ∧
      env.find? c = some (.ctorInfo cvc cnP cnF) ∧
      a.toExpr.getAppArgs.length = cnP + cnF ∧
      wtb.toExpr.getAppFn = .const h.T h.us' ∧
      wtb.toExpr.getAppArgs = h.wArgs.map HExpr.toExpr ∧
      env.find? h.T = some (.indInfo h.cvT.toConstantVal h.caps) ∧ h.cvT.type.Wf ∧
      h.caps.eta = true ∧ h.caps.etaCtor = some c ∧
      reservedBasisNames.contains h.T = false ∧
      reservedBasisNames.contains c = false ∧
      wtb.toExpr.getAppArgs.length = h.caps.etaParams ∧
      h.us'.length = h.cvT.levelParams.length ∧
      cvc.levelParams = h.cvT.levelParams ∧
      (towerSlotsAll env h.T h.caps.etaFields || recSlotsAll env h.T h.caps.etaFields) = true ∧
      (∀ x ∈ h.aArgs, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      (∀ x ∈ h.wArgs, x.Wf ∧ x.toExpr.constsResolve env = true) := by
  unfold hStructEtaHead at hsh
  dsimp only at hsh
  obtain ⟨_, haAW, haFnE, haAE⟩ := hCollectAppSpineAcc_spec haW (acc := []) (fun _ h0 => nomatch h0)
  rw [List.map_nil, List.append_nil] at haAE
  cases hfaSp : (hCollectAppSpineAcc a []).fn with
  | const _ _ c us =>
    rw [hfaSp] at hsh haFnE
    dsimp only [hExprAsConst?] at hsh
    have hcRes : (env.find? c).isSome = true := by
      have := constsResolve_getAppFn haC; rw [← haFnE] at this; exact this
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
          obtain ⟨_, hwAW, hwFnE, hwAE⟩ := hCollectAppSpineAcc_spec hwW (acc := []) (fun _ h0 => nomatch h0)
          rw [List.map_nil, List.append_nil] at hwAE
          cases hfwSp : (hCollectAppSpineAcc wtb []).fn with
          | const _ _ T us' =>
            rw [hfwSp] at hsh hwFnE
            dsimp only [hExprAsConst?] at hsh
            have hTRes : (env.find? T).isSome = true := by
              have := constsResolve_getAppFn hwC; rw [← hwFnE] at this; exact this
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
                  have hcrA : ∀ x ∈ (hCollectAppSpineAcc a []).args, x.toExpr.constsResolve env = true :=
                    fun x hx => constsResolve_getAppArgs haC x.toExpr (haAE ▸ List.mem_map_of_mem hx)
                  have hcrW : ∀ x ∈ (hCollectAppSpineAcc wtb []).args, x.toExpr.constsResolve env = true :=
                    fun x hx => constsResolve_getAppArgs hwC x.toExpr (hwAE ▸ List.mem_map_of_mem hx)
                  refine ⟨c, cvC.toConstantVal, nP, nF, haFnE.symm, haAE.symm, hfc', ?_,
                    hwFnE.symm, hwAE.symm, hfT', hwfT, heta, ?_, ?_, ?_, ?_,
                    Nat.eq_of_beq_eq_true hlenU, ?_, hslots,
                    fun x hx => ⟨haAW x hx, hcrA x hx⟩, fun x hx => ⟨hwAW x hx, hcrW x hx⟩⟩
                  · rw [← haAE, List.length_map]; exact Nat.eq_of_beq_eq_true hlenA
                  · exact beq_iff_eq.mp (optKeyEqFO_eq caps.etaCtor (some c) ▸ hec)
                  · rw [← keyListContainsFO_eq]; exact hresT
                  · rw [← keyListContainsFO_eq]; exact hresC
                  · rw [← hwAE, List.length_map]; exact Nat.eq_of_beq_eq_true hlenW
                  · exact beq_iff_eq.mp (natListEqFO_eq cvC.levelParams cvT.levelParams ▸ hlpsEq)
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

theorem hStructUnitHead_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {wta : HExpr md} {h : HStructUnitHead md}
    (hwW : wta.Wf) (hwC : wta.toExpr.constsResolve env = true)
    (hsu : hStructUnitHead ctx wta = some h) :
    ∃ (T : Key md) (caps : IndCaps md),
      wta.toExpr.getAppFn = .const T h.us' ∧
      wta.toExpr.getAppArgs = h.wArgs.map HExpr.toExpr ∧
      env.find? T = some (.indInfo h.cvT.toConstantVal caps) ∧ h.cvT.type.Wf ∧
      caps.unitlike = true ∧
      reservedBasisNames.contains T = false ∧
      wta.toExpr.getAppArgs.length = caps.unitParams ∧
      h.us'.length = h.cvT.levelParams.length ∧
      (∀ x ∈ h.wArgs, x.Wf ∧ x.toExpr.constsResolve env = true) := by
  unfold hStructUnitHead at hsu
  dsimp only at hsu
  obtain ⟨_, hwAW, hwFnE, hwAE⟩ := hCollectAppSpineRev_spec hwW
  cases hsp : (hCollectAppSpineRev wta).fn with
  | const _ _ T us' =>
    rw [hsp] at hsu hwFnE
    dsimp only [hExprAsConst?] at hsu
    have hTRes : (env.find? T).isSome = true := by
      have := constsResolve_getAppFn hwC; rw [← hwFnE] at this; exact this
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
          have hargsE : (hListRevFast (hCollectAppSpineRev wta).argsRev).map HExpr.toExpr =
              wta.toExpr.getAppArgs := by
            rw [hListRevFast_eq, List.map_reverse, hwAE, List.reverse_reverse]
          have hfT' : env.find? T = some (.indInfo cvT.toConstantVal caps) := by
            rw [hfT, ← htoT]; rfl
          refine ⟨T, caps, hwFnE.symm, hargsE.symm, hfT', hwfT, hu, ?_, ?_,
            Nat.eq_of_beq_eq_true hlenU, ?_⟩
          · rw [← keyListContainsFO_eq]; exact hres
          · rw [← hargsE, List.length_map, hListRevFast_eq, List.length_reverse]
            exact Nat.eq_of_beq_eq_true hlenA
          · intro x hx
            rw [hListRevFast_eq] at hx
            have hmem := List.mem_reverse.mp hx
            exact ⟨hwAW x hmem, constsResolve_getAppArgs hwC x.toExpr
              (hargsE ▸ List.mem_map_of_mem (hListRevFast_eq (hCollectAppSpineRev wta).argsRev ▸ hx))⟩
        · rw [ite_eq_right hcond] at hsu; exact nomatch hsu
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch hsu
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hsp] at hsu; exact nomatch hsu

theorem hNatAddLit_spec {md : Mode} {b : HExpr md} (hb : b.Wf) (k : Nat) :
    (hNatAddLit b k).Wf ∧ (hNatAddLit b k).toExpr = natAddLit b.toExpr k := by
  unfold hNatAddLit natAddLit
  by_cases h0 : Nat.beq k 0 = true
  · rw [ite_eq_left h0, ite_eq_left (Nat.eq_of_beq_eq_true h0)]; exact ⟨hb, rfl⟩
  · have hne : k ≠ 0 := fun hk => h0 (by rw [hk]; rfl)
    rw [ite_eq_right h0, ite_eq_right hne]
    exact ⟨.app (.app (.const _ _) hb) (.lit _), rfl⟩

theorem hNatAddSuccStep_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {d : Nat} {e out : HExpr md}
    (he : e.Wf) (hcr : e.toExpr.constsResolve env = true)
    (h : hNatAddSuccStep ctx e = some out) :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Red env d e.toExpr out.toExpr := by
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
              · rw [ite_eq_left hc] at h
                dsimp only at h
                have hceq : c = natAddName := beq_iff_eq.mp (keyEqFO_eq c natAddName ▸ hc)
                subst hceq
                by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                · rw [ite_eq_left hcond] at h
                  obtain rfl := Option.some.inj h
                  simp only [Bool.and_eq_true] at hcond
                  have hns : natLitSupported env = true := hfa.caps.1 ▸ hcond.1
                  simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hcr
                  have haddOk := hNatAddTyOk_sound hfa hcr.1.1 hcond.2
                  have hbW := he.inv_app.1.inv_app.2
                  obtain ⟨hlW, hlE⟩ := hNatAddLit_spec hbW k
                  refine ⟨.app (.const _ _) hlW, ?_, ?_⟩
                  · simp only [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, hlE, Expr.constsResolve,
                      Bool.and_eq_true]
                    have hsuccCr : (env.find? natSuccName).isSome = true := by
                      have := constsResolve_natLitToConstructor hns 1
                      simpa [natLitToConstructor, Expr.constsResolve] using (Bool.and_eq_true .. |>.mp this).1
                    refine ⟨hsuccCr, ?_⟩
                    unfold natAddLit
                    by_cases hk : k = 0
                    · rw [ite_eq_left hk]; exact hcr.1.2
                    · rw [ite_eq_right hk]
                      simp only [Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨⟨hcr.1.1, hcr.1.2⟩, hcr.2⟩
                  · simp only [HExpr.toExpr, HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, hlE]
                    exact .natAddSucc hns haddOk
                · rw [ite_eq_right hcond] at h; exact nomatch h
              · rw [ite_eq_right hc] at h; exact nomatch h
          | strVal _ => exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem hStrLitWhnfStep_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {d : Nat} (s : String) {c : CheckCache md}
    (hc : c.Ok env) (hcr : (Expr.lit (md := md) (.strVal s)).constsResolve env = true) :
    let r := hStrLitWhnfStep ctx s c
    r.2.Ok env ∧
    match r.1 with
    | .cont e' => e'.Wf ∧ e'.toExpr.constsResolve env = true ∧ Red env d (.lit (.strVal s)) e'.toExpr
    | .done e' => e'.Wf ∧ e'.toExpr.constsResolve env = true ∧ Red env d (.lit (.strVal s)) e'.toExpr := by
  unfold hStrLitWhnfStep
  by_cases hs : ctx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : strLitSupported env = true := hfa.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := md) s).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := md) s).toExpr = strLitToConstructor s := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, strLitToConstructorFO_eq]
    have heC : (hStrLitToCtor (md := md) s).toExpr.constsResolve env = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup s
    obtain ⟨hc1, hunf⟩ := hUnfoldDefinition_spec hfa hwf heW heC hc
    cases hu : hUnfoldDefinition ctx (hStrLitToCtor s) c with
    | mk uOpt c1 =>
      rw [hu] at hc1 hunf
      dsimp only
      rw [hu]
      cases uOpt with
      | some eStr' =>
        obtain ⟨hw', hcr', hred', _⟩ := hunf eStr' rfl
        have hr := hred' d; rw [heE] at hr
        exact ⟨hc1, hw', hcr', .trans (.strLit hsup) hr⟩
      | none =>
        exact ⟨hc1, heW, heC, heE ▸ .strLit hsup⟩
  · rw [ite_eq_right hs]
    exact ⟨hc, .lit _, hcr, .refl⟩

theorem hStrLitDefEqStepL_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {d : Nat} (st : String) {b' : HExpr md}
    {c : CheckCache md} (hbW : b'.Wf) (hbC : b'.toExpr.constsResolve env = true) (hc : c.Ok env) :
    let r := hStrLitDefEqStepL ctx st b' c
    r.2.Ok env ∧
    ∀ p, r.1 = some p →
      p.lhs.Wf ∧ p.rhs.Wf ∧
      p.lhs.toExpr.constsResolve env = true ∧ p.rhs.toExpr.constsResolve env = true ∧
      (DefEq env d p.lhs.toExpr p.rhs.toExpr → DefEq env d (.lit (.strVal st)) b'.toExpr) := by
  unfold hStrLitDefEqStepL
  by_cases hs : ctx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : strLitSupported env = true := hfa.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := md) st).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := md) st).toExpr = strLitToConstructor st := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, strLitToConstructorFO_eq]
    have heC : (hStrLitToCtor (md := md) st).toExpr.constsResolve env = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup st
    obtain ⟨hc1, hunf⟩ := hUnfoldDefinition_spec hfa hwf heW heC hc
    cases hu : hUnfoldDefinition ctx (hStrLitToCtor st) c with
    | mk uOpt c1 =>
      rw [hu] at hc1 hunf
      dsimp only
      cases uOpt with
      | some eStr' =>
        obtain ⟨hw', hcr', hred', _⟩ := hunf eStr' rfl
        have hr := hred' d; rw [heE] at hr
        refine ⟨hc1, fun p hp => ?_⟩
        dsimp only at hp
        obtain rfl := Option.some.inj hp
        exact ⟨hw', hbW, hcr', hbC, fun hde => .redL (.trans (.strLit hsup) hr) hde⟩
      | none =>
        refine ⟨?_, fun p hp => ?_⟩
        · cases hMatchStringOfList b' <;> exact hc1
        cases b' with
        | app _ _ f x =>
          cases f with
          | const _ _ cn us =>
            cases us with
            | nil =>
              dsimp only [hMatchStringOfList] at hp
              by_cases hcn : keyEqFO cn stringOfListName = true
              · rw [ite_eq_left hcn] at hp
                dsimp only at hp
                obtain rfl := Option.some.inj hp
                have hceq : cn = stringOfListName := keyEqFO_sound hcn
                subst hceq
                have hlW : (hStrLitToCtorListNat (md := md) st).Wf := HExpr.Wf.ofExpr _
                have hlE : (hStrLitToCtorListNat (md := md) st).toExpr =
                    strLitList st.toList := by
                  unfold hStrLitToCtorListNat
                  rw [HExpr.toExpr_ofExpr, strLitToConstructorListNatFO_eq_strLitList]
                have hstc : strLitToConstructor (md := md) st =
                    .app (.const stringOfListName []) (strLitList st.toList) := by
                  rw [← strLitToConstructorFO_eq]; unfold strLitToConstructorFO
                  rw [strLitToConstructorListNatFO_eq_strLitList]
                have hlC : (hStrLitToCtorListNat (md := md) st).toExpr.constsResolve env = true := by
                  have h0 := constsResolve_strLitToConstructor hsup st
                  rw [hstc] at h0; rw [hlE]; exact (Bool.and_eq_true .. |>.mp h0).2
                refine ⟨hlW, hbW.inv_app.2, hlC, (Bool.and_eq_true .. |>.mp hbC).2, fun hde => ?_⟩
                rw [hlE] at hde
                exact .strLitL hsup (by rw [hstc]; exact .app .refl hde)
              · rw [ite_eq_right hcn] at hp; exact nomatch hp
            | cons _ _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
          | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
        | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
  · rw [ite_eq_right hs]; exact ⟨hc, fun _ h => nomatch h⟩

theorem hStrLitDefEqStepR_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) {d : Nat} {a' : HExpr md} (st : String)
    {c : CheckCache md} (haW : a'.Wf) (haC : a'.toExpr.constsResolve env = true) (hc : c.Ok env) :
    let r := hStrLitDefEqStepR ctx a' st c
    r.2.Ok env ∧
    ∀ p, r.1 = some p →
      p.lhs.Wf ∧ p.rhs.Wf ∧
      p.lhs.toExpr.constsResolve env = true ∧ p.rhs.toExpr.constsResolve env = true ∧
      (DefEq env d p.lhs.toExpr p.rhs.toExpr → DefEq env d a'.toExpr (.lit (.strVal st))) := by
  unfold hStrLitDefEqStepR
  by_cases hs : ctx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : strLitSupported env = true := hfa.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := md) st).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := md) st).toExpr = strLitToConstructor st := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, strLitToConstructorFO_eq]
    have heC : (hStrLitToCtor (md := md) st).toExpr.constsResolve env = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup st
    obtain ⟨hc1, hunf⟩ := hUnfoldDefinition_spec hfa hwf heW heC hc
    cases hu : hUnfoldDefinition ctx (hStrLitToCtor st) c with
    | mk uOpt c1 =>
      rw [hu] at hc1 hunf
      dsimp only
      cases uOpt with
      | some eStr' =>
        obtain ⟨hw', hcr', hred', _⟩ := hunf eStr' rfl
        have hr := hred' d; rw [heE] at hr
        refine ⟨hc1, fun p hp => ?_⟩
        dsimp only at hp
        obtain rfl := Option.some.inj hp
        exact ⟨haW, hw', haC, hcr', fun hde => .redR (.trans (.strLit hsup) hr) hde⟩
      | none =>
        refine ⟨?_, fun p hp => ?_⟩
        · cases hMatchStringOfList a' <;> exact hc1
        cases a' with
        | app _ _ f x =>
          cases f with
          | const _ _ cn us =>
            cases us with
            | nil =>
              dsimp only [hMatchStringOfList] at hp
              by_cases hcn : keyEqFO cn stringOfListName = true
              · rw [ite_eq_left hcn] at hp
                dsimp only at hp
                obtain rfl := Option.some.inj hp
                have hceq : cn = stringOfListName := keyEqFO_sound hcn
                subst hceq
                have hlW : (hStrLitToCtorListNat (md := md) st).Wf := HExpr.Wf.ofExpr _
                have hlE : (hStrLitToCtorListNat (md := md) st).toExpr =
                    strLitList st.toList := by
                  unfold hStrLitToCtorListNat
                  rw [HExpr.toExpr_ofExpr, strLitToConstructorListNatFO_eq_strLitList]
                have hstc : strLitToConstructor (md := md) st =
                    .app (.const stringOfListName []) (strLitList st.toList) := by
                  rw [← strLitToConstructorFO_eq]; unfold strLitToConstructorFO
                  rw [strLitToConstructorListNatFO_eq_strLitList]
                have hlC : (hStrLitToCtorListNat (md := md) st).toExpr.constsResolve env = true := by
                  have h0 := constsResolve_strLitToConstructor hsup st
                  rw [hstc] at h0; rw [hlE]; exact (Bool.and_eq_true .. |>.mp h0).2
                refine ⟨haW.inv_app.2, hlW, (Bool.and_eq_true .. |>.mp haC).2, hlC, fun hde => ?_⟩
                rw [hlE] at hde
                exact .strLitR hsup (by rw [hstc]; exact .app .refl hde)
              · rw [ite_eq_right hcn] at hp; exact nomatch hp
            | cons _ _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
          | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
        | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
  · rw [ite_eq_right hs]; exact ⟨hc, fun _ h => nomatch h⟩

theorem hProjEntryTypeAtClosedRevC_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    {sn : Key md} {i : Nat} {entry : HProjEntry md} {us : List Level}
    {targsRev : List (HExpr md)} {pe out : HExpr md} {c c' : CheckCache md}
    (hsn : (env.find? sn).isSome = true) (hfp : ctx.findProj? sn i = some entry)
    (htw : ∀ a ∈ targsRev, a.Wf) (hpeW : pe.Wf)
    (htc : ∀ a ∈ targsRev, a.toExpr.constsResolve env = true)
    (hpeC : pe.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : hProjEntryTypeAtClosedRevC entry us targsRev pe c = .ok out c') :
    out.Wf ∧
    out.toExpr = entry.toProjEntry.typeAt us (targsRev.reverse.map HExpr.toExpr) pe.toExpr ∧
    out.toExpr.constsResolve env = true ∧
    c'.Ok env := by
  unfold hProjEntryTypeAtClosedRevC at h
  have hsubsW : ∀ x ∈ pe :: targsRev, x.Wf := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hpeW; exact htw x hm
  by_cases hcl : hAllBVarClosed (pe :: targsRev) = true
  · rw [ite_eq_left hcl] at h
    cases h
    have hcl' : ∀ x ∈ pe :: targsRev, x.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hsubsW).mp hcl
    have hbw : entry.body.Wf := hfa.findProj_wf hsn hfp
    obtain ⟨hb1W, hb1E, hc1⟩ := c.instLevelParamsC_spec hc entry.levelParams us hbw
    obtain ⟨hb2W, hb2E, hc2⟩ := CheckCache.instListClosedC_spec hc1 hb1W hsubsW hcl' 0
    have hfpE : env.findProj? sn i = some entry.toProjEntry := by
      have := hfa.findProj_of_isSome i hsn; rw [hfp] at this; exact this.symm
    have heq : ((c.instLevelParamsC entry.levelParams us entry.body).cache.instListClosedC
        (c.instLevelParamsC entry.levelParams us entry.body).val (pe :: targsRev) 0).val.toExpr =
        entry.toProjEntry.typeAt us (targsRev.reverse.map HExpr.toExpr) pe.toExpr := by
      rw [hb2E, hb1E]
      simp only [ProjEntry.typeAt, HProjEntry.toProjEntry, List.map_reverse, List.reverse_reverse,
        List.map_cons]
    have hcrOut : (entry.toProjEntry.typeAt us (targsRev.reverse.map HExpr.toExpr) pe.toExpr).constsResolve env = true :=
      constsResolve_projEntry_typeAt hwf hfpE us (targsRev.reverse.map HExpr.toExpr) pe.toExpr
        (fun a ha => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact htc x (List.mem_reverse.mp hx))
        hpeC
    exact ⟨hb2W, heq, heq ▸ hcrOut, hc2⟩
  · rw [ite_eq_right hcl] at h; exact nomatch h

/-! ## Section 1.4: `hClassifyNatRed`, `hMatchNatOffsetPair`, `hSameHeadMatch`, `hClassifyStuck`, `hClassifyProjHead` -/

theorem hClassifyNatRed_spec {md : Mode} {e : HExpr md} (he : e.Wf) :
    match hClassifyNatRed e with
    | .none => True
    | .succ b => b.Wf ∧ e.toExpr = .app (.const natSuccName []) b.toExpr
    | .pred b => b.Wf ∧ e.toExpr = .app (.const natPredName []) b.toExpr
    | .bin c a b => a.Wf ∧ b.Wf ∧ c ∈ natBinOpNames ∧
        e.toExpr = .app (.app (.const c []) a.toExpr) b.toExpr := by
  cases e with
  | app _ _ f b =>
    obtain ⟨hf, hb⟩ := he.inv_app
    cases f with
    | const _ _ c us =>
      cases us with
      | nil =>
        unfold hClassifyNatRed; dsimp only
        by_cases h1 : keyEqFO c natSuccName = true
        · rw [ite_eq_left h1]; exact ⟨hb, by rw [keyEqFO_sound h1]; rfl⟩
        · rw [ite_eq_right h1]
          by_cases h2 : keyEqFO c natPredName = true
          · rw [ite_eq_left h2]; exact ⟨hb, by rw [keyEqFO_sound h2]; rfl⟩
          · rw [ite_eq_right h2]; trivial
      | cons _ _ => trivial
    | app _ _ f0 a =>
      cases f0 with
      | const _ _ c us =>
        cases us with
        | nil =>
          unfold hClassifyNatRed; dsimp only
          by_cases hbin : isNatBinOp c = true
          · rw [ite_eq_left hbin]
            have hmem : c ∈ natBinOpNames := by
              cases c with
              | id _ | aux _ _ => exact nomatch hbin
              | role r =>
                unfold isNatBinOp at hbin
                simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hbin
                simp only [natBinOpNames, natDivModNames, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false]
                rcases hbin with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
                  simp [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName,
                    natDivName, natModName, natGcdName, natLandName, natLorName, natXorName,
                    natShiftLeftName, natShiftRightName]
            exact ⟨hf.inv_app.2, hb, hmem, rfl⟩
          · rw [ite_eq_right hbin]; trivial
        | cons _ _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

theorem hRawNatLit?_eq {md : Mode} :
    ∀ (e : HExpr md), hRawNatLit? e = rawNatLit? e.toExpr
  | .lit _ _ (.natVal _) => rfl
  | .const _ _ c [] => by
    unfold hRawNatLit? rawNatLit?; dsimp only [HExpr.toExpr]
    rw [keyEqFO_eq]; simp [beq_iff_eq]
  | .const _ _ _ (_ :: _) => rfl
  | .lit _ _ (.strVal _) | .bvar _ _ _ | .fvar _ _ _ _ | .sort _ _ _
  | .app _ _ _ _ | .lam _ _ _ _ _ | .forallE _ _ _ _ _ | .letE _ _ _ _ _ _
  | .proj _ _ _ _ _ => rfl

private theorem natOffsetAdd_false_of_none {md : Mode} :
    ∀ {e : Expr md}, natOffsetOf e = none → natOffsetAdd e = false
  | .app (.const c _) x, h => by
    unfold natOffsetOf at h
    unfold natOffsetAdd
    by_cases hc : c = natSuccName
    · rw [ite_eq_left hc] at h; exact nomatch h
    · rw [ite_eq_right hc]
  | .app (.app (.const c _) x) (.lit (.natVal m)), h => by
    unfold natOffsetOf at h
    unfold natOffsetAdd
    by_cases hc : c = natAddName
    · rw [ite_eq_left hc] at h; exact nomatch h
    · rw [ite_eq_right hc]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _
  | .lam _ _ _, _ | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl
  | .app (.bvar _) _, _ | .app (.fvar _ _) _, _ | .app (.sort _) _, _
  | .app (.lam _ _ _) _, _ | .app (.forallE _ _ _) _, _ | .app (.letE _ _ _ _) _, _
  | .app (.lit _) _, _ | .app (.proj _ _ _) _, _ => rfl
  | .app (.app (.bvar _) _) _, _ | .app (.app (.fvar _ _) _) _, _
  | .app (.app (.sort _) _) _, _ | .app (.app (.app _ _) _) _, _
  | .app (.app (.lam _ _ _) _) _, _ | .app (.app (.forallE _ _ _) _) _, _
  | .app (.app (.letE _ _ _ _) _) _, _ | .app (.app (.lit _) _) _, _
  | .app (.app (.proj _ _ _) _) _, _ => rfl
  | .app (.app (.const _ _) _) (.bvar _), _ | .app (.app (.const _ _) _) (.fvar _ _), _
  | .app (.app (.const _ _) _) (.sort _), _ | .app (.app (.const _ _) _) (.const _ _), _
  | .app (.app (.const _ _) _) (.app _ _), _ | .app (.app (.const _ _) _) (.lam _ _ _), _
  | .app (.app (.const _ _) _) (.forallE _ _ _), _ | .app (.app (.const _ _) _) (.letE _ _ _ _), _
  | .app (.app (.const _ _) _) (.lit (.strVal _)), _ | .app (.app (.const _ _) _) (.proj _ _ _), _ => rfl

theorem hNatOffsetView_spec {md : Mode} {env : Env md} :
    ∀ {e : HExpr md}, e.Wf → e.toExpr.constsResolve env = true →
      match hNatOffsetView e with
      | .none => natOffsetOf e.toExpr = none
      | .hit base k usedAdd =>
        base.Wf ∧
        (base.toExpr.constsResolve env = true ∨ base.toExpr = .lit (.natVal 0)) ∧
        natOffsetOf e.toExpr = some (base.toExpr, k) ∧
        natOffsetAdd e.toExpr = usedAdd ∧
        (usedAdd = true → (env.find? natAddName).isSome = true) ∧
        (k = 0 → natLitSupported env = true →
          natAddTyOk (env.find? natAddName) = true → ∀ d, Red env d e.toExpr base.toExpr)
  | .lit _ _ (.natVal n), _, _ =>
    ⟨.lit _, Or.inr rfl, rfl, rfl, (fun h => nomatch h),
      (fun h0 _ _ _ => by subst h0; exact .refl)⟩
  | .app _ _ (.const _ _ c us) arg, he, hcr => by
    unfold hNatOffsetView
    by_cases hs : keyEqFO c natSuccName = true
    · rw [ite_eq_left hs]
      have hc : c = natSuccName := keyEqFO_sound hs; subst hc
      have haW := he.inv_app.2
      have haC : arg.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hcr).2
      have ih := hNatOffsetView_spec haW haC
      cases hv : hNatOffsetView arg with
      | hit b k ua =>
        rw [hv] at ih
        obtain ⟨hbW, hbC, hno, hna, hadd, _⟩ := ih
        refine ⟨hbW, hbC, ?_, ?_, hadd, (fun h0 => by omega)⟩
        · simp only [HExpr.toExpr, natOffsetOf, ↓reduceIte, hno, natOffsetStep]
        · simp only [HExpr.toExpr, natOffsetAdd, ↓reduceIte, hna]
      | none =>
        rw [hv] at ih
        refine ⟨haW, Or.inl haC, ?_, ?_, (fun h => nomatch h), (fun h0 => by omega)⟩
        · simp only [HExpr.toExpr, natOffsetOf, ↓reduceIte, ih, natOffsetStep]
        · simp only [HExpr.toExpr, natOffsetAdd, ↓reduceIte]
          exact natOffsetAdd_false_of_none ih
    · rw [ite_eq_right hs]
      have hne : c ≠ natSuccName := fun h0 => hs (h0 ▸ keyEqFO_refl _)
      simp [HExpr.toExpr, natOffsetOf, hne]
  | .app _ _ (.app _ _ (.const _ _ c us) x) (.lit _ _ (.natVal m)), he, hcr => by
    unfold hNatOffsetView
    by_cases ha : keyEqFO c natAddName = true
    · rw [ite_eq_left ha]
      have hc : c = natAddName := keyEqFO_sound ha; subst hc
      have hxW := he.inv_app.1.inv_app.2
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hcr
      have haddRes : (env.find? natAddName).isSome = true := hcr.1.1
      have hxC : x.toExpr.constsResolve env = true := hcr.1.2
      have ih := hNatOffsetView_spec hxW hxC
      cases hv : hNatOffsetView x with
      | hit b k ua =>
        rw [hv] at ih
        obtain ⟨hbW, hbC, hno, _, _, hred0⟩ := ih
        refine ⟨hbW, hbC, ?_, ?_, (fun _ => haddRes), (fun hkm hns haddOk d => ?_)⟩
        · simp only [HExpr.toExpr, natOffsetOf, ↓reduceIte, hno, natOffsetStep]
        · simp only [HExpr.toExpr, natOffsetAdd, ↓reduceIte]
        · have hk0 : k = 0 := by omega
          have hm0 : m = 0 := by omega
          subst hm0
          exact .trans (.natAddZero hns haddOk .refl rfl) (hred0 hk0 hns haddOk d)
      | none =>
        rw [hv] at ih
        refine ⟨hxW, Or.inl hxC, ?_, ?_, (fun _ => haddRes), (fun hm0 hns haddOk d => ?_)⟩
        · simp only [HExpr.toExpr, natOffsetOf, ↓reduceIte, ih, natOffsetStep]
        · simp only [HExpr.toExpr, natOffsetAdd, ↓reduceIte]
        · subst hm0; exact .natAddZero hns haddOk .refl rfl
    · rw [ite_eq_right ha]
      have hne : c ≠ natAddName := fun h0 => ha (h0 ▸ keyEqFO_refl _)
      simp [HExpr.toExpr, natOffsetOf, hne]
  | .bvar _ _ _, _, _ | .fvar _ _ _ _, _, _ | .sort _ _ _, _, _ | .const _ _ _ _, _, _
  | .lam _ _ _ _ _, _, _ | .forallE _ _ _ _ _, _, _ | .letE _ _ _ _ _ _, _, _
  | .lit _ _ (.strVal _), _, _ | .proj _ _ _ _ _, _, _ => rfl
  | .app _ _ (.bvar _ _ _) _, _, _ | .app _ _ (.fvar _ _ _ _) _, _, _
  | .app _ _ (.sort _ _ _) _, _, _ | .app _ _ (.lam _ _ _ _ _) _, _, _
  | .app _ _ (.forallE _ _ _ _ _) _, _, _ | .app _ _ (.letE _ _ _ _ _ _) _, _, _
  | .app _ _ (.lit _ _ _) _, _, _ | .app _ _ (.proj _ _ _ _ _) _, _, _ => rfl
  | .app _ _ (.app _ _ (.bvar _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.fvar _ _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.sort _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.app _ _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.lam _ _ _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.forallE _ _ _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.letE _ _ _ _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.lit _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.proj _ _ _ _ _) _) _, _, _ => rfl
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.bvar _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.fvar _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.sort _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.const _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.app _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.lam _ _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.forallE _ _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.letE _ _ _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.lit _ _ (.strVal _)), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.proj _ _ _ _ _), _, _ => rfl

theorem hMatchNatOffsetPair_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {d : Nat} {a b : HExpr md}
    (haW : a.Wf) (hbW : b.Wf)
    (haC : a.toExpr.constsResolve env = true) (hbC : b.toExpr.constsResolve env = true) :
    match hMatchNatOffsetPair a b with
    | .none => True
    | .eq ba bb needsAdd =>
      ctx.hasNat = true → (!needsAdd || hNatAddTyOk ctx) = true →
      ba.Wf ∧ bb.Wf ∧ ba.toExpr.constsResolve env = true ∧ bb.toExpr.constsResolve env = true ∧
      (DefEq env d ba.toExpr bb.toExpr → DefEq env d a.toExpr b.toExpr)
    | .zeroL ba =>
      ctx.hasNat = true → hNatAddTyOk ctx = true →
      ba.Wf ∧ ba.toExpr.constsResolve env = true ∧ Red env d a.toExpr ba.toExpr
    | .zeroR bb =>
      ctx.hasNat = true → hNatAddTyOk ctx = true →
      bb.Wf ∧ bb.toExpr.constsResolve env = true ∧ Red env d b.toExpr bb.toExpr := by
  have hbaseCr : ∀ {x : HExpr md},
      (x.toExpr.constsResolve env = true ∨ x.toExpr = .lit (.natVal 0)) →
      natLitSupported env = true → x.toExpr.constsResolve env = true := by
    intro x hx hns
    rcases hx with h1 | h2
    · exact h1
    · rw [h2]; exact constsResolve_natLit_expr hns 0
  unfold hMatchNatOffsetPair
  have iha := hNatOffsetView_spec (env := env) haW haC
  have ihb := hNatOffsetView_spec (env := env) hbW hbC
  cases hva : hNatOffsetView a with
  | hit ba ka uaa =>
    rw [hva] at iha; dsimp only
    obtain ⟨hbaW, hbaC, hnoA, hnaA, haddA, hredA⟩ := iha
    cases hvb : hNatOffsetView b with
    | hit bb kb uab =>
      rw [hvb] at ihb; dsimp only
      obtain ⟨hbbW, hbbC, hnoB, hnaB, haddB, hredB⟩ := ihb
      by_cases hkeq : Nat.beq ka kb = true
      · rw [ite_eq_left hkeq]
        intro hnat hadd
        have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
        have hkk : ka = kb := Nat.eq_of_beq_eq_true hkeq; subst hkk
        refine ⟨hbaW, hbbW, hbaseCr hbaC hns, hbaseCr hbbC hns, fun hde => ?_⟩
        refine .natOffset hns (fun hor => ?_) hnoA hnoB hde
        rw [hnaA, hnaB] at hor
        have hneed : (uaa || uab) = true := by
          rcases hor with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [hneed] at hadd
        have haddOk : hNatAddTyOk ctx = true := by simpa using hadd
        have haddRes : (env.find? natAddName).isSome = true := by
          rcases hor with h1 | h2
          · exact haddA h1
          · exact haddB h2
        exact hNatAddTyOk_sound hfa haddRes haddOk
      · rw [ite_eq_right hkeq]
        by_cases hza : (Nat.beq ka 0 && uaa) = true
        · rw [ite_eq_left hza]
          intro hnat hadd
          simp only [Bool.and_eq_true] at hza
          have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
          exact ⟨hbaW, hbaseCr hbaC hns,
            hredA (Nat.eq_of_beq_eq_true hza.1) hns (hNatAddTyOk_sound hfa (haddA hza.2) hadd) d⟩
        · rw [ite_eq_right hza]
          by_cases hzb : (Nat.beq kb 0 && uab) = true
          · rw [ite_eq_left hzb]
            intro hnat hadd
            simp only [Bool.and_eq_true] at hzb
            have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
            exact ⟨hbbW, hbaseCr hbbC hns,
              hredB (Nat.eq_of_beq_eq_true hzb.1) hns (hNatAddTyOk_sound hfa (haddB hzb.2) hadd) d⟩
          · rw [ite_eq_right hzb]; trivial
    | none =>
      dsimp only
      by_cases hza : (Nat.beq ka 0 && uaa) = true
      · rw [ite_eq_left hza]
        intro hnat hadd
        simp only [Bool.and_eq_true] at hza
        have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
        exact ⟨hbaW, hbaseCr hbaC hns,
          hredA (Nat.eq_of_beq_eq_true hza.1) hns (hNatAddTyOk_sound hfa (haddA hza.2) hadd) d⟩
      · rw [ite_eq_right hza]; trivial
  | none =>
    dsimp only
    cases hvb : hNatOffsetView b with
    | hit bb kb uab =>
      rw [hvb] at ihb; dsimp only
      obtain ⟨hbbW, hbbC, _, _, haddB, hredB⟩ := ihb
      by_cases hzb : (Nat.beq kb 0 && uab) = true
      · rw [ite_eq_left hzb]
        intro hnat hadd
        simp only [Bool.and_eq_true] at hzb
        have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
        exact ⟨hbbW, hbaseCr hbbC hns,
          hredB (Nat.eq_of_beq_eq_true hzb.1) hns (hNatAddTyOk_sound hfa (haddB hzb.2) hadd) d⟩
      · rw [ite_eq_right hzb]; trivial
    | none => trivial

theorem hClassifyProjHead_spec {md : Mode} {env : Env md} {fn' : HExpr md}
    {argsRev : List (HExpr md)} (hfnW : fn'.Wf) (hfnC : fn'.toExpr.constsResolve env = true)
    (hargsW : ∀ a ∈ argsRev, a.Wf ∧ a.toExpr.constsResolve env = true) :
    match hClassifyProjHead fn' argsRev with
    | .beta lamFn bArgs =>
      lamFn.Wf ∧ lamFn.toExpr.constsResolve env = true ∧
      (∀ a ∈ bArgs, a.Wf ∧ a.toExpr.constsResolve env = true) ∧
      Expr.mkAppN fn'.toExpr (argsRev.reverse.map HExpr.toExpr) =
        Expr.mkAppN lamFn.toExpr (bArgs.map HExpr.toExpr)
    | .constSpine n us cArgsRev =>
      (env.find? n).isSome = true ∧
      (∀ a ∈ cArgsRev, a.Wf ∧ a.toExpr.constsResolve env = true) ∧
      Expr.mkAppN fn'.toExpr (argsRev.reverse.map HExpr.toExpr) =
        Expr.mkAppN (.const n us) (cArgsRev.reverse.map HExpr.toExpr)
    | .stuck => True := by
  unfold hClassifyProjHead
  cases fn' with
  | lam _ _ _ _ _ =>
    refine ⟨hfnW, hfnC, ?_, ?_⟩
    · intro a ha; rw [hListRevFast_eq] at ha; exact hargsW a (List.mem_reverse.mp ha)
    · rw [hListRevFast_eq]
  | const _ _ n us => exact ⟨hfnC, hargsW, rfl⟩
  | app hh mm f a =>
    dsimp only
    obtain ⟨hspFnW, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineRev_spec hfnW
    cases hhd : (hCollectAppSpineRev (.app hh mm f a)).fn with
    | const _ _ n us =>
      rw [hhd] at hspFnE
      dsimp only [hExprAsConst?]
      have hn : (env.find? n).isSome = true := by
        have := constsResolve_getAppFn hfnC; rw [← hspFnE] at this; exact this
      have hspAC : ∀ x ∈ (hCollectAppSpineRev (.app hh mm f a)).argsRev, x.toExpr.constsResolve env = true := by
        intro x hx
        have hmem : x.toExpr ∈ (HExpr.app hh mm f a).toExpr.getAppArgs.reverse :=
          hspAE ▸ List.mem_map_of_mem hx
        exact constsResolve_getAppArgs hfnC x.toExpr (List.mem_reverse.mp hmem)
      refine ⟨hn, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hargsW x h1
        · exact ⟨hspAW x h2, hspAC x h2⟩
      · have hmk : Expr.mkAppN (.const n us) ((HExpr.app hh mm f a).toExpr.getAppArgs) =
            (HExpr.app hh mm f a).toExpr := by
          have := Expr.mkAppN_getApp' (HExpr.app hh mm f a).toExpr
          rw [← hspFnE] at this; exact this
        have hrev : (argsRev ++ (hCollectAppSpineRev (.app hh mm f a)).argsRev).reverse.map HExpr.toExpr =
            (HExpr.app hh mm f a).toExpr.getAppArgs ++ argsRev.reverse.map HExpr.toExpr := by
          rw [List.reverse_append, List.map_append, List.map_reverse, hspAE, List.reverse_reverse]
        have hmkApp : ∀ (xs ys : List (Expr md)) (fn0 : Expr md),
            fn0.mkAppN (xs ++ ys) = (fn0.mkAppN xs).mkAppN ys := by
          intro xs ys; induction xs with
          | nil => intro _; rfl
          | cons x xs ih => intro fn0; exact ih (.app fn0 x)
        rw [hrev, hmkApp, hmk]
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      trivial
  | _ => trivial

theorem hSameHeadMatch_spec {md : Mode} {env : Env md} {d : Nat} {a' b' : HExpr md}
    (haW : a'.Wf) (hbW : b'.Wf)
    (haC : a'.toExpr.constsResolve env = true) (hbC : b'.toExpr.constsResolve env = true) :
    match hSameHeadMatch a' b' with
    | .constEq us us' as bs =>
      (∀ x ∈ as, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      (∀ x ∈ bs, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      ((∀ φ, Level.EvalEqList φ us us') →
        DefEqList env d (as.map HExpr.toExpr) (bs.map HExpr.toExpr) →
        DefEq env d a'.toExpr b'.toExpr)
    | .fvarEq as bs =>
      (∀ x ∈ as, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      (∀ x ∈ bs, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      (DefEqList env d (as.map HExpr.toExpr) (bs.map HExpr.toExpr) →
        DefEq env d a'.toExpr b'.toExpr)
    | .none => True := by
  unfold hSameHeadMatch; dsimp only
  obtain ⟨_, haAW, haFnE, haAE⟩ := hCollectAppSpineRev_spec haW
  obtain ⟨_, hbAW, hbFnE, hbAE⟩ := hCollectAppSpineRev_spec hbW
  have haAC : ∀ x ∈ (hCollectAppSpineRev a').argsRev, x.toExpr.constsResolve env = true := fun x hx =>
    constsResolve_getAppArgs haC x.toExpr (List.mem_reverse.mp (haAE ▸ List.mem_map_of_mem hx))
  have hbAC : ∀ x ∈ (hCollectAppSpineRev b').argsRev, x.toExpr.constsResolve env = true := fun x hx =>
    constsResolve_getAppArgs hbC x.toExpr (List.mem_reverse.mp (hbAE ▸ List.mem_map_of_mem hx))
  cases hfaSp : (hCollectAppSpineRev a').fn with
  | const _ _ n us =>
    rw [hfaSp] at haFnE
    cases hfbSp : (hCollectAppSpineRev b').fn with
    | const _ _ n' us' =>
      rw [hfbSp] at hbFnE
      dsimp only [hExprAsConst?]
      by_cases hcond : (keyEqArr n n' && Nat.beq (hCollectAppSpineRev a').argsRev.length
          (hCollectAppSpineRev b').argsRev.length) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true] at hcond
        have hn : n = n' := keyEqArr_sound hcond.1; subst hn
        refine ⟨fun x hx => ⟨haAW x hx, haAC x hx⟩, fun x hx => ⟨hbAW x hx, hbAC x hx⟩,
          fun hus hargs => ?_⟩
        have hr := DefEqList_reverse hargs
        rw [haAE, hbAE, List.reverse_reverse, List.reverse_reverse] at hr
        exact .constSpine haFnE.symm hbFnE.symm hus hr
      · rw [ite_eq_right hcond]; trivial
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      trivial
  | fvar _ _ i ty₁ =>
    rw [hfaSp] at haFnE
    cases hfbSp : (hCollectAppSpineRev b').fn with
    | fvar _ _ j ty₂ =>
      rw [hfbSp] at hbFnE
      dsimp only [hExprAsFvarIdx?]
      by_cases hcond : (Nat.beq i j && Nat.beq (hCollectAppSpineRev a').argsRev.length
          (hCollectAppSpineRev b').argsRev.length) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true] at hcond
        have hij : i = j := Nat.eq_of_beq_eq_true hcond.1; subst hij
        refine ⟨fun x hx => ⟨haAW x hx, haAC x hx⟩, fun x hx => ⟨hbAW x hx, hbAC x hx⟩,
          fun hargs => ?_⟩
        have hr := DefEqList_reverse hargs
        rw [haAE, hbAE, List.reverse_reverse, List.reverse_reverse] at hr
        exact .spine (by rw [← haFnE, ← hbFnE]; exact .fvar) hr
      · rw [ite_eq_right hcond]; trivial
    | bvar _ _ _ | const _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      trivial
  | bvar _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    trivial

theorem hClassifyStuck_spec {md : Mode} {env : Env md} {d : Nat} {a' b' : HExpr md}
    (haW : a'.Wf) (hbW : b'.Wf)
    (haC : a'.toExpr.constsResolve env = true) (hbC : b'.toExpr.constsResolve env = true) :
    match hClassifyStuck a' b' with
    | .okTrue => DefEq env d a'.toExpr b'.toExpr
    | .okFalse => True
    | .eqLevel u v => (∀ φ, Level.eval φ u = Level.eval φ v) → DefEq env d a'.toExpr b'.toExpr
    | .eqConst us us' => (∀ φ, Level.EvalEqList φ us us') → DefEq env d a'.toExpr b'.toExpr
    | .defeqPair x y =>
      x.Wf ∧ y.Wf ∧ x.toExpr.constsResolve env = true ∧ y.toExpr.constsResolve env = true ∧
      (DefEq env d x.toExpr y.toExpr → DefEq env d a'.toExpr b'.toExpr)
    | .strLitL st => a'.toExpr = .lit (.strVal st)
    | .strLitR st => b'.toExpr = .lit (.strVal st)
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      ty₁.Wf ∧ body₁.Wf ∧ ty₂.Wf ∧ body₂.Wf ∧
      ty₁.toExpr.constsResolve env = true ∧ body₁.toExpr.constsResolve env = true ∧
      ty₂.toExpr.constsResolve env = true ∧ body₂.toExpr.constsResolve env = true ∧
      (if isForall then a'.toExpr = .forallE ty₁.toExpr body₁.toExpr m₁ ∧
                        b'.toExpr = .forallE ty₂.toExpr body₂.toExpr m₂
       else a'.toExpr = .lam ty₁.toExpr body₁.toExpr m₁ ∧
            b'.toExpr = .lam ty₂.toExpr body₂.toExpr m₂)
    | .appApp fn₁ fn₂ as₁ as₂ =>
      fn₁.Wf ∧ fn₂.Wf ∧ fn₁.toExpr.constsResolve env = true ∧ fn₂.toExpr.constsResolve env = true ∧
      (∀ x ∈ as₁, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      (∀ x ∈ as₂, x.Wf ∧ x.toExpr.constsResolve env = true) ∧
      (DefEq env d fn₁.toExpr fn₂.toExpr →
        DefEqList env d (as₁.map HExpr.toExpr) (as₂.map HExpr.toExpr) →
        DefEq env d a'.toExpr b'.toExpr)
    | .projSub e₁ e₂ =>
      e₁.Wf ∧ e₂.Wf ∧ e₁.toExpr.constsResolve env = true ∧ e₂.toExpr.constsResolve env = true ∧
      (DefEq env d e₁.toExpr e₂.toExpr → DefEq env d a'.toExpr b'.toExpr)
    | .etaL ty₁ body₁ m₁ =>
      ty₁.Wf ∧ body₁.Wf ∧ ty₁.toExpr.constsResolve env = true ∧ body₁.toExpr.constsResolve env = true ∧
      a'.toExpr = .lam ty₁.toExpr body₁.toExpr m₁
    | .etaR ty₂ body₂ m₂ =>
      ty₂.Wf ∧ body₂.Wf ∧ ty₂.toExpr.constsResolve env = true ∧ body₂.toExpr.constsResolve env = true ∧
      b'.toExpr = .lam ty₂.toExpr body₂.toExpr m₂
    | .irrel => True := by
  have hetaR : ∀ (a0 : HExpr md) {x : HExpr md}, x.Wf → x.toExpr.constsResolve env = true →
      match hStuckEtaROrIrrel x with
      | .okTrue => DefEq env d a0.toExpr x.toExpr
      | .okFalse => True
      | .eqLevel u v => (∀ φ, Level.eval φ u = Level.eval φ v) → DefEq env d a0.toExpr x.toExpr
      | .eqConst us us' => (∀ φ, Level.EvalEqList φ us us') → DefEq env d a0.toExpr x.toExpr
      | .defeqPair x' y' =>
        x'.Wf ∧ y'.Wf ∧ x'.toExpr.constsResolve env = true ∧ y'.toExpr.constsResolve env = true ∧
        (DefEq env d x'.toExpr y'.toExpr → DefEq env d a0.toExpr x.toExpr)
      | .strLitL st => a0.toExpr = .lit (.strVal st)
      | .strLitR st => x.toExpr = .lit (.strVal st)
      | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
        ty₁.Wf ∧ body₁.Wf ∧ ty₂.Wf ∧ body₂.Wf ∧
        ty₁.toExpr.constsResolve env = true ∧ body₁.toExpr.constsResolve env = true ∧
        ty₂.toExpr.constsResolve env = true ∧ body₂.toExpr.constsResolve env = true ∧
        (if isForall then a0.toExpr = .forallE ty₁.toExpr body₁.toExpr m₁ ∧
                          x.toExpr = .forallE ty₂.toExpr body₂.toExpr m₂
         else a0.toExpr = .lam ty₁.toExpr body₁.toExpr m₁ ∧
              x.toExpr = .lam ty₂.toExpr body₂.toExpr m₂)
      | .appApp fn₁ fn₂ as₁ as₂ =>
        fn₁.Wf ∧ fn₂.Wf ∧ fn₁.toExpr.constsResolve env = true ∧ fn₂.toExpr.constsResolve env = true ∧
        (∀ z ∈ as₁, z.Wf ∧ z.toExpr.constsResolve env = true) ∧
        (∀ z ∈ as₂, z.Wf ∧ z.toExpr.constsResolve env = true) ∧
        (DefEq env d fn₁.toExpr fn₂.toExpr →
          DefEqList env d (as₁.map HExpr.toExpr) (as₂.map HExpr.toExpr) →
          DefEq env d a0.toExpr x.toExpr)
      | .projSub e₁ e₂ =>
        e₁.Wf ∧ e₂.Wf ∧ e₁.toExpr.constsResolve env = true ∧ e₂.toExpr.constsResolve env = true ∧
        (DefEq env d e₁.toExpr e₂.toExpr → DefEq env d a0.toExpr x.toExpr)
      | .etaL ty₁ body₁ m₁ =>
        ty₁.Wf ∧ body₁.Wf ∧ ty₁.toExpr.constsResolve env = true ∧ body₁.toExpr.constsResolve env = true ∧
        a0.toExpr = .lam ty₁.toExpr body₁.toExpr m₁
      | .etaR ty₂ body₂ m₂ =>
        ty₂.Wf ∧ body₂.Wf ∧ ty₂.toExpr.constsResolve env = true ∧ body₂.toExpr.constsResolve env = true ∧
        x.toExpr = .lam ty₂.toExpr body₂.toExpr m₂
      | .irrel => True := by
    intro a0 x hxW hxC
    cases x with
    | lam _ _ t b m =>
      obtain ⟨htW, hbW'⟩ := hxW.inv_lam
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hxC
      exact ⟨htW, hbW', hxC.1, hxC.2, rfl⟩
    | _ => trivial
  have hstrOrEtaR : ∀ (a0 : HExpr md) {x : HExpr md}, x.Wf → x.toExpr.constsResolve env = true →
      match hStuckStrLitROrEtaROrIrrel x with
      | .okTrue => DefEq env d a0.toExpr x.toExpr
      | .okFalse => True
      | .eqLevel u v => (∀ φ, Level.eval φ u = Level.eval φ v) → DefEq env d a0.toExpr x.toExpr
      | .eqConst us us' => (∀ φ, Level.EvalEqList φ us us') → DefEq env d a0.toExpr x.toExpr
      | .defeqPair x' y' =>
        x'.Wf ∧ y'.Wf ∧ x'.toExpr.constsResolve env = true ∧ y'.toExpr.constsResolve env = true ∧
        (DefEq env d x'.toExpr y'.toExpr → DefEq env d a0.toExpr x.toExpr)
      | .strLitL st => a0.toExpr = .lit (.strVal st)
      | .strLitR st => x.toExpr = .lit (.strVal st)
      | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
        ty₁.Wf ∧ body₁.Wf ∧ ty₂.Wf ∧ body₂.Wf ∧
        ty₁.toExpr.constsResolve env = true ∧ body₁.toExpr.constsResolve env = true ∧
        ty₂.toExpr.constsResolve env = true ∧ body₂.toExpr.constsResolve env = true ∧
        (if isForall then a0.toExpr = .forallE ty₁.toExpr body₁.toExpr m₁ ∧
                          x.toExpr = .forallE ty₂.toExpr body₂.toExpr m₂
         else a0.toExpr = .lam ty₁.toExpr body₁.toExpr m₁ ∧
              x.toExpr = .lam ty₂.toExpr body₂.toExpr m₂)
      | .appApp fn₁ fn₂ as₁ as₂ =>
        fn₁.Wf ∧ fn₂.Wf ∧ fn₁.toExpr.constsResolve env = true ∧ fn₂.toExpr.constsResolve env = true ∧
        (∀ z ∈ as₁, z.Wf ∧ z.toExpr.constsResolve env = true) ∧
        (∀ z ∈ as₂, z.Wf ∧ z.toExpr.constsResolve env = true) ∧
        (DefEq env d fn₁.toExpr fn₂.toExpr →
          DefEqList env d (as₁.map HExpr.toExpr) (as₂.map HExpr.toExpr) →
          DefEq env d a0.toExpr x.toExpr)
      | .projSub e₁ e₂ =>
        e₁.Wf ∧ e₂.Wf ∧ e₁.toExpr.constsResolve env = true ∧ e₂.toExpr.constsResolve env = true ∧
        (DefEq env d e₁.toExpr e₂.toExpr → DefEq env d a0.toExpr x.toExpr)
      | .etaL ty₁ body₁ m₁ =>
        ty₁.Wf ∧ body₁.Wf ∧ ty₁.toExpr.constsResolve env = true ∧ body₁.toExpr.constsResolve env = true ∧
        a0.toExpr = .lam ty₁.toExpr body₁.toExpr m₁
      | .etaR ty₂ body₂ m₂ =>
        ty₂.Wf ∧ body₂.Wf ∧ ty₂.toExpr.constsResolve env = true ∧ body₂.toExpr.constsResolve env = true ∧
        x.toExpr = .lam ty₂.toExpr body₂.toExpr m₂
      | .irrel => True := by
    intro a0 x hxW hxC
    cases x with
    | lam _ _ t b m =>
      obtain ⟨htW, hbW'⟩ := hxW.inv_lam
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hxC
      exact ⟨htW, hbW', hxC.1, hxC.2, rfl⟩
    | lit _ _ l => cases l <;> trivial
    | _ => trivial
  unfold hClassifyStuck
  cases a' with
  | sort h1 m1 u =>
    cases b' with
    | sort _ _ v => exact fun h => .sort h
    | _ => exact hetaR (.sort h1 m1 u) hbW hbC
  | lit _ _ l₁ =>
    unfold hClassifyStuckLitL; dsimp only
    cases l₁ with
    | strVal st =>
      cases b' with
      | lit _ _ l₂ =>
        dsimp only
        by_cases h : litEqFO (.strVal st) l₂ = true
        · rw [ite_eq_left h]; rw [litEqFO_sound h]; exact .refl
        · rw [ite_eq_right h]; trivial
      | const _ _ _ _ | app _ _ _ _ | fvar _ _ _ _ | proj _ _ _ _ _ => rfl
      | lam _ _ t b m =>
        obtain ⟨htW, hbW'⟩ := hbW.inv_lam
        simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hbC
        exact ⟨htW, hbW', hbC.1, hbC.2, rfl⟩
      | _ => trivial
    | natVal n =>
      cases b' with
      | lit _ _ l₂ =>
        dsimp only
        by_cases h : litEqFO (.natVal n) l₂ = true
        · rw [ite_eq_left h]; rw [litEqFO_sound h]; exact .refl
        · rw [ite_eq_right h]; trivial
      | const _ _ c us =>
        cases us with
        | nil =>
          dsimp only
          by_cases hc : keyEqArr c natZeroName = true
          · rw [ite_eq_left hc]
            have hceq : c = natZeroName := keyEqArr_sound hc; subst hceq
            by_cases h0 : Nat.beq n 0 = true
            · rw [ite_eq_left h0]; rw [Nat.eq_of_beq_eq_true h0]; exact .natZero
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
                refine ⟨.lit _, hbW.inv_app.2, ?_, (Bool.and_eq_true .. |>.mp hbC).2, fun hde => ?_⟩
                · rw [HExpr.toExpr_mkLit]; exact haC
                · rw [HExpr.toExpr_mkLit] at hde; exact .natSucc hde
              · rw [ite_eq_right hc]; trivial
          | cons _ _ => trivial
        | _ => trivial
      | lam _ _ t b m =>
        obtain ⟨htW, hbW'⟩ := hbW.inv_lam
        simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hbC
        exact ⟨htW, hbW', hbC.1, hbC.2, rfl⟩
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
            · rw [ite_eq_left h0]; rw [Nat.eq_of_beq_eq_true h0]; exact .natZeroR
            · rw [ite_eq_right h0]; trivial
          · rw [ite_eq_right hc]; trivial
        | cons _ _ => trivial
      | strVal _ => rfl
    | const _ _ n' us' =>
      dsimp only
      by_cases hc : keyEqArr n n' = true
      · rw [ite_eq_left hc]
        have hceq : n = n' := keyEqArr_sound hc; subst hceq
        exact fun hus => .const hus
      · rw [ite_eq_right hc]; trivial
    | lam _ _ t b m =>
      obtain ⟨htW, hbW'⟩ := hbW.inv_lam
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hbC
      exact ⟨htW, hbW', hbC.1, hbC.2, rfl⟩
    | _ => trivial
  | fvar h1 m1 i ty₁ =>
    cases b' with
    | fvar _ _ j ty₂ =>
      dsimp only [hExprAsFvarIdx?]
      by_cases h : Nat.beq i j = true
      · rw [ite_eq_left h]; rw [Nat.eq_of_beq_eq_true h]; exact .fvar
      · rw [ite_eq_right h]; trivial
    | _ => exact hstrOrEtaR (.fvar h1 m1 i ty₁) hbW hbC
  | forallE h1 m1 ty₁ body₁ m₁ =>
    cases b' with
    | forallE _ _ ty₂ body₂ m₂ =>
      obtain ⟨ht1, hb1⟩ := haW.inv_forallE
      obtain ⟨ht2, hb2⟩ := hbW.inv_forallE
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at haC hbC
      exact ⟨ht1, hb1, ht2, hb2, haC.1, haC.2, hbC.1, hbC.2, rfl, rfl⟩
    | _ => exact hetaR (.forallE h1 m1 ty₁ body₁ m₁) hbW hbC
  | lam _ _ ty₁ body₁ m₁ =>
    obtain ⟨ht1, hb1⟩ := haW.inv_lam
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at haC
    cases b' with
    | lam _ _ ty₂ body₂ m₂ =>
      obtain ⟨ht2, hb2⟩ := hbW.inv_lam
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hbC
      exact ⟨ht1, hb1, ht2, hb2, haC.1, haC.2, hbC.1, hbC.2, rfl, rfl⟩
    | _ => exact ⟨ht1, hb1, haC.1, haC.2, rfl⟩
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
                refine ⟨haW.inv_app.2, .lit _, (Bool.and_eq_true .. |>.mp haC).2, ?_, fun hde => ?_⟩
                · rw [HExpr.toExpr_mkLit]; exact hbC
                · rw [HExpr.toExpr_mkLit] at hde; exact .natSuccR hde
              · rw [ite_eq_right hc]; trivial
          | cons _ _ => trivial
        | _ => trivial
      | strVal _ => rfl
    | app hh2 mm2 f₂ a₂ =>
      dsimp only
      obtain ⟨hf1W, ha1W⟩ := haW.inv_app
      obtain ⟨hsp1FnW, hsp1AW, hsp1FnE, hsp1AE⟩ := hCollectAppSpineRev_spec hf1W
      obtain ⟨hsp2FnW, hsp2AW, hsp2FnE, hsp2AE⟩ := hCollectAppSpineRev_spec hbW
      by_cases hlen : Nat.beq (a₁ :: (hCollectAppSpineRev f₁).argsRev).length
          (hCollectAppSpineRev (.app hh2 mm2 f₂ a₂)).argsRev.length = true
      · rw [ite_eq_left hlen]
        have ha1C : a₁.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp haC).2
        have hf1C : f₁.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp haC).1
        have hfn1C : (hCollectAppSpineRev f₁).fn.toExpr.constsResolve env = true :=
          hsp1FnE ▸ constsResolve_getAppFn hf1C
        have hfn2C : (hCollectAppSpineRev (.app hh2 mm2 f₂ a₂)).fn.toExpr.constsResolve env = true :=
          hsp2FnE ▸ constsResolve_getAppFn hbC
        have hargs1 : ∀ x ∈ a₁ :: (hCollectAppSpineRev f₁).argsRev, x.Wf ∧ x.toExpr.constsResolve env = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact ⟨ha1W, ha1C⟩
          · exact ⟨hsp1AW x hm, constsResolve_getAppArgs hf1C x.toExpr (List.mem_reverse.mp (hsp1AE ▸ List.mem_map_of_mem hm))⟩
        have hargs2 : ∀ x ∈ (hCollectAppSpineRev (.app hh2 mm2 f₂ a₂)).argsRev, x.Wf ∧ x.toExpr.constsResolve env = true := by
          intro x hx
          exact ⟨hsp2AW x hx, constsResolve_getAppArgs hbC x.toExpr (List.mem_reverse.mp (hsp2AE ▸ List.mem_map_of_mem hx))⟩
        refine ⟨hsp1FnW, hsp2FnW, hfn1C, hfn2C, hargs1, hargs2, fun hfnDe hargsDe => ?_⟩
        have hr := DefEqList_reverse hargsDe
        have hmap1 : ((a₁ :: (hCollectAppSpineRev f₁).argsRev).map HExpr.toExpr).reverse =
            (HExpr.app hh1 mm1 f₁ a₁).toExpr.getAppArgs := by
          simp only [List.map_cons, hsp1AE, List.reverse_cons, List.reverse_reverse, HExpr.toExpr, Expr.getAppArgs]
        have hmap2 : ((hCollectAppSpineRev (.app hh2 mm2 f₂ a₂)).argsRev.map HExpr.toExpr).reverse =
            (HExpr.app hh2 mm2 f₂ a₂).toExpr.getAppArgs := by
          rw [hsp2AE, List.reverse_reverse]
        rw [hmap1, hmap2] at hr
        rw [hsp1FnE, hsp2FnE] at hfnDe
        exact .spine hfnDe hr
      · rw [ite_eq_right hlen]; trivial
    | lam _ _ t b m =>
      obtain ⟨htW, hbW'⟩ := hbW.inv_lam
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hbC
      exact ⟨htW, hbW', hbC.1, hbC.2, rfl⟩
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
        exact ⟨haW.inv_proj, hbW.inv_proj, (Bool.and_eq_true .. |>.mp haC).2,
          (Bool.and_eq_true .. |>.mp hbC).2, fun hde => .proj hde⟩
      · rw [ite_eq_right h]; trivial
    | _ => exact hstrOrEtaR (.proj h1 m1 s₁ i₁ e₁) hbW hbC
  | bvar h1 m1 i => exact hetaR (.bvar h1 m1 i) hbW hbC
  | letE h1 m1 ty v b lm => exact hetaR (.letE h1 m1 ty v b lm) hbW hbC

/-! ## Section 2: Mutual Soundness of Core Cached Functions (`CoreCachedSound`) -/

/-! ### Section 2.0: Compact Structural, Scoping & `fvarBoundDeep` Helpers -/

private theorem red_mkAppN_fn {md : Mode} {env : Env md} {d : Nat} {f f' : Expr md}
    (hf : Red env d f f') : ∀ args : List (Expr md), Red env d (f.mkAppN args) (f'.mkAppN args)
  | [] => hf
  | _ :: rest => red_mkAppN_fn (.appFn hf) rest

private theorem fvarBoundDeep_le_of_wscopedB {md : Mode} (e : Expr md) :
    ∀ {d : Nat}, e.wscopedB d = true → fvarBoundDeep e ≤ d := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; exact Nat.zero_le _
  | fvar i _ ihty =>
    intro d h
    simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have hty := ihty h.2
    simp only [fvarBoundDeep]; omega
  | app _ _ ihf iha =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ihe => intro d h; exact ihe (by simpa [Expr.wscopedB] using h)

private theorem fvarBoundDeep_natLitToConstructor {md : Mode} :
    ∀ n : Nat, fvarBoundDeep (natLitToConstructor (md := md) n) = 0
  | 0 => rfl
  | _ + 1 => rfl

private theorem fvarBoundDeep_strLitToConstructor {md : Mode} (s : String) :
    fvarBoundDeep (strLitToConstructor (md := md) s) = 0 := by
  have hfold : ∀ cs : List Char,
      fvarBoundDeep (cs.foldr (fun c e =>
        .app (.app (.app (.const listConsName [.zero]) (.const charName []))
          (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e)
        (.app (.const listNilName [.zero]) (.const charName []) : Expr md)) = 0 := by
    intro cs; induction cs with
    | nil => rfl
    | cons _ rest ih => simp only [List.foldr_cons, fvarBoundDeep, ih]; rfl
  unfold strLitToConstructor
  simp only [fvarBoundDeep, hfold]; rfl

private theorem fvarBoundDeep_natAddLit_le {md : Mode} {b : Expr md} {d : Nat}
    (hb : fvarBoundDeep b ≤ d) (k : Nat) : fvarBoundDeep (natAddLit b k) ≤ d := by
  unfold natAddLit
  split
  · exact hb
  · simp only [fvarBoundDeep]; omega

private theorem fvarBoundDeep_natOpResult {md : Mode} {c : Key md} {a b : Nat} {r : Expr md}
    (h : natOpResult c a b = some r) : fvarBoundDeep r = 0 := by
  unfold natOpResult at h
  by_cases h1 : c = natPredName
  · rw [ite_eq_left h1] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h1] at h
  by_cases h2 : c = natAddName
  · rw [ite_eq_left h2] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h2] at h
  by_cases h3 : c = natSubName
  · rw [ite_eq_left h3] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h3] at h
  by_cases h4 : c = natMulName
  · rw [ite_eq_left h4] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h4] at h
  by_cases h5 : c = natPowName
  · rw [ite_eq_left h5] at h; split at h; · exact nomatch h
    obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h5] at h
  by_cases h6 : c = natDivName
  · rw [ite_eq_left h6] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h6] at h
  by_cases h7 : c = natModName
  · rw [ite_eq_left h7] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h7] at h
  by_cases h8 : c = natGcdName
  · rw [ite_eq_left h8] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h8] at h
  by_cases h9 : c = natLandName
  · rw [ite_eq_left h9] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h9] at h
  by_cases h10 : c = natLorName
  · rw [ite_eq_left h10] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h10] at h
  by_cases h11 : c = natXorName
  · rw [ite_eq_left h11] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h11] at h
  by_cases h12 : c = natShiftLeftName
  · rw [ite_eq_left h12] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h12] at h
  by_cases h13 : c = natShiftRightName
  · rw [ite_eq_left h13] at h; obtain rfl := Option.some.inj h; rfl
  rw [ite_eq_right h13] at h
  by_cases h14 : c = natBeqName
  · rw [ite_eq_left h14] at h; obtain rfl := Option.some.inj h; split <;> rfl
  rw [ite_eq_right h14] at h
  by_cases h15 : c = natBleName
  · rw [ite_eq_left h15] at h; obtain rfl := Option.some.inj h; split <;> rfl
  rw [ite_eq_right h15] at h; exact nomatch h

private theorem wscopedB_mkAppN {md : Mode} (d : Nat) :
    ∀ (args : List (Expr md)) (f : Expr md),
      f.wscopedB d = true → (∀ a ∈ args, a.wscopedB d = true) →
      (f.mkAppN args).wscopedB d = true
  | [], _, hf, _ => hf
  | a :: rest, f, hf, hargs =>
    wscopedB_mkAppN d rest (.app f a)
      (by simp only [Expr.wscopedB, hf, hargs a (List.mem_cons_self ..), Bool.and_self])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem mem_fvarLeaves_mkAppN {md : Mode} :
    ∀ (args : List (Expr md)) (f : Expr md) (l : Nat × Expr md),
      l ∈ (f.mkAppN args).fvarLeaves →
      l ∈ f.fvarLeaves ∨ ∃ a ∈ args, l ∈ a.fvarLeaves
  | [], _, _, hl => Or.inl hl
  | a :: rest, f, l, hl => by
    rcases mem_fvarLeaves_mkAppN rest (.app f a) l hl with hfa | ⟨x, hx, hlx⟩
    · simp only [Expr.fvarLeaves, List.mem_append] at hfa
      rcases hfa with hf | ha
      · exact Or.inl hf
      · exact Or.inr ⟨a, List.mem_cons_self .., ha⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hlx⟩

private theorem fvarLeaves_all_contains_of_sub {md : Mode} {ls1 ls2 : List (Nat × Expr md)}
    (h : ∀ l ∈ ls1, l ∈ ls2) : ls1.all (fun l => ls2.contains l) = true := by
  rw [List.all_eq_true]
  intro l hl
  exact List.contains_iff_mem.mpr (h l hl)

private theorem hEtaFabArgsE_spec {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {T : Key md} {ust : List Level}
    {targs : List (HExpr md)} {b : HExpr md} {nF : Nat}
    (hT : (env.find? T).isSome = true)
    (htargsW : ∀ a ∈ targs, a.Wf) (hbW : b.Wf)
    (htargsC : ∀ a ∈ targs, a.toExpr.constsResolve env = true)
    (hbC : b.toExpr.constsResolve env = true)
    (hslots : (towerSlotsAll env T nF || recSlotsAll env T nF) = true) :
    let out := hEtaFabArgsE ctx T ust targs b nF
    (∀ a ∈ out, a.Wf ∧ a.toExpr.constsResolve env = true) ∧
    out.map HExpr.toExpr = etaFabArgsE env T ust (targs.map HExpr.toExpr) b.toExpr nF := by
  unfold hEtaFabArgsE etaFabArgsE
  obtain ⟨hpWC, hpE⟩ := hEtaProjs_spec hfa hT ust htargsW hbW htargsC hbC nF hslots
  refine ⟨fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with h1 | h2
    · exact ⟨htargsW a h1, htargsC a h1⟩
    · exact hpWC a h2
  · rw [List.map_append, hpE]

private theorem env_find?_name_eq {md : Mode} {env : Env md} {k : Key md} {ci : ConstantInfo md}
    (h : env.find? k = some ci) : ci.name = k := by
  unfold Env.find? at h
  have hbeq := List.find?_some h
  exact beq_iff_eq.mp hbeq

private theorem wscopedB_etaFabArgsE {md : Mode} {env : Env md} {d : Nat}
    {T : Key md} {ust : List Level} {targs : List (Expr md)} {major : Expr md} {nF : Nat}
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
        apply wscopedB_mkAppN d _ (.const (projFnName T i) ust) (by simp [Expr.wscopedB])
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact ht a ha1
        · simp only [List.mem_singleton] at ha2; subst ha2; exact hm'

private theorem fvarLeaves_etaFabArgsE {md : Mode} {env : Env md}
    {T : Key md} {ust : List Level} {targs : List (Expr md)} {major : Expr md} {nF : Nat}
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
      rcases mem_fvarLeaves_mkAppN _ (.const (projFnName T i) ust) l hl with hconst | ⟨a, ha, hla⟩
      · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
      · rcases List.mem_append.mp ha with ha1 | ha2
        · exact ht a ha1 l hla
        · simp only [List.mem_singleton] at ha2; subst ha2; exact hla

private theorem hExprAsForall?_eq_some {md : Mode} {e : HExpr md} {p : HBinderParts md}
    (h : hExprAsForall? e = some p) :
    e.toExpr = .forallE p.ty.toExpr p.body.toExpr p.bmeta ∧
    (e.Wf → p.ty.Wf ∧ p.body.Wf) ∧
    ∀ env, e.toExpr.constsResolve env = true →
      p.ty.toExpr.constsResolve env = true ∧ p.body.toExpr.constsResolve env = true := by
  cases e with
  | forallE _ _ ty b bm =>
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun hw => hw.inv_forallE, fun _ hc => by
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hc; exact hc⟩
  | _ => exact nomatch h

private theorem hExprAsLam?_eq_some {md : Mode} {e : HExpr md} {p : HBinderParts md}
    (h : hExprAsLam? e = some p) :
    e.toExpr = .lam p.ty.toExpr p.body.toExpr p.bmeta ∧
    (e.Wf → p.ty.Wf ∧ p.body.Wf) ∧
    ∀ env, e.toExpr.constsResolve env = true →
      p.ty.toExpr.constsResolve env = true ∧ p.body.toExpr.constsResolve env = true := by
  cases e with
  | lam _ _ ty b bm =>
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun hw => hw.inv_lam, fun _ hc => by
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hc; exact hc⟩
  | _ => exact nomatch h

private theorem hExprAsSort?_eq_some {md : Mode} {e : HExpr md} {u : Level}
    (h : hExprAsSort? e = some u) : e.toExpr = .sort u := by
  cases e with
  | sort _ _ u' => obtain rfl := Option.some.inj h; rfl
  | _ => exact nomatch h

private theorem hExprAsConst?_eq_some {md : Mode} {e : HExpr md} {hd : HConstHead md}
    (h : hExprAsConst? e = some hd) : e.toExpr = .const hd.name hd.levels := by
  cases e with
  | const _ _ n us => obtain rfl := Option.some.inj h; rfl
  | _ => exact nomatch h

private theorem hExprAsStrLit?_eq_some {md : Mode} {e : HExpr md} {s : String}
    (h : hExprAsStrLit? e = some s) : e.toExpr = .lit (.strVal s) := by
  cases e with
  | lit _ _ l =>
    cases l with
    | strVal s' => obtain rfl := Option.some.inj h; rfl
    | natVal _ => exact nomatch h
  | _ => exact nomatch h

private theorem instantiateList_of_bvarBound_zero {md : Mode} :
    ∀ (vs : List (Expr md)) {e : Expr md} (k : Nat),
      e.bvarBound = 0 → e.instantiateList vs k = e
  | [], _, _, _ => Expr.instantiateList_nil _ _
  | v :: rest, e, k, h0 => by
    rw [Expr.instantiateList_cons, instantiateList_of_bvarBound_zero rest (k + 1) h0]
    exact Expr.instantiate1_of_bvarBound_le e v k (by omega)

private theorem abstractRange_eq_self_of_fvarBoundDeep_le {md : Mode} {d k : Nat} :
    ∀ (e : Expr md) (c : Nat), fvarBoundDeep e ≤ d → e.abstractRange d k c = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar i ty, c, h => by
    simp only [fvarBoundDeep] at h
    unfold Expr.abstractRange
    have hlt : ¬ (d ≤ i ∧ i < d + k) := by omega
    rw [ite_eq_right hlt]
  | .app f a, c, h => by
    simp only [fvarBoundDeep, Nat.max_le] at h
    simp only [Expr.abstractRange,
      abstractRange_eq_self_of_fvarBoundDeep_le f c h.1,
      abstractRange_eq_self_of_fvarBoundDeep_le a c h.2]
  | .lam t b _, c, h => by
    simp only [fvarBoundDeep, Nat.max_le] at h
    simp only [Expr.abstractRange,
      abstractRange_eq_self_of_fvarBoundDeep_le t c h.1,
      abstractRange_eq_self_of_fvarBoundDeep_le b (c + 1) h.2]
  | .forallE t b _, c, h => by
    simp only [fvarBoundDeep, Nat.max_le] at h
    simp only [Expr.abstractRange,
      abstractRange_eq_self_of_fvarBoundDeep_le t c h.1,
      abstractRange_eq_self_of_fvarBoundDeep_le b (c + 1) h.2]
  | .letE t v b _, c, h => by
    simp only [fvarBoundDeep, Nat.max_le] at h
    simp only [Expr.abstractRange,
      abstractRange_eq_self_of_fvarBoundDeep_le t c h.1.1,
      abstractRange_eq_self_of_fvarBoundDeep_le v c h.1.2,
      abstractRange_eq_self_of_fvarBoundDeep_le b (c + 1) h.2]
  | .proj _ _ e, c, h => by
    simp only [fvarBoundDeep] at h
    simp only [Expr.abstractRange, abstractRange_eq_self_of_fvarBoundDeep_le e c h]

private theorem hExtractBinderPair_spec {md : Mode} {env : Env md} {isForall : Bool}
    {a b : HExpr md} {bp : HBinderPair md}
    (haW : a.Wf) (hbW : b.Wf)
    (haC : a.toExpr.constsResolve env = true) (hbC : b.toExpr.constsResolve env = true)
    (h : hExtractBinderPair isForall a b = some bp) :
    bp.ty₁.Wf ∧ bp.body₁.Wf ∧ bp.ty₂.Wf ∧ bp.body₂.Wf ∧
    bp.ty₁.toExpr.constsResolve env = true ∧ bp.body₁.toExpr.constsResolve env = true ∧
    bp.ty₂.toExpr.constsResolve env = true ∧ bp.body₂.toExpr.constsResolve env = true ∧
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
        obtain ⟨ht1, hb1⟩ := haW.inv_forallE; obtain ⟨ht2, hb2⟩ := hbW.inv_forallE
        simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at haC hbC
        exact ⟨ht1, hb1, ht2, hb2, haC.1, haC.2, hbC.1, hbC.2, rfl, rfl⟩
      | _ => exact nomatch h
    | _ => exact nomatch h
  | false =>
    cases a with
    | lam _ _ ty₁ body₁ m₁ =>
      cases b with
      | lam _ _ ty₂ body₂ m₂ =>
        obtain rfl := Option.some.inj h
        obtain ⟨ht1, hb1⟩ := haW.inv_lam; obtain ⟨ht2, hb2⟩ := hbW.inv_lam
        simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at haC hbC
        exact ⟨ht1, hb1, ht2, hb2, haC.1, haC.2, hbC.1, hbC.2, rfl, rfl⟩
      | _ => exact nomatch h
    | _ => exact nomatch h

private theorem array_getD_range_eq_core {md : Mode} (argsRev : Array (HExpr md))
    {base count rel : Nat} (hbound : base + count ≤ argsRev.size) (hlt : rel < count) :
    argsRev.getD (base + rel) HExpr.dummy =
      ((argsRev.toList.drop base).take count)[rel]'(by
        rw [List.length_take, List.length_drop, Array.length_toList]; omega) := by
  have hlt' : base + rel < argsRev.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some,
    List.getElem_take, List.getElem_drop]
  rfl

private theorem instantiateList_bvar_arr_range_closed_core {md : Mode} {argsRev : Array (HExpr md)}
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
    rw [ite_eq_left hblt, array_getD_range_eq_core argsRev hbound hrel, List.getElem_map]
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

private theorem hEqInstArrRevRangeGo_sound {md : Mode} {argsRev : Array (HExpr md)}
    {base count : Nat} (hbound : base + count ≤ argsRev.size)
    (hcl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {ta e : HExpr md}, e.Wf →
      hEqInstArrRevRangeGo argsRev base count d ta e = true →
      ta.toExpr = e.toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d
  | d, ta, e, he, h => by
    unfold hEqInstArrRevRangeGo at h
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
        rw [instantiateList_bvar_arr_range_closed_core hbound hcl (by omega)]
        dsimp only at h ⊢
        by_cases hrel : Nat.blt (i - d) count = true
        · rw [ite_eq_left hrel] at h ⊢
          exact hexprEqFO_toExpr h
        · rw [ite_eq_right hrel] at h ⊢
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
          obtain ⟨haEq, hfEq⟩ := (Bool.and_eq_true _ _).mp h
          simp only [HExpr.toExpr, Expr.instantiateList,
            hEqInstArrRevRangeGo_sound hbound hcl d hf hfEq,
            hEqInstArrRevRangeGo_sound hbound hcl d ha haEq]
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
            hEqInstArrRevRangeGo_sound hbound hcl d ht h2.2,
            hEqInstArrRevRangeGo_sound hbound hcl (d + 1) hb h1.2]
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
            hEqInstArrRevRangeGo_sound hbound hcl d ht h2.2,
            hEqInstArrRevRangeGo_sound hbound hcl (d + 1) hb h1.2]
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
          have hlm := h3.1
          rw [letMetaEqFO_eq, beq_iff_eq] at hlm
          simp only [HExpr.toExpr, Expr.instantiateList, hlm,
            hEqInstArrRevRangeGo_sound hbound hcl d ht h3.2,
            hEqInstArrRevRangeGo_sound hbound hcl d hv h2.2,
            hEqInstArrRevRangeGo_sound hbound hcl (d + 1) hb h1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          exact nomatch h
      | proj _ _ es ei esub =>
        cases ta with
        | proj _ _ ts ti tsub =>
          dsimp only at h
          have h1 := (Bool.and_eq_true _ _).mp h
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          simp only [HExpr.toExpr, Expr.instantiateList,
            Nat.eq_of_beq_eq_true h2.1, keyEqArr_sound h2.2,
            hEqInstArrRevRangeGo_sound hbound hcl d he.inv_proj h1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
          exact nomatch h

private theorem hEqInstArrRevRange_sound {md : Mode} {argsRev : Array (HExpr md)}
    {base count d : Nat} {ta e : HExpr md}
    (hbound : base + count ≤ argsRev.size)
    (hcl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) (he : e.Wf)
    (h : hEqInstArrRevRange ta e argsRev base count d = true) :
    ta.toExpr = e.toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d := by
  unfold hEqInstArrRevRange at h
  by_cases hskip : (Nat.beq count 0 || Nat.ble e.bvarBound d) = true
  · rw [ite_eq_left hskip] at h
    simp only [Bool.or_eq_true] at hskip
    rcases hskip with hc0 | hle
    · rw [Nat.eq_of_beq_eq_true hc0, List.take_zero, List.map_nil, Expr.instantiateList_nil]
      exact hexprEqFO_toExpr h
    · have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      rw [hexprEqFO_toExpr h, Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb]
  · rw [ite_eq_right hskip] at h
    by_cases hsm : (!hIsSmallMeta e.metaW) = true
    · rw [ite_eq_left hsm] at h; exact nomatch h
    · rw [ite_eq_right hsm] at h
      exact hEqInstArrRevRangeGo_sound hbound hcl d he h

private theorem list_drop_take_cons {md : Mode} (argsRev : Array (HExpr md))
    {r count : Nat} (hr : r < argsRev.size) :
    (argsRev.toList.drop r).take (count + 1) =
      argsRev.getD r HExpr.dummy :: (argsRev.toList.drop (r + 1)).take count := by
  have hdrop : argsRev.toList.drop r =
      argsRev.toList[r]'(by rw [Array.length_toList]; exact hr) :: argsRev.toList.drop (r + 1) :=
    List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hr)
  have hgetD : argsRev.getD r HExpr.dummy = argsRev.toList[r]'(by rw [Array.length_toList]; exact hr) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]; rfl
  rw [hdrop, List.take_succ_cons, hgetD]

private theorem list_drop_take_one {md : Mode} (argsRev : Array (HExpr md))
    {r : Nat} (hr : r < argsRev.size) :
    (argsRev.toList.drop r).take 1 = [argsRev.getD r HExpr.dummy] := by
  rw [list_drop_take_cons argsRev hr, List.take_zero]

private theorem list_take_succ_reverse {md : Mode} (argsRev : Array (HExpr md))
    {r : Nat} (hr : r < argsRev.size) :
    (argsRev.toList.take (r + 1)).reverse =
      argsRev.getD r HExpr.dummy :: (argsRev.toList.take r).reverse := by
  have hgetD : argsRev.getD r HExpr.dummy = argsRev.toList[r]'(by rw [Array.length_toList]; exact hr) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]; rfl
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hr),
    Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append, hgetD]

private theorem mem_argsRev_getD {md : Mode} (argsRev : Array (HExpr md))
    {r : Nat} (hr : r < argsRev.size) :
    argsRev.getD r HExpr.dummy ∈ argsRev.toList := by
  have hgetD : argsRev.getD r HExpr.dummy = argsRev.toList[r]'(by rw [Array.length_toList]; exact hr) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]; rfl
  rw [hgetD]; exact List.getElem_mem ..

private theorem bvarBound_getAppArgs {md : Mode} :
    ∀ {e : Expr md}, e.bvarBound = 0 → ∀ a ∈ e.getAppArgs, a.bvarBound = 0
  | .app f a, h, x, hx => by
    simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hf | rfl
    · exact bvarBound_getAppArgs h.1 x hf
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by
    simp [Expr.getAppArgs] at hx

/-! ### Section 2.1: Bundled Mutual Soundness Invariant `CoreCachedSound` -/

private structure CoreCachedSound {md : Mode} (env : Env md) (ctx : FinalHEnv md)
    (fuel : Nat) : Prop where
  reduceNat : ∀ d e c opt c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    reduceNatCached fuel ctx d e c = .ok opt c' →
    c'.Ok env ∧ ∀ out, opt = some out →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d e.toExpr out.toExpr
  iotaRec : ∀ d (h : HIotaRecHead md) c opt c',
    HIotaRecHeadOk env h → c.Ok env →
    iotaRecCached fuel ctx d h c = .ok opt c' →
    c'.Ok env ∧ ∀ out, opt = some out →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      ((∀ a ∈ h.args, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d (Expr.mkAppN (.const h.recName h.us) (h.args.map HExpr.toExpr)) out.toExpr
  majorToCtor : ∀ d recName cv mI rP rules major c out c',
    env.find? recName = some (.recInfo cv mI rP (rules.map HRecRule.toRecRule)) →
    major.Wf → major.toExpr.constsResolve env = true → c.Ok env →
    majorToCtorCached fuel ctx d rules major c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep major.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d major.toExpr out.toExpr ∧ c'.Ok env
  structEtaCertWith : ∀ d a b tb wtb c res c',
    a.Wf → b.Wf → wtb.Wf →
    a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    wtb.toExpr.constsResolve env = true →
    Infer env .io d b.toExpr tb → Red env d tb wtb.toExpr → c.Ok env →
    structEtaCertWithCached fuel ctx d a b wtb c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  structEtaCertWith_proj : ∀ d a b wtb T us' cvT caps c c',
    a.Wf → b.Wf → wtb.Wf →
    a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    wtb.toExpr.constsResolve env = true →
    wtb.toExpr.getAppFn = .const T us' →
    env.find? T = some (.indInfo cvT caps) →
    towerSlotsAll env T caps.etaFields = false → c.Ok env →
    structEtaCertWithCached fuel ctx d a b wtb c = .ok true c' →
    EtaProjCerts env d T us' wtb.toExpr.getAppArgs b.toExpr cvT.levelParams (List.range caps.etaFields)
  defeqCore : ∀ d pi a b c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    c.Ok env → defeqCoreCached fuel ctx d pi a b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  whnfCoreStep : ∀ cheap d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    whnfCoreStepCached fuel ctx cheap d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d e.toExpr out.toExpr ∧ c'.Ok env
  whnfCore : ∀ cheap d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    whnfCoreCached fuel ctx cheap d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d e.toExpr out.toExpr ∧ c'.Ok env
  inferIO : ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    inferIOCached fuel ctx d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .io d e.toExpr out.toExpr ∧ c'.Ok env
  inferIOStep : ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    inferIOStepCached fuel ctx d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .io d e.toExpr out.toExpr ∧ c'.Ok env
  structUnitCert : ∀ d a b c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    c.Ok env → structUnitCertCached fuel ctx d a b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  proofIrrel : ∀ d a b c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    c.Ok env → proofIrrelCached fuel ctx d a b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  propIrrel : ∀ d a b c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    c.Ok env → propIrrelCached fuel ctx d a b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  stuckIrrel : ∀ d a b c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    c.Ok env → stuckIrrelCached fuel ctx d a b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  defeqStuck : ∀ d a' b' c res c',
    a'.Wf → b'.Wf → a'.toExpr.constsResolve env = true → b'.toExpr.constsResolve env = true →
    c.Ok env → defeqStuckCached fuel ctx d a' b' c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a'.toExpr b'.toExpr)
  whnfLoop : ∀ d pend e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    (∀ p ∈ pend, p.Wf ∧ d ≤ fvarBoundDeep p.toExpr ∧
      fvarBoundDeep e.toExpr ≤ d ∧
      Red env (fvarBoundDeep p.toExpr) p.toExpr e.toExpr) →
    whnfLoopCached fuel ctx d pend e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d e.toExpr out.toExpr ∧ c'.Ok env
  whnf : ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    whnfCached fuel ctx d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d e.toExpr out.toExpr ∧ c'.Ok env
  iotaCertsSpine : ∀ d lic tySpine subsRev args c res c',
    tySpine.Wf → tySpine.toExpr.constsResolve env = true →
    (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
    hAllBVarClosed subsRev = true → c.Ok env →
    iotaCertsSpineCached fuel ctx d lic tySpine subsRev args c = .ok res c' →
    c'.Ok env ∧ (res = true →
      Certs env d lic (tySpine.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0)
        (args.map HExpr.toExpr))
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs c res c',
    (env.find? T).isSome = true →
    (∀ a ∈ targs, a.Wf ∧ a.toExpr.constsResolve env = true) →
    b.Wf → b.toExpr.constsResolve env = true → c.Ok env →
    structEtaProjCertsCached fuel ctx d T us' targs b lpsT idxs c = .ok res c' →
    c'.Ok env ∧ (res = true →
      EtaProjCerts env d T us' (targs.map HExpr.toExpr) b.toExpr lpsT idxs)
  etaCert : ∀ d ty₁ body₁ m₁ b c res c',
    ty₁.Wf → body₁.Wf → b.Wf →
    ty₁.toExpr.constsResolve env = true → body₁.toExpr.constsResolve env = true →
    b.toExpr.constsResolve env = true → c.Ok env →
    etaCertCached fuel ctx d ty₁ body₁ m₁ b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d (.lam ty₁.toExpr body₁.toExpr m₁) b.toExpr)
  defEqList : ∀ d as bs c res c',
    (∀ a ∈ as, a.Wf ∧ a.toExpr.constsResolve env = true) →
    (∀ b ∈ bs, b.Wf ∧ b.toExpr.constsResolve env = true) →
    c.Ok env → defEqListCached fuel ctx d as bs c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEqList env d (as.map HExpr.toExpr) (bs.map HExpr.toExpr))
  defeq : ∀ d pi a b c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    c.Ok env → defeqCached fuel ctx d pi a b c = .ok res c' →
    c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)
  whnfBetaSpine : ∀ cheap d e subsRev args c out c',
    e.Wf → e.toExpr.constsResolve env = true →
    (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
    hAllBVarClosed subsRev = true → c.Ok env →
    whnfBetaSpineCached fuel ctx cheap d e subsRev args c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    ((fvarBoundDeep e.toExpr ≤ d ∧ (∀ s ∈ subsRev, fvarBoundDeep s.toExpr ≤ d) ∧
      (∀ a ∈ args, fvarBoundDeep a.toExpr ≤ d)) → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d (Expr.mkAppN (e.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0)
      (args.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env
  inferIOAppSpine : ∀ d f tySpine subsRev args c out c',
    tySpine.Wf → tySpine.toExpr.constsResolve env = true →
    (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
    hAllBVarClosed subsRev = true →
    Infer env .io d f (tySpine.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) →
    c.Ok env → inferIOAppSpineCached fuel ctx d tySpine subsRev args c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Infer env .io d (Expr.mkAppN f (args.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env
  inferIOAppSpineArr : ∀ d f tySpine (argsRev : Array (HExpr md)) rem count c out c',
    tySpine.Wf → tySpine.toExpr.constsResolve env = true →
    rem + count ≤ argsRev.size →
    (∀ a ∈ argsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true ∧ a.toExpr.bvarBound = 0) →
    Infer env .io d f
      (tySpine.toExpr.instantiateList (((argsRev.toList.drop rem).take count).map HExpr.toExpr) 0) →
    c.Ok env → inferIOAppSpineArrCached fuel ctx d tySpine argsRev rem count c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Infer env .io d (Expr.mkAppN f ((argsRev.toList.take rem).reverse.map HExpr.toExpr)) out.toExpr ∧
    c'.Ok env
  inferIOForallTele : ∀ d e fvsRev c u pw c',
    e.Wf → e.toExpr.constsResolve env = true →
    (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    hAllBVarClosed fvsRev = true → c.Ok env →
    inferIOForallTeleCached fuel ctx d e fvsRev c = .ok u pw c' →
    c'.Ok env ∧ pw = Level.zeronessOf u ∧
    ∃ sb, Infer env .io d (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) sb ∧
      Red env d sb (.sort u)
  inferIOLamTele : ∀ baseDepth k e fvsRev c res c',
    e.Wf → e.toExpr.constsResolve env = true →
    (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    fvsRev.length = k →
    IsFvarChain baseDepth (fvsRev.map HExpr.toExpr) →
    e.toExpr.fvarRange ≤ baseDepth → e.toExpr.bvarBound ≤ k →
    c.Ok env → inferIOLamTeleCached fuel ctx baseDepth k e fvsRev c = .ok res c' →
    res.Wf ∧ res.toExpr.constsResolve env = true ∧ c'.Ok env ∧
    ∃ rawTy, Infer env .io (baseDepth + k)
      (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) rawTy ∧
      res.toExpr = rawTy.abstractRange baseDepth k 0
  defeqTele : ∀ d isForall a b fvsRev c res c',
    a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
    (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    hAllBVarClosed fvsRev = true → c.Ok env →
    defeqTeleCached fuel ctx d isForall a b fvsRev c = .ok res c' →
    c'.Ok env ∧ (res = true →
      DefEq env d (a.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
        (b.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0))

private theorem coreCached_zero {md : Mode} (env : Env md) (ctx : FinalHEnv md) :
    CoreCachedSound env ctx 0 where
  reduceNat _ _ _ _ _ _ _ _ h := nomatch h
  iotaRec _ _ _ _ _ _ _ h := nomatch h
  majorToCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  structEtaCertWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  structEtaCertWith_proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  defeqCore _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  whnfCoreStep _ _ _ _ _ _ _ _ _ h := nomatch h
  whnfCore _ _ _ _ _ _ _ _ _ h := nomatch h
  inferIO _ _ _ _ _ _ _ _ h := nomatch h
  inferIOStep _ _ _ _ _ _ _ _ h := nomatch h
  structUnitCert _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  proofIrrel _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  propIrrel _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  stuckIrrel _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  defeqStuck _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  whnfLoop _ _ _ _ _ _ _ _ _ _ h := nomatch h
  whnf _ _ _ _ _ _ _ _ h := nomatch h
  iotaCertsSpine _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  structEtaProjCerts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  etaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  defEqList _ _ _ _ _ _ _ _ _ h := nomatch h
  defeq _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  whnfBetaSpine _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  inferIOAppSpine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  inferIOAppSpineArr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  inferIOForallTele _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  inferIOLamTele _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  defeqTele _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h

/-! ### Section 2.2: Step Lemmas (Batch 2A: First 10 Mutual Functions) -/

section CoreSteps

variable {md : Mode} {env : Env md} {ctx : FinalHEnv md} {fuel : Nat}

private theorem step_reduceNatCached (hfa : FinalHEnvAgree env ctx)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d e c opt c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      reduceNatCached (fuel + 1) ctx d e c = .ok opt c' →
      c'.Ok env ∧ ∀ out, opt = some out →
        out.Wf ∧ out.toExpr.constsResolve env = true ∧
        (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
        Red env d e.toExpr out.toExpr := by
  intro d e c opt c' heW heC hc h
  unfold reduceNatCached at h
  have hcl := hClassifyNatRed_spec heW
  cases hcn : hClassifyNatRed e with
  | none =>
    simp only [hcn] at h
    cases h; exact ⟨hc, fun _ ho => nomatch ho⟩
  | succ b =>
    simp only [hcn] at h hcl
    obtain ⟨hbW, heEq⟩ := hcl
    have hbC : b.toExpr.constsResolve env = true := by
      rw [heEq] at heC; exact (Bool.and_eq_true .. |>.mp heC).2
    by_cases hnat : ctx.hasNat = true
    · simp only [hnat, ↓reduceIte] at h
      have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
      cases hw : whnfCached fuel ctx d b c with
      | err => simp only [hw] at h; exact nomatch h
      | ok wa c1 =>
        simp only [hw] at h
        obtain ⟨_, _, _, hredB, hc1⟩ := ih.whnf d b c wa c1 hbW hbC hc hw
        cases hr : hRawNatLit? wa with
        | none => simp only [hr] at h; cases h; exact ⟨hc1, fun _ ho => nomatch ho⟩
        | some n =>
          simp only [hr] at h
          rw [hRawNatLit?_eq] at hr
          by_cases hfit : hNatFitsHalfMax n = true
          · simp only [hfit, ↓reduceIte] at h
            cases h
            refine ⟨hc1, fun out ho => ?_⟩
            obtain rfl := Option.some.inj ho
            refine ⟨.lit _, ?_, ?_, ?_⟩
            · rw [HExpr.toExpr_mkLit]; exact constsResolve_natLit_expr hns _
            · intro _; rw [HExpr.toExpr_mkLit]; exact Nat.zero_le _
            · rw [heEq, HExpr.toExpr_mkLit]; exact .natSucc hns hredB hr
          · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact ⟨hc1, fun _ ho => nomatch ho⟩
    · simp only [hnat, ↓reduceIte] at h; cases h; exact ⟨hc, fun _ ho => nomatch ho⟩
  | pred b =>
    simp only [hcn] at h hcl
    obtain ⟨hbW, heEq⟩ := hcl
    have hcrParts : (env.find? natPredName).isSome = true ∧ b.toExpr.constsResolve env = true := by
      rw [heEq] at heC; simpa [Expr.constsResolve, Bool.and_eq_true] using heC
    by_cases hst : hNatOpStored ctx natPredName = true
    · simp only [hst, ↓reduceIte] at h
      have hnatOps : ctx.natOps = true := by
        unfold hNatOpStored at hst; cases hn : ctx.natOps <;> simp [hn] at hst; rfl
      have hstE := hNatOpStored_sound hfa hcrParts.1 hst
      have hguard := hnop hnatOps natPredName (Or.inl (by simp [natOpNames])) hstE
      have hns : natLitSupported env = true := by
        unfold natOpGuard at hguard
        simp only [Bool.and_eq_true] at hguard; exact hguard.1.1
      cases hw : whnfCached fuel ctx d b c with
      | err => simp only [hw] at h; exact nomatch h
      | ok wa c1 =>
        simp only [hw] at h
        obtain ⟨_, _, _, hredB, hc1⟩ := ih.whnf d b c wa c1 hbW hcrParts.2 hc hw
        cases hr : hRawNatLit? wa with
        | none => simp only [hr] at h; cases h; exact ⟨hc1, fun _ ho => nomatch ho⟩
        | some n =>
          simp only [hr] at h; rw [hRawNatLit?_eq] at hr; cases h
          refine ⟨hc1, fun out ho => ?_⟩
          obtain rfl := Option.some.inj ho
          refine ⟨.lit _, ?_, ?_, ?_⟩
          · rw [HExpr.toExpr_mkLit]; exact constsResolve_natLit_expr hns _
          · intro _; rw [HExpr.toExpr_mkLit]; exact Nat.zero_le _
          · rw [heEq, HExpr.toExpr_mkLit]; exact .natPred hstE hredB hr
    · simp only [hst, ↓reduceIte] at h; cases h; exact ⟨hc, fun _ ho => nomatch ho⟩
  | bin op a b =>
    simp only [hcn] at h hcl
    obtain ⟨haW, hbW, hmem, heEq⟩ := hcl
    have hcrParts : ((env.find? op).isSome = true ∧ a.toExpr.constsResolve env = true) ∧
        b.toExpr.constsResolve env = true := by
      rw [heEq] at heC; simpa [Expr.constsResolve, Bool.and_eq_true] using heC
    by_cases hbin : (isNatBinOp op && hNatOpStored ctx op) = true
    · simp only [hbin, ↓reduceIte] at h
      obtain ⟨_, hst⟩ := (Bool.and_eq_true ..).mp hbin
      have hnatOps : ctx.natOps = true := by
        unfold hNatOpStored at hst; cases hn : ctx.natOps <;> simp [hn] at hst; rfl
      have hstE := hNatOpStored_sound hfa hcrParts.1.1 hst
      cases hwa : whnfCached fuel ctx d a c with
      | err => simp only [hwa] at h; exact nomatch h
      | ok wa c1 =>
        simp only [hwa] at h
        obtain ⟨_, _, _, hredA, hc1⟩ := ih.whnf d a c wa c1 haW hcrParts.1.2 hc hwa
        cases hra : hRawNatLit? wa with
        | some n₁ =>
          simp only [hra] at h; rw [hRawNatLit?_eq] at hra
          cases hwb : whnfCached fuel ctx d b c1 with
          | err => simp only [hwb] at h; exact nomatch h
          | ok wb c2 =>
            simp only [hwb] at h
            obtain ⟨_, _, _, hredB, hc2⟩ := ih.whnf d b c1 wb c2 hbW hcrParts.2 hc1 hwb
            cases hrb : hRawNatLit? wb with
            | none => simp only [hrb] at h; cases h; exact ⟨hc2, fun _ ho => nomatch ho⟩
            | some n₂ =>
              simp only [hrb] at h; rw [hRawNatLit?_eq] at hrb; cases h
              refine ⟨hc2, fun out ho => ?_⟩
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
              have hguard := hnop hnatOps op hmemOp hstE
              refine ⟨hoW, constsResolve_natOpResult hguard hoRes, ?_, ?_⟩
              · intro _; rw [fvarBoundDeep_natOpResult hoRes]; exact Nat.zero_le _
              · rw [heEq]; exact .natOp hmem hstE hredA hra hredB hrb hoRes
        | none =>
          simp only [hra] at h
          by_cases hadd : (keyEqArr op natAddName && ctx.hasNat && hNatAddTyOk ctx) = true
          · simp only [hadd, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at hadd
            obtain ⟨⟨hop, hnat⟩, hty⟩ := hadd
            have hopEq : op = natAddName := keyEqArr_sound hop
            subst hopEq
            have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
            have haddOk := hNatAddTyOk_sound hfa hcrParts.1.1 hty
            cases hrb : hRawNatLit? b with
            | none => simp only [hrb] at h; cases h; exact ⟨hc1, fun _ ho => nomatch ho⟩
            | some n₂ =>
              simp only [hrb] at h; rw [hRawNatLit?_eq] at hrb
              by_cases hz : Nat.beq n₂ 0 = true
              · simp only [hz, ↓reduceIte] at h; cases h
                have hn0 : n₂ = 0 := Nat.eq_of_beq_eq_true hz; subst hn0
                refine ⟨hc1, fun out ho => ?_⟩
                obtain rfl := Option.some.inj ho
                refine ⟨haW, hcrParts.1.2, ?_, ?_⟩
                · intro hfv; rw [heEq] at hfv
                  exact (Nat.max_le.mp (Nat.max_le.mp hfv).1).2
                · rw [heEq]; exact .natAddZero hns haddOk .refl hrb
              · simp only [hz, ↓reduceIte] at h; cases h; exact ⟨hc1, fun _ ho => nomatch ho⟩
          · simp only [hadd, ↓reduceIte] at h; cases h; exact ⟨hc1, fun _ ho => nomatch ho⟩
    · simp only [hbin, ↓reduceIte] at h; cases h; exact ⟨hc, fun _ ho => nomatch ho⟩

private theorem step_defEqListCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d as bs c res c',
      (∀ a ∈ as, a.Wf ∧ a.toExpr.constsResolve env = true) →
      (∀ b ∈ bs, b.Wf ∧ b.toExpr.constsResolve env = true) →
      c.Ok env → defEqListCached (fuel + 1) ctx d as bs c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEqList env d (as.map HExpr.toExpr) (bs.map HExpr.toExpr)) := by
  intro d as bs c res c' has hbs hc h
  unfold defEqListCached at h
  cases as with
  | nil =>
    cases bs with
    | nil => cases h; exact ⟨hc, fun _ => .nil⟩
    | cons _ _ => cases h; exact ⟨hc, fun hr => nomatch hr⟩
  | cons a as' =>
    cases bs with
    | nil => cases h; exact ⟨hc, fun hr => nomatch hr⟩
    | cons b bs' =>
      have ha := has a (List.mem_cons_self ..)
      have hb := hbs b (List.mem_cons_self ..)
      cases h1 : defeqCached fuel ctx d true a b c with
      | err => simp only [h1] at h; exact nomatch h
      | ok b1 c1 =>
        simp only [h1] at h
        obtain ⟨hc1, hde1⟩ := ih.defeq d true a b c b1 c1 ha.1 hb.1 ha.2 hb.2 hc h1
        cases b1 with
        | false => cases h; exact ⟨hc1, fun hr => nomatch hr⟩
        | true =>
          obtain ⟨hc', hde2⟩ := ih.defEqList d as' bs' c1 res c'
            (fun x hx => has x (List.mem_cons_of_mem _ hx))
            (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hc1 h
          exact ⟨hc', fun hr => .cons (hde1 rfl) (hde2 hr)⟩

private theorem step_iotaCertsSpineCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d lic tySpine subsRev args c res c',
      tySpine.Wf → tySpine.toExpr.constsResolve env = true →
      (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
      hAllBVarClosed subsRev = true → c.Ok env →
      iotaCertsSpineCached (fuel + 1) ctx d lic tySpine subsRev args c = .ok res c' →
      c'.Ok env ∧ (res = true →
        Certs env d lic (tySpine.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0)
          (args.map HExpr.toExpr)) := by
  intro d lic tySpine subsRev args c res c' htyW htyC hsubs hargs hcl hc h
  unfold iotaCertsSpineCached at h
  cases args with
  | nil => cases h; exact ⟨hc, fun _ => .nil⟩
  | cons arg rest =>
    cases hp : hExprAsForall? tySpine with
    | none => simp only [hp] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩
    | some p =>
      simp only [hp] at h
      obtain ⟨htyEq, htySubW, htySubC⟩ := hExprAsForall?_eq_some hp
      obtain ⟨hpTyW, hpBodyW⟩ := htySubW htyW
      obtain ⟨hpTyC, hpBodyC⟩ := htySubC env htyC
      have ha := hargs arg (List.mem_cons_self ..)
      have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
      by_cases hbb : Nat.beq arg.bvarBound 0 = true
      · simp only [hbb, ↓reduceIte] at h
        have hcl' : hAllBVarClosed (arg :: subsRev) = true := by
          simp only [hAllBVarClosed, hbb, hcl, Bool.and_self]
        have hsubs' : ∀ s ∈ arg :: subsRev, s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hmem; exact ha; exact hsubs s hmem
        by_cases hskip : (lic && p.bmeta.pw.isNever) = true
        · simp only [hskip, ↓reduceIte] at h
          obtain ⟨hlic, hnev⟩ := (Bool.and_eq_true ..).mp hskip
          obtain ⟨hc', hcs⟩ := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest c res c'
            hpBodyW hpBodyC hsubs' hrest hcl' hc h
          refine ⟨hc', fun hr => ?_⟩
          have hcs' := hcs hr
          simp only [List.map_cons] at hcs' ⊢
          rw [Expr.instantiateList_cons] at hcs'
          rw [htyEq, Expr.instantiateList]
          exact .skip hlic hnev hcs'
        · simp only [hskip, ↓reduceIte] at h
          cases hta : inferIOCached fuel ctx d arg c with
          | err => simp only [hta] at h; exact nomatch h
          | ok ta c1 =>
            simp only [hta] at h
            obtain ⟨htaW, htaC, hinf, hc1⟩ := ih.inferIO d arg c ta c1 ha.1 ha.2 hc hta
            have hsubsW : ∀ s ∈ subsRev, s.Wf := fun s hs => (hsubs s hs).1
            have hcl'0 : ∀ s ∈ subsRev, s.toExpr.bvarBound = 0 :=
              (hAllBVarClosed_iff hsubsW).mp hcl
            by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
            · rw [ite_eq_left heqi] at h
              obtain ⟨hc', hcs⟩ := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest c1 res c'
                hpBodyW hpBodyC hsubs' hrest hcl' hc1 h
              refine ⟨hc', fun hr => ?_⟩
              have hcs' := hcs hr
              simp only [List.map_cons] at hcs' ⊢
              rw [Expr.instantiateList_cons] at hcs'
              have hdeT : DefEq env d ta.toExpr (p.ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) := by
                rw [hEqInstListClosed_sound hcl'0 hpTyW heqi]; exact .refl
              rw [htyEq, Expr.instantiateList]
              exact .cert hinf hdeT hcs'
            · rw [ite_eq_right heqi] at h
              obtain ⟨hptyW, hptyE, hc1a⟩ := CheckCache.instListClosedC_spec hc1 hpTyW hsubsW hcl'0 0
              have hptyC : (c1.instListClosedC p.ty subsRev 0).val.toExpr.constsResolve env = true := by
                rw [hptyE]
                exact constsResolve_instantiateList (subsRev.map HExpr.toExpr) p.ty.toExpr 0 hpTyC
                  (fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hsubs s hs).2)
              cases hde : defeqCached fuel ctx d true ta (c1.instListClosedC p.ty subsRev 0).val
                  (c1.instListClosedC p.ty subsRev 0).cache with
              | err => simp only [hde] at h; exact nomatch h
              | ok okd c2 =>
                simp only [hde] at h
                obtain ⟨hc2, hdeS⟩ := ih.defeq d true ta _ _ okd c2 htaW hptyW htaC hptyC hc1a hde
                cases okd with
                | false => cases h; exact ⟨hc2, fun hr => nomatch hr⟩
                | true =>
                  obtain ⟨hc', hcs⟩ := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest c2 res c'
                    hpBodyW hpBodyC hsubs' hrest hcl' hc2 h
                  refine ⟨hc', fun hr => ?_⟩
                  have hcs' := hcs hr
                  simp only [List.map_cons] at hcs' ⊢
                  rw [Expr.instantiateList_cons] at hcs'
                  have hdeT := hdeS rfl
                  rw [hptyE] at hdeT
                  rw [htyEq, Expr.instantiateList]
                  exact .cert hinf hdeT hcs'
      · simp only [hbb, ↓reduceIte] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩

private theorem step_structEtaProjCertsCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d T us' targs b lpsT idxs c res c',
      (env.find? T).isSome = true →
      (∀ a ∈ targs, a.Wf ∧ a.toExpr.constsResolve env = true) →
      b.Wf → b.toExpr.constsResolve env = true → c.Ok env →
      structEtaProjCertsCached (fuel + 1) ctx d T us' targs b lpsT idxs c = .ok res c' →
      c'.Ok env ∧ (res = true →
        EtaProjCerts env d T us' (targs.map HExpr.toExpr) b.toExpr lpsT idxs) := by
  intro d T us' targs b lpsT idxs c res c' hT htargs hbW hbC hc h
  unfold structEtaProjCertsCached at h
  cases idxs with
  | nil => cases h; exact ⟨hc, fun _ => .nil⟩
  | cons i rest =>
    cases hcf : ctx.find? (projFnName T i) with
    | none => simp only [hcf] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩
    | some hci =>
      simp only [hcf] at h
      have hfe := hfa.projFn_of_isSome i hT
      rw [hcf] at hfe
      have hwfci := hfa.find_wf (by rw [← hfe]; rfl) hcf
      cases hci with
      | recInfo cv mI rP rules _ =>
        dsimp only at h
        by_cases hcond : (natListEqFO cv.levelParams lpsT && hStripPis (targs.length + 1) cv.type) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hcond
          have hlps : cv.levelParams = lpsT := beq_iff_eq.mp (natListEqFO_eq cv.levelParams lpsT ▸ hcond.1)
          have hsp : (cv.type.toExpr.stripPis (targs.length + 1)).isSome = true := by
            rw [← hStripPis_eq]; exact hcond.2
          have hfe' : env.find? (projFnName T i) =
              some (.recInfo cv.toConstantVal mI rP (rules.map HRecRule.toRecRule)) := by
            rw [← hfe]; simp [HConstInfo.toConstInfo, HRecRule.toList_eq_map]
          have hcvName : cv.name = projFnName T i := env_find?_name_eq hfe'
          have hfeN : env.find? cv.name =
              some (.recInfo cv.toConstantVal mI rP (rules.map HRecRule.toRecRule)) := by
            rw [hcvName]; exact hfe'
          have hcvWf : cv.type.Wf := hwfci.1.1
          obtain ⟨hrtyW, hrtyE, hrtyC, hc0⟩ :=
            constTyAtH_spec hwf hc hfeN rfl rfl hcvWf (us := us')
          have hargs' : ∀ a ∈ targs ++ [b], a.Wf ∧ a.toExpr.constsResolve env = true := fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · exact htargs a h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hbW, hbC⟩
          cases hic : iotaCertsSpineCached fuel ctx d false (constTyAtH cv us' c).1 [] (targs ++ [b])
              (constTyAtH cv us' c).2 with
          | err => simp only [hic] at h; exact nomatch h
          | ok oki c1 =>
            simp only [hic] at h
            obtain ⟨hc1, hcs⟩ := ih.iotaCertsSpine d false _ [] (targs ++ [b]) _ oki c1
              hrtyW hrtyC (fun _ hx => nomatch hx) hargs' rfl hc0 hic
            cases oki with
            | false => cases h; exact ⟨hc1, fun hr => nomatch hr⟩
            | true =>
              obtain ⟨hc', hrest⟩ := ih.structEtaProjCerts d T us' targs b lpsT rest c1 res c'
                hT htargs hbW hbC hc1 h
              refine ⟨hc', fun hr => ?_⟩
              have hcs' := hcs rfl
              rw [List.map_nil, Expr.instantiateList_nil, hrtyE, List.map_append, List.map_singleton] at hcs'
              have hsp' : (cv.toConstantVal.type.stripPis ((targs.map HExpr.toExpr).length + 1)).isSome = true := by
                rw [List.length_map]; exact hsp
              exact .cons hfe' hlps hsp' hcs' (hrest hr)
        · simp only [hcond, ↓reduceIte] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ =>
        cases h; exact ⟨hc, fun hr => nomatch hr⟩

private theorem step_structEtaCertWithCached_both (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    (∀ d a b tb wtb c res c',
      a.Wf → b.Wf → wtb.Wf →
      a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      wtb.toExpr.constsResolve env = true →
      Infer env .io d b.toExpr tb → Red env d tb wtb.toExpr → c.Ok env →
      structEtaCertWithCached (fuel + 1) ctx d a b wtb c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)) ∧
    (∀ d a b wtb T us' cvT caps c c',
      a.Wf → b.Wf → wtb.Wf →
      a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      wtb.toExpr.constsResolve env = true →
      wtb.toExpr.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      towerSlotsAll env T caps.etaFields = false → c.Ok env →
      structEtaCertWithCached (fuel + 1) ctx d a b wtb c = .ok true c' →
      EtaProjCerts env d T us' wtb.toExpr.getAppArgs b.toExpr cvT.levelParams (List.range caps.etaFields)) := by
  have hcore : ∀ d a b wtb c res c',
      a.Wf → b.Wf → wtb.Wf →
      a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      wtb.toExpr.constsResolve env = true → c.Ok env →
      structEtaCertWithCached (fuel + 1) ctx d a b wtb c = .ok res c' →
      c'.Ok env ∧ (res = true →
        ∃ (cn : Key md) (cvc : ConstantVal md) (cnP cnF : Nat) (h : HStructEtaHead md),
          a.toExpr.getAppFn = .const cn h.us ∧
          a.toExpr.getAppArgs = h.aArgs.map HExpr.toExpr ∧
          env.find? cn = some (.ctorInfo cvc cnP cnF) ∧
          a.toExpr.getAppArgs.length = cnP + cnF ∧
          wtb.toExpr.getAppFn = .const h.T h.us' ∧
          wtb.toExpr.getAppArgs = h.wArgs.map HExpr.toExpr ∧
          env.find? h.T = some (.indInfo h.cvT.toConstantVal h.caps) ∧
          h.caps.eta = true ∧ h.caps.etaCtor = some cn ∧
          reservedBasisNames.contains h.T = false ∧
          reservedBasisNames.contains cn = false ∧
          wtb.toExpr.getAppArgs.length = h.caps.etaParams ∧
          h.us'.length = h.cvT.toConstantVal.levelParams.length ∧
          cvc.levelParams = h.cvT.toConstantVal.levelParams ∧
          (towerSlotsAll env h.T h.caps.etaFields || recSlotsAll env h.T h.caps.etaFields) = true ∧
          (∀ φ, Level.EvalEqList φ h.us h.us') ∧
          Certs env d false
            (h.cvT.toConstantVal.type.instantiateLevelParams h.cvT.toConstantVal.levelParams h.us')
            wtb.toExpr.getAppArgs ∧
          (towerSlotsAll env h.T h.caps.etaFields = false →
            EtaProjCerts env d h.T h.us' wtb.toExpr.getAppArgs b.toExpr
              h.cvT.toConstantVal.levelParams (List.range h.caps.etaFields)) ∧
          DefEqList env d (a.toExpr.getAppArgs.take h.caps.etaParams) wtb.toExpr.getAppArgs ∧
          DefEqList env d (a.toExpr.getAppArgs.drop h.caps.etaParams)
            (etaProjs env h.T h.us' wtb.toExpr.getAppArgs b.toExpr h.caps.etaFields)) := by
    intro d a b wtb c res c' haW hbW hwW haC hbC hwC hc h
    unfold structEtaCertWithCached at h
    cases hsh : hStructEtaHead ctx a wtb with
    | none => simp only [hsh] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩
    | some hd =>
      simp only [hsh] at h
      obtain ⟨cn, cvc, cnP, cnF, haFn, haArgs, hfc, haLen, hwFn, hwArgs, hfT, hcvTW,
        heta, hec, hresT, hresC, hwLen, husLen, hlpsEq, hslots, haElem, hwElem⟩ :=
        hStructEtaHead_sound hfa haW hwW haC hwC hsh
      have hT : (env.find? hd.T).isSome = true := by rw [hfT]; rfl
      cases hlvl : isEquivLvlListCached fuel hd.us hd.us' c with
      | err => simp only [hlvl] at h; exact nomatch h
      | ok okL c1 =>
        simp only [hlvl] at h
        obtain ⟨hlvlS, hc1⟩ := isEquivLvlListCached_sound hc hlvl
        cases okL with
        | false => cases h; exact ⟨hc1, fun hr => nomatch hr⟩
        | true =>
          have hcvTName : hd.cvT.name = hd.T := env_find?_name_eq hfT
          have hfTN : env.find? hd.cvT.name = some (.indInfo hd.cvT.toConstantVal hd.caps) := by
            rw [hcvTName]; exact hfT
          obtain ⟨hindW, hindE, hindC, hc1a⟩ :=
            constTyAtH_spec hwf hc1 hfTN rfl rfl hcvTW (us := hd.us')
          cases hic : iotaCertsSpineCached fuel ctx d false (constTyAtH hd.cvT hd.us' c1).1 [] hd.wArgs
              (constTyAtH hd.cvT hd.us' c1).2 with
          | err => simp only [hic] at h; exact nomatch h
          | ok oki c2 =>
            simp only [hic] at h
            obtain ⟨hc2, hcs⟩ := ih.iotaCertsSpine d false _ [] hd.wArgs _ oki c2
              hindW hindC (fun _ hx => nomatch hx) hwElem rfl hc1a hic
            cases oki with
            | false => cases h; exact ⟨hc2, fun hr => nomatch hr⟩
            | true =>
              have hproj : ∃ okP c3,
                  c3.Ok env ∧
                  (okP = true → towerSlotsAll env hd.T hd.caps.etaFields = false →
                    EtaProjCerts env d hd.T hd.us' (hd.wArgs.map HExpr.toExpr) b.toExpr
                      hd.cvT.levelParams (List.range hd.caps.etaFields)) ∧
                  (match (CacheBoolRes.ok okP c3) with
                   | .err => CacheBoolRes.err
                   | .ok false c3 => .ok false c3
                   | .ok true c3 =>
                     match defEqListCached fuel ctx d (hd.aArgs.take hd.caps.etaParams) hd.wArgs c3 with
                     | .err => .err
                     | .ok false c4 => .ok false c4
                     | .ok true c4 =>
                       defEqListCached fuel ctx d (hd.aArgs.drop hd.caps.etaParams)
                         (hEtaProjs ctx hd.T hd.us' hd.wArgs b hd.caps.etaFields) c4) = .ok res c' := by
                by_cases htw : hTowerSlotsAll ctx hd.T hd.caps.etaFields = true
                · simp only [htw, ↓reduceIte] at h
                  have htwE : towerSlotsAll env hd.T hd.caps.etaFields = true := by
                    rw [← hTowerSlotsAll_eq hfa hT]; exact htw
                  exact ⟨true, c2, hc2, (fun _ hfalse => by rw [htwE] at hfalse; exact nomatch hfalse), h⟩
                · simp only [htw, ↓reduceIte] at h
                  cases hpc : structEtaProjCertsCached fuel ctx d hd.T hd.us' hd.wArgs b
                      hd.cvT.levelParams (List.range hd.caps.etaFields) c2 with
                  | err => simp only [hpc] at h; exact nomatch h
                  | ok okP c3 =>
                    simp only [hpc] at h
                    obtain ⟨hc3, hpcS⟩ := ih.structEtaProjCerts d hd.T hd.us' hd.wArgs b
                      hd.cvT.levelParams (List.range hd.caps.etaFields) c2 okP c3 hT hwElem hbW hbC hc2 hpc
                    exact ⟨okP, c3, hc3, fun ht _ => hpcS ht, h⟩
              obtain ⟨okP, c3, hc3, hpcS, h⟩ := hproj
              cases okP with
              | false => cases h; exact ⟨hc3, fun hr => nomatch hr⟩
              | true =>
                cases hde1 : defEqListCached fuel ctx d (hd.aArgs.take hd.caps.etaParams) hd.wArgs c3 with
                | err => simp only [hde1] at h; exact nomatch h
                | ok ok1 c4 =>
                  simp only [hde1] at h
                  obtain ⟨hc4, hde1S⟩ := ih.defEqList d _ hd.wArgs c3 ok1 c4
                    (fun x hx => haElem x (List.mem_of_mem_take hx)) hwElem hc3 hde1
                  cases ok1 with
                  | false => cases h; exact ⟨hc4, fun hr => nomatch hr⟩
                  | true =>
                    obtain ⟨hpWC, hpE⟩ := hEtaProjs_spec hfa hT hd.us'
                      (fun x hx => (hwElem x hx).1) hbW
                      (fun x hx => (hwElem x hx).2) hbC hd.caps.etaFields hslots
                    obtain ⟨hc', hde2S⟩ := ih.defEqList d _ _ c4 res c'
                      (fun x hx => haElem x (List.mem_of_mem_drop hx)) hpWC hc4 h
                    refine ⟨hc', fun hr => ?_⟩
                    have hcs' := hcs rfl
                    rw [List.map_nil, Expr.instantiateList_nil, hindE, ← hwArgs] at hcs'
                    have hde1' := hde1S rfl
                    rw [List.map_take, ← haArgs, ← hwArgs] at hde1'
                    have hde2' := hde2S hr
                    rw [List.map_drop, ← haArgs, hpE, ← hwArgs] at hde2'
                    exact ⟨cn, cvc, cnP, cnF, hd, haFn, haArgs, hfc, haLen, hwFn, hwArgs, hfT,
                      heta, hec, hresT, hresC, hwLen, husLen, hlpsEq, hslots, hlvlS rfl, hcs',
                      fun htwF => hwArgs.symm ▸ hpcS rfl htwF, hde1', hde2'⟩
  refine ⟨?_, ?_⟩
  · intro d a b tb wtb c res c' haW hbW hwW haC hbC hwC hinfB hredB hc h
    obtain ⟨hc', hres⟩ := hcore d a b wtb c res c' haW hbW hwW haC hbC hwC hc h
    refine ⟨hc', fun hr => ?_⟩
    obtain ⟨cn, cvc, cnP, cnF, hd, haFn, _, hfc, haLen, hwFn, _, hfT, heta, hec, hresT, hresC,
      hwLen, husLen, hlpsEq, hslots, hlvlS, hcs, hpc, hde1, hde2⟩ := hres hr
    exact .structEta hinfB hredB haFn hfc haLen hwFn hfT heta hec hresT hresC hwLen husLen
      hlpsEq hslots hlvlS hcs hpc hde1 hde2
  · intro d a b wtb T us' cvT caps c c' haW hbW hwW haC hbC hwC hfn hfT htw hc h
    obtain ⟨_, hres⟩ := hcore d a b wtb c true c' haW hbW hwW haC hbC hwC hc h
    obtain ⟨_, _, _, _, hd, _, _, _, _, hwFn, _, hfT', _, _, _, _, _, _, _, _, _, _, hpc, _, _⟩ := hres rfl
    rw [hfn] at hwFn; injection hwFn with hTeq husEq; subst hTeq; subst husEq
    rw [hfT] at hfT'; injection hfT' with hciEq; injection hciEq with hcvEq hcapsEq
    have htw' : towerSlotsAll env hd.T hd.caps.etaFields = false := by rw [← hcapsEq]; exact htw
    have hres' := hpc htw'
    rw [← hcvEq, ← hcapsEq] at hres'
    exact hres'

private theorem step_structUnitCertCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d a b c res c',
      a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      c.Ok env → structUnitCertCached (fuel + 1) ctx d a b c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr) := by
  intro d a b c res c' haW hbW haC hbC hc h
  unfold structUnitCertCached at h
  cases hta : inferIOCached fuel ctx d a c with
  | err => simp only [hta] at h; exact nomatch h
  | ok ta c1 =>
    simp only [hta] at h
    obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.inferIO d a c ta c1 haW haC hc hta
    cases hwta : whnfCached fuel ctx d ta c1 with
    | err => simp only [hwta] at h; exact nomatch h
    | ok wta c2 =>
      simp only [hwta] at h
      obtain ⟨hwtaW, hwtaC, _, hredA, hc2⟩ := ih.whnf d ta c1 wta c2 htaW htaC hc1 hwta
      cases hsu : hStructUnitHead ctx wta with
      | none => simp only [hsu] at h; cases h; exact ⟨hc2, fun hr => nomatch hr⟩
      | some hd =>
        simp only [hsu] at h
        obtain ⟨T, caps, hwFn, hwArgs, hfT, hcvTW, hu, hresT, hwLen, husLen, hwElem⟩ :=
          hStructUnitHead_sound hfa hwtaW hwtaC hsu
        cases htb : inferIOCached fuel ctx d b c2 with
        | err => simp only [htb] at h; exact nomatch h
        | ok tb c3 =>
          simp only [htb] at h
          obtain ⟨htbW, htbC, hinfB, hc3⟩ := ih.inferIO d b c2 tb c3 hbW hbC hc2 htb
          cases hwtb : whnfCached fuel ctx d tb c3 with
          | err => simp only [hwtb] at h; exact nomatch h
          | ok wtb c4 =>
            simp only [hwtb] at h
            obtain ⟨hwtbW, hwtbC, _, hredB, hc4⟩ := ih.whnf d tb c3 wtb c4 htbW htbC hc3 hwtb
            cases hde : defeqCached fuel ctx d true wta wtb c4 with
            | err => simp only [hde] at h; exact nomatch h
            | ok okd c5 =>
              simp only [hde] at h
              obtain ⟨hc5, hdeS⟩ := ih.defeq d true wta wtb c4 okd c5 hwtaW hwtbW hwtaC hwtbC hc4 hde
              cases okd with
              | false => cases h; exact ⟨hc5, fun hr => nomatch hr⟩
              | true =>
                have hcvTName : hd.cvT.name = T := env_find?_name_eq hfT
                have hfTN : env.find? hd.cvT.name = some (.indInfo hd.cvT.toConstantVal caps) := by
                  rw [hcvTName]; exact hfT
                obtain ⟨hindW, hindE, hindC, hc5a⟩ :=
                  constTyAtH_spec hwf hc5 hfTN rfl rfl hcvTW (us := hd.us')
                obtain ⟨hc', hcs⟩ := ih.iotaCertsSpine d false _ [] hd.wArgs _ res c'
                  hindW hindC (fun _ hx => nomatch hx) hwElem rfl hc5a h
                refine ⟨hc', fun hr => ?_⟩
                have hcs' := hcs hr
                rw [List.map_nil, Expr.instantiateList_nil, hindE, ← hwArgs] at hcs'
                exact .structUnit hinfA hredA hwFn hfT hu hresT hwLen husLen hinfB hredB (hdeS rfl) hcs'

private theorem step_proofIrrelCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d a b c res c',
      a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      c.Ok env → proofIrrelCached (fuel + 1) ctx d a b c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr) := by
  intro d a b c res c' haW hbW haC hbC hc h
  unfold proofIrrelCached at h
  by_cases hpf : proofFastIsYesFO (hProofFastPair ctx a b) = true
  · simp only [hpf, ↓reduceIte] at h; cases h
    have hpy : hProofFastPair ctx a b = .yes := by
      cases hp : hProofFastPair ctx a b <;> simp [hp, proofFastIsYesFO] at hpf ⊢
    obtain ⟨hpa, hpb⟩ := hProofFastPair_yes hfa hwf haC hbC hpy
    exact ⟨hc, fun _ => .proofFast hpa hpb⟩
  · simp only [hpf, ↓reduceIte] at h
    cases hta : inferIOCached fuel ctx d a c with
    | err => simp only [hta] at h; exact nomatch h
    | ok ta c1 =>
      simp only [hta] at h
      obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.inferIO d a c ta c1 haW haC hc hta
      cases hwta : whnfCached fuel ctx d ta c1 with
      | err => simp only [hwta] at h; exact nomatch h
      | ok wta c2 =>
        simp only [hwta] at h
        obtain ⟨hwtaW, hwtaC, _, hredA, hc2⟩ := ih.whnf d ta c1 wta c2 htaW htaC hc1 hwta
        by_cases huA : hIsUnitLikeTy ctx wta = true
        · simp only [huA, ↓reduceIte] at h
          have huAE := hIsUnitLikeTy_sound hfa huA
          cases htb : inferIOCached fuel ctx d b c2 with
          | err => simp only [htb] at h; exact nomatch h
          | ok tb c3 =>
            simp only [htb] at h
            obtain ⟨htbW, htbC, hinfB, hc3⟩ := ih.inferIO d b c2 tb c3 hbW hbC hc2 htb
            cases hwtb : whnfCached fuel ctx d tb c3 with
            | err => simp only [hwtb] at h; exact nomatch h
            | ok wtb c4 =>
              simp only [hwtb] at h
              obtain ⟨_, _, _, hredB, hc4⟩ := ih.whnf d tb c3 wtb c4 htbW htbC hc3 hwtb
              cases h
              exact ⟨hc4, fun hr => .unitLike hinfA hredA huAE hinfB hredB (hIsUnitLikeTy_sound hfa hr)⟩
        · simp only [huA, ↓reduceIte] at h
          have hstepA : (c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)) ∨
              (match inferIOCached fuel ctx d ta c2 with
               | .err => CacheBoolRes.err
               | .ok tta c3 =>
                 match whnfCached fuel ctx d tta c3 with
                 | .err => .err
                 | .ok wa c4 =>
                   match hExprAsSort? wa with
                   | none => .ok false c4
                   | some uT =>
                     if uT.isAlwaysZero = true then
                       match inferIOCached fuel ctx d b c4 with
                       | .err => .err
                       | .ok tb c5 =>
                         if (!match hTypeSortPW ctx tb with | some pw => pwIsPropFO pw | none => true) = true then .ok false c5
                         else
                           match inferIOCached fuel ctx d tb c5 with
                           | .err => .err
                           | .ok ttb c6 =>
                             match whnfCached fuel ctx d ttb c6 with
                             | .err => .err
                             | .ok wb c7 =>
                               match hExprAsSort? wb with
                               | none => .ok false c7
                               | some vT => .ok vT.isAlwaysZero c7
                     else .ok false c4) = .ok res c' := by
            cases htsA : hTypeSortPW ctx ta with
            | none => simp only [htsA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
            | some pw =>
              simp only [htsA] at h
              cases hpw : pwIsPropFO pw with
              | false => simp only [hpw, Bool.not_false, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc2, fun hr => nomatch hr⟩
              | true => simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
          rcases hstepA with hdone | h
          · exact hdone
          · cases htta : inferIOCached fuel ctx d ta c2 with
            | err => simp only [htta] at h; exact nomatch h
            | ok tta c3 =>
              simp only [htta] at h
              obtain ⟨httaW, httaC, hinfTA, hc3⟩ := ih.inferIO d ta c2 tta c3 htaW htaC hc2 htta
              cases hwa : whnfCached fuel ctx d tta c3 with
              | err => simp only [hwa] at h; exact nomatch h
              | ok wa c4 =>
                simp only [hwa] at h
                obtain ⟨_, _, _, hredTA, hc4⟩ := ih.whnf d tta c3 wa c4 httaW httaC hc3 hwa
                cases hsu : hExprAsSort? wa with
                | none => simp only [hsu] at h; cases h; exact ⟨hc4, fun hr => nomatch hr⟩
                | some uT =>
                  simp only [hsu] at h
                  have hwaEq := hExprAsSort?_eq_some hsu
                  by_cases hu0 : Level.isAlwaysZero uT = true
                  · simp only [hu0, ↓reduceIte] at h
                    have huSem : ∀ φ, Level.eval φ uT = 0 := Level.isAlwaysZero_sound hu0
                    cases htb : inferIOCached fuel ctx d b c4 with
                    | err => simp only [htb] at h; exact nomatch h
                    | ok tb c5 =>
                      simp only [htb] at h
                      obtain ⟨htbW, htbC, hinfB, hc5⟩ := ih.inferIO d b c4 tb c5 hbW hbC hc4 htb
                      have hstepB : (c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)) ∨
                          (match inferIOCached fuel ctx d tb c5 with
                           | .err => CacheBoolRes.err
                           | .ok ttb c6 =>
                             match whnfCached fuel ctx d ttb c6 with
                             | .err => .err
                             | .ok wb c7 =>
                               match hExprAsSort? wb with
                               | none => .ok false c7
                               | some vT => .ok vT.isAlwaysZero c7) = .ok res c' := by
                        cases htsB : hTypeSortPW ctx tb with
                        | none => simp only [htsB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
                        | some pw =>
                          simp only [htsB] at h
                          cases hpw : pwIsPropFO pw with
                          | false => simp only [hpw, Bool.not_false, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc5, fun hr => nomatch hr⟩
                          | true => simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
                      rcases hstepB with hdone | h
                      · exact hdone
                      · cases httb : inferIOCached fuel ctx d tb c5 with
                        | err => simp only [httb] at h; exact nomatch h
                        | ok ttb c6 =>
                          simp only [httb] at h
                          obtain ⟨httbW, httbC, hinfTB, hc6⟩ := ih.inferIO d tb c5 ttb c6 htbW htbC hc5 httb
                          cases hwb : whnfCached fuel ctx d ttb c6 with
                          | err => simp only [hwb] at h; exact nomatch h
                          | ok wb c7 =>
                            simp only [hwb] at h
                            obtain ⟨_, _, _, hredTB, hc7⟩ := ih.whnf d ttb c6 wb c7 httbW httbC hc6 hwb
                            cases hsv : hExprAsSort? wb with
                            | none => simp only [hsv] at h; cases h; exact ⟨hc7, fun hr => nomatch hr⟩
                            | some vT =>
                              simp only [hsv] at h
                              have hwbEq := hExprAsSort?_eq_some hsv
                              cases h
                              refine ⟨hc7, fun hv0 => ?_⟩
                              rw [hwaEq] at hredTA; rw [hwbEq] at hredTB
                              exact .proofIrrel hinfA hinfTA hredTA huSem hinfB hinfTB hredTB
                                (Level.isAlwaysZero_sound hv0)
                  · simp only [hu0, ↓reduceIte] at h; cases h; exact ⟨hc4, fun hr => nomatch hr⟩

private theorem step_propIrrelCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d a b c res c',
      a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      c.Ok env → propIrrelCached (fuel + 1) ctx d a b c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr) := by
  intro d a b c res c' haW hbW haC hbC hc h
  unfold propIrrelCached at h
  cases hta : inferIOCached fuel ctx d a c with
    | err => simp only [hta] at h; exact nomatch h
    | ok ta c1 =>
      simp only [hta] at h
      obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.inferIO d a c ta c1 haW haC hc hta
      have hstepA : (c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)) ∨
          (match inferIOCached fuel ctx d ta c1 with
           | .err => CacheBoolRes.err
           | .ok tta c2 =>
             match whnfCached fuel ctx d tta c2 with
             | .err => .err
             | .ok wa c3 =>
               match hExprAsSort? wa with
               | none => .ok false c3
               | some uT =>
                 if uT.isAlwaysZero = true then
                   match inferIOCached fuel ctx d b c3 with
                   | .err => .err
                   | .ok tb c4 =>
                     if (!match hTypeSortPW ctx tb with | some pw => pwIsPropFO pw | none => true) = true then .ok false c4
                     else
                       match inferIOCached fuel ctx d tb c4 with
                       | .err => .err
                       | .ok ttb c5 =>
                         match whnfCached fuel ctx d ttb c5 with
                         | .err => .err
                         | .ok wb c6 =>
                           match hExprAsSort? wb with
                           | none => .ok false c6
                           | some vT => .ok vT.isAlwaysZero c6
                 else .ok false c3) = .ok res c' := by
        cases htsA : hTypeSortPW ctx ta with
        | none => simp only [htsA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
        | some pw =>
          simp only [htsA] at h
          cases hpw : pwIsPropFO pw with
          | false => simp only [hpw, Bool.not_false, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc1, fun hr => nomatch hr⟩
          | true => simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
      rcases hstepA with hdone | h
      · exact hdone
      · cases htta : inferIOCached fuel ctx d ta c1 with
        | err => simp only [htta] at h; exact nomatch h
        | ok tta c2 =>
          simp only [htta] at h
          obtain ⟨httaW, httaC, hinfTA, hc2⟩ := ih.inferIO d ta c1 tta c2 htaW htaC hc1 htta
          cases hwa : whnfCached fuel ctx d tta c2 with
          | err => simp only [hwa] at h; exact nomatch h
          | ok wa c3 =>
            simp only [hwa] at h
            obtain ⟨_, _, _, hredTA, hc3⟩ := ih.whnf d tta c2 wa c3 httaW httaC hc2 hwa
            cases hsu : hExprAsSort? wa with
            | none => simp only [hsu] at h; cases h; exact ⟨hc3, fun hr => nomatch hr⟩
            | some uT =>
              simp only [hsu] at h
              have hwaEq := hExprAsSort?_eq_some hsu
              by_cases hu0 : Level.isAlwaysZero uT = true
              · simp only [hu0, ↓reduceIte] at h
                have huSem : ∀ φ, Level.eval φ uT = 0 := Level.isAlwaysZero_sound hu0
                cases htb : inferIOCached fuel ctx d b c3 with
                | err => simp only [htb] at h; exact nomatch h
                | ok tb c4 =>
                  simp only [htb] at h
                  obtain ⟨htbW, htbC, hinfB, hc4⟩ := ih.inferIO d b c3 tb c4 hbW hbC hc3 htb
                  have hstepB : (c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr)) ∨
                      (match inferIOCached fuel ctx d tb c4 with
                       | .err => CacheBoolRes.err
                       | .ok ttb c5 =>
                         match whnfCached fuel ctx d ttb c5 with
                         | .err => .err
                         | .ok wb c6 =>
                           match hExprAsSort? wb with
                           | none => .ok false c6
                           | some vT => .ok vT.isAlwaysZero c6) = .ok res c' := by
                    cases htsB : hTypeSortPW ctx tb with
                    | none => simp only [htsB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
                    | some pw =>
                      simp only [htsB] at h
                      cases hpw : pwIsPropFO pw with
                      | false => simp only [hpw, Bool.not_false, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc4, fun hr => nomatch hr⟩
                      | true => simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
                  rcases hstepB with hdone | h
                  · exact hdone
                  · cases httb : inferIOCached fuel ctx d tb c4 with
                    | err => simp only [httb] at h; exact nomatch h
                    | ok ttb c5 =>
                      simp only [httb] at h
                      obtain ⟨httbW, httbC, hinfTB, hc5⟩ := ih.inferIO d tb c4 ttb c5 htbW htbC hc4 httb
                      cases hwb : whnfCached fuel ctx d ttb c5 with
                      | err => simp only [hwb] at h; exact nomatch h
                      | ok wb c6 =>
                        simp only [hwb] at h
                        obtain ⟨_, _, _, hredTB, hc6⟩ := ih.whnf d ttb c5 wb c6 httbW httbC hc5 hwb
                        cases hsv : hExprAsSort? wb with
                        | none => simp only [hsv] at h; cases h; exact ⟨hc6, fun hr => nomatch hr⟩
                        | some vT =>
                          simp only [hsv] at h
                          have hwbEq := hExprAsSort?_eq_some hsv
                          cases h
                          refine ⟨hc6, fun hv0 => ?_⟩
                          rw [hwaEq] at hredTA; rw [hwbEq] at hredTB
                          exact .proofIrrel hinfA hinfTA hredTA huSem hinfB hinfTB hredTB
                            (Level.isAlwaysZero_sound hv0)
              · simp only [hu0, ↓reduceIte] at h; cases h; exact ⟨hc3, fun hr => nomatch hr⟩

private theorem step_stuckIrrelCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d a b c res c',
      a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      c.Ok env → stuckIrrelCached (fuel + 1) ctx d a b c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr) := by
  intro d a b c res c' haW hbW haC hbC hc h
  unfold stuckIrrelCached at h
  have h1 : ∃ ok1 c1,
      c1.Ok env ∧ (ok1 = true → DefEq env d a.toExpr b.toExpr) ∧
      (match (CacheBoolRes.ok ok1 c1) with
       | .err => CacheBoolRes.err
       | .ok true c1 => .ok true c1
       | .ok false c1 =>
         let tryEtaR : CacheBoolRes md :=
           if hEtaCtorShape ctx b = true then
             match inferIOCached fuel ctx d a c1 with
             | .err => .err
             | .ok ta c2 =>
               match whnfCached fuel ctx d ta c2 with
               | .err => .err
               | .ok wta c3 => structEtaCertWithCached fuel ctx d b a wta c3
           else .ok false c1
         match tryEtaR with
         | .err => .err
         | .ok true c2 => .ok true c2
         | .ok false c2 =>
           match structUnitCertCached fuel ctx d a b c2 with
           | .err => .err
           | .ok true c3 => .ok true c3
           | .ok false c3 => proofIrrelCached fuel ctx d a b c3) = .ok res c' := by
    by_cases heL : hEtaCtorShape ctx a = true
    · simp only [heL, ↓reduceIte] at h
      cases htb : inferIOCached fuel ctx d b c with
      | err => simp only [htb] at h; exact nomatch h
      | ok tb c01 =>
        simp only [htb] at h
        obtain ⟨htbW, htbC, hinfB, hc01⟩ := ih.inferIO d b c tb c01 hbW hbC hc htb
        cases hwtb : whnfCached fuel ctx d tb c01 with
        | err => simp only [hwtb] at h; exact nomatch h
        | ok wtb c02 =>
          simp only [hwtb] at h
          obtain ⟨hwtbW, hwtbC, _, hredB, hc02⟩ := ih.whnf d tb c01 wtb c02 htbW htbC hc01 hwtb
          cases hse : structEtaCertWithCached fuel ctx d a b wtb c02 with
          | err => simp only [hse] at h; exact nomatch h
          | ok ok1 c1 =>
            simp only [hse] at h
            obtain ⟨hc1, hde1⟩ := ih.structEtaCertWith d a b tb.toExpr wtb c02 ok1 c1
              haW hbW hwtbW haC hbC hwtbC hinfB hredB hc02 hse
            exact ⟨ok1, c1, hc1, hde1, h⟩
    · simp only [heL, ↓reduceIte] at h
      exact ⟨false, c, hc, (fun hr => nomatch hr), h⟩
  obtain ⟨ok1, c1, hc1, hde1, h⟩ := h1
  cases ok1 with
  | true => cases h; exact ⟨hc1, fun _ => hde1 rfl⟩
  | false =>
    dsimp only at h
    have h2 : ∃ ok2 c2,
        c2.Ok env ∧ (ok2 = true → DefEq env d a.toExpr b.toExpr) ∧
        (match (CacheBoolRes.ok ok2 c2) with
         | .err => CacheBoolRes.err
         | .ok true c2 => .ok true c2
         | .ok false c2 =>
           match structUnitCertCached fuel ctx d a b c2 with
           | .err => .err
           | .ok true c3 => .ok true c3
           | .ok false c3 => proofIrrelCached fuel ctx d a b c3) = .ok res c' := by
      by_cases heR : hEtaCtorShape ctx b = true
      · simp only [heR, ↓reduceIte] at h
        cases hta : inferIOCached fuel ctx d a c1 with
        | err => simp only [hta] at h; exact nomatch h
        | ok ta c02 =>
          simp only [hta] at h
          obtain ⟨htaW, htaC, hinfA, hc02⟩ := ih.inferIO d a c1 ta c02 haW haC hc1 hta
          cases hwta : whnfCached fuel ctx d ta c02 with
          | err => simp only [hwta] at h; exact nomatch h
          | ok wta c03 =>
            simp only [hwta] at h
            obtain ⟨hwtaW, hwtaC, _, hredA, hc03⟩ := ih.whnf d ta c02 wta c03 htaW htaC hc02 hwta
            cases hse : structEtaCertWithCached fuel ctx d b a wta c03 with
            | err => simp only [hse] at h; exact nomatch h
            | ok ok2 c2 =>
              simp only [hse] at h
              obtain ⟨hc2, hde2⟩ := ih.structEtaCertWith d b a ta.toExpr wta c03 ok2 c2
                hbW haW hwtaW hbC haC hwtaC hinfA hredA hc03 hse
              exact ⟨ok2, c2, hc2, fun hr => .symm (hde2 hr), h⟩
      · simp only [heR, ↓reduceIte] at h
        exact ⟨false, c1, hc1, (fun hr => nomatch hr), h⟩
    obtain ⟨ok2, c2, hc2, hde2, h⟩ := h2
    cases ok2 with
    | true => cases h; exact ⟨hc2, fun _ => hde2 rfl⟩
    | false =>
      dsimp only at h
      cases hsu : structUnitCertCached fuel ctx d a b c2 with
      | err => simp only [hsu] at h; exact nomatch h
      | ok ok3 c3 =>
        simp only [hsu] at h
        obtain ⟨hc3, hde3⟩ := ih.structUnitCert d a b c2 ok3 c3 haW hbW haC hbC hc2 hsu
        cases ok3 with
        | true => cases h; exact ⟨hc3, fun _ => hde3 rfl⟩
        | false => exact ih.proofIrrel d a b c3 res c' haW hbW haC hbC hc3 h

private theorem step_etaCertCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d ty₁ body₁ m₁ b c res c',
      ty₁.Wf → body₁.Wf → b.Wf →
      ty₁.toExpr.constsResolve env = true → body₁.toExpr.constsResolve env = true →
      b.toExpr.constsResolve env = true → c.Ok env →
      etaCertCached (fuel + 1) ctx d ty₁ body₁ m₁ b c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d (.lam ty₁.toExpr body₁.toExpr m₁) b.toExpr) := by
  intro d ty₁ body₁ m₁ b c res c' htyW hbdW hbW htyC hbdC hbC hc h
  unfold etaCertCached at h
  cases htb : inferIOCached fuel ctx d b c with
  | err => simp only [htb] at h; exact nomatch h
  | ok tb c1 =>
    simp only [htb] at h
    obtain ⟨htbW, htbC, hinfB, hc1⟩ := ih.inferIO d b c tb c1 hbW hbC hc htb
    cases hwtb : whnfCached fuel ctx d tb c1 with
    | err => simp only [hwtb] at h; exact nomatch h
    | ok wtb c2 =>
      simp only [hwtb] at h
      obtain ⟨hwtbW, hwtbC, _, hredB, hc2⟩ := ih.whnf d tb c1 wtb c2 htbW htbC hc1 hwtb
      cases hp : hExprAsForall? wtb with
      | none => simp only [hp] at h; cases h; exact ⟨hc2, fun hr => nomatch hr⟩
      | some p =>
        simp only [hp] at h
        obtain ⟨hwEq, hwSubW, hwSubC⟩ := hExprAsForall?_eq_some hp
        obtain ⟨hpTyW, _⟩ := hwSubW hwtbW
        obtain ⟨hpTyC, _⟩ := hwSubC env hwtbC
        cases hde1 : defeqCached fuel ctx d true p.ty ty₁ c2 with
        | err => simp only [hde1] at h; exact nomatch h
        | ok ok1 c3 =>
          simp only [hde1] at h
          obtain ⟨hc3, hde1S⟩ := ih.defeq d true p.ty ty₁ c2 ok1 c3 hpTyW htyW hpTyC htyC hc2 hde1
          cases ok1 with
          | false => cases h; exact ⟨hc3, fun hr => nomatch hr⟩
          | true =>
            have hfvW : (HExpr.mkFVar d ty₁).Wf := .fvar d htyW
            have hfvC : (HExpr.mkFVar d ty₁).toExpr.constsResolve env = true := by
              rw [HExpr.toExpr_mkFVar]; exact htyC
            obtain ⟨hboW, hboE, hc3a⟩ := CheckCache.inst1C_spec hc3 hbdW hfvW 0
            have hboC : (c3.inst1C body₁ (HExpr.mkFVar d ty₁) 0).val.toExpr.constsResolve env = true := by
              rw [hboE, HExpr.toExpr_mkFVar]
              have h1 := constsResolve_instantiateList [.fvar d ty₁.toExpr] body₁.toExpr 0 hbdC
                (fun x hx => by simp at hx; subst hx; exact htyC)
              simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
            have happW : (HExpr.mkApp b (HExpr.mkFVar d ty₁)).Wf := .app hbW hfvW
            have happC : (HExpr.mkApp b (HExpr.mkFVar d ty₁)).toExpr.constsResolve env = true := by
              rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkFVar]
              simp only [Expr.constsResolve, hbC, htyC, Bool.and_self]
            cases hde2 : defeqCached fuel ctx (d + 1) true
                (c3.inst1C body₁ (HExpr.mkFVar d ty₁) 0).val (HExpr.mkApp b (HExpr.mkFVar d ty₁))
                (c3.inst1C body₁ (HExpr.mkFVar d ty₁) 0).cache with
            | err => simp only [hde2] at h; exact nomatch h
            | ok ok2 c4 =>
              simp only [hde2] at h
              obtain ⟨hc4, hde2S⟩ := ih.defeq (d + 1) true _ _ _ ok2 c4 hboW happW hboC happC hc3a hde2
              cases ok2 with
              | false => cases h; exact ⟨hc4, fun hr => nomatch hr⟩
              | true =>
                by_cases hpw : pwEqFO m₁.pw p.bmeta.pw = true
                · simp only [hpw, ↓reduceIte] at h; cases h
                  refine ⟨hc4, fun _ => ?_⟩
                  rw [hwEq] at hredB
                  have hde2' := hde2S rfl
                  rw [hboE, HExpr.toExpr_mkApp, HExpr.toExpr_mkFVar] at hde2'
                  exact .eta hinfB hredB (hde1S rfl) hde2' (beq_iff_eq.mp (pwEqFO_eq m₁.pw p.bmeta.pw ▸ hpw))
                · simp only [hpw, ↓reduceIte] at h; exact nomatch h

/-! ### Section 2.3: Step Lemmas (Batch 2B: Next 10 Mutual Functions) -/

private theorem step_defeqTeleCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d isForall a b fvsRev c res c',
      a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      hAllBVarClosed fvsRev = true → c.Ok env →
      defeqTeleCached (fuel + 1) ctx d isForall a b fvsRev c = .ok res c' →
      c'.Ok env ∧ (res = true →
        DefEq env d (a.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
          (b.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)) := by
  intro d isForall a b fvsRev c res c' haW hbW haC hbC hfvs hcl hc h
  unfold defeqTeleCached at h
  by_cases heq : hexprEqFO a b = true
  · simp only [heq, ↓reduceIte] at h; cases h
    have hab : a.toExpr = b.toExpr := congrArg HExpr.toExpr (HExpr.Wf.eq_of_hexprEqFO haW hbW heq)
    exact ⟨hc, fun _ => by rw [hab]; exact .refl⟩
  · simp only [heq, ↓reduceIte] at h
    have hfvsW : ∀ s ∈ fvsRev, s.Wf := fun s hs => (hfvs s hs).1
    have hcl0 : ∀ s ∈ fvsRev, s.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hfvsW).mp hcl
    have hfvsC : ∀ x ∈ fvsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs s hs).2
    cases hbp : hExtractBinderPair isForall a b with
    | none =>
      simp only [hbp] at h
      obtain ⟨ha'W, ha'E, hc0⟩ := CheckCache.instListClosedC_spec hc haW hfvsW hcl0 0
      obtain ⟨hb'W, hb'E, hc1⟩ := CheckCache.instListClosedC_spec hc0 hbW hfvsW hcl0 0
      have ha'C : (c.instListClosedC a fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [ha'E]; exact constsResolve_instantiateList _ a.toExpr 0 haC hfvsC
      have hb'C : ((c.instListClosedC a fvsRev 0).cache.instListClosedC b fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [hb'E]; exact constsResolve_instantiateList _ b.toExpr 0 hbC hfvsC
      obtain ⟨hc', hde⟩ := ih.defeq d true _ _ _ res c' ha'W hb'W ha'C hb'C hc1 h
      exact ⟨hc', fun hr => by have h0 := hde hr; rwa [ha'E, hb'E] at h0⟩
    | some bp =>
      simp only [hbp] at h
      obtain ⟨ht1W, hb1W, ht2W, hb2W, ht1C, hb1C, ht2C, hb2C, habShape⟩ :=
        hExtractBinderPair_spec haW hbW haC hbC hbp
      obtain ⟨hty2W, hty2E, hc0⟩ := CheckCache.instListClosedC_spec hc ht2W hfvsW hcl0 0
      have hty2C : (c.instListClosedC bp.ty₂ fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [hty2E]; exact constsResolve_instantiateList _ bp.ty₂.toExpr 0 ht2C hfvsC
      cases hdom : (if hexprEqFO bp.ty₁ bp.ty₂ then CacheBoolRes.ok true (c.instListClosedC bp.ty₂ fvsRev 0).cache
          else
            let r1 := (c.instListClosedC bp.ty₂ fvsRev 0).cache.instListClosedC bp.ty₁ fvsRev 0
            defeqCached fuel ctx d true r1.val (c.instListClosedC bp.ty₂ fvsRev 0).val r1.cache) with
      | err => simp only [hdom] at h; exact nomatch h
      | ok ok1 c1 =>
        simp only [hdom] at h
        have ⟨hc1, hde1S⟩ : c1.Ok env ∧
            (ok1 = true → DefEq env d (bp.ty₁.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
              (bp.ty₂.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)) := by
          by_cases hteq : hexprEqFO bp.ty₁ bp.ty₂ = true
          · simp only [hteq, ↓reduceIte] at hdom; cases hdom
            have htEq : bp.ty₁.toExpr = bp.ty₂.toExpr :=
              congrArg HExpr.toExpr (HExpr.Wf.eq_of_hexprEqFO ht1W ht2W hteq)
            exact ⟨hc0, fun _ => by rw [htEq]; exact .refl⟩
          · simp only [hteq, ↓reduceIte] at hdom
            obtain ⟨hty1W, hty1E, hc0a⟩ := CheckCache.instListClosedC_spec hc0 ht1W hfvsW hcl0 0
            have hty1C : ((c.instListClosedC bp.ty₂ fvsRev 0).cache.instListClosedC bp.ty₁ fvsRev 0).val.toExpr.constsResolve env = true := by
              rw [hty1E]; exact constsResolve_instantiateList _ bp.ty₁.toExpr 0 ht1C hfvsC
            obtain ⟨hc1, hde1⟩ := ih.defeq d true _ _ _ ok1 c1 hty1W hty2W hty1C hty2C hc0a hdom
            exact ⟨hc1, fun ht => by have h0 := hde1 ht; rwa [hty1E, hty2E] at h0⟩
        cases ok1 with
        | false => cases h; exact ⟨hc1, fun hr => nomatch hr⟩
        | true =>
          obtain ⟨hfvEq, hc1a⟩ := CheckCache.internFVarC_spec hc1 d hty2W
          have hfvW : (c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val.Wf := by
            rw [hfvEq]; exact .fvar d hty2W
          have hfvE : (c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val.toExpr =
              .fvar d (bp.ty₂.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
            rw [hfvEq, HExpr.toExpr_mkFVar, hty2E]
          have hfvC : (c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val.toExpr.constsResolve env = true := by
            rw [hfvE]; exact hty2E ▸ hty2C
          have hfvs' : ∀ s ∈ (c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val :: fvsRev,
              s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
            rcases List.mem_cons.mp hs with rfl | hm; exact ⟨hfvW, hfvC⟩; exact hfvs s hm
          have hcl' : hAllBVarClosed ((c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val :: fvsRev) = true := by
            have hbb0 : (c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val.bvarBound = 0 := by
              rw [hfvW.bvarBound_eq, hfvE]; rfl
            simp only [hAllBVarClosed, hbb0, Nat.beq_refl, Bool.true_and, hcl]
          cases h2 : defeqTeleCached fuel ctx (d + 1) isForall bp.body₁ bp.body₂
              ((c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).val :: fvsRev)
              (c1.internFVarC d (c.instListClosedC bp.ty₂ fvsRev 0).val).cache with
          | err => simp only [h2] at h; exact nomatch h
          | ok ok2 c2 =>
            simp only [h2] at h
            obtain ⟨hc2, hde2S⟩ := ih.defeqTele (d + 1) isForall bp.body₁ bp.body₂ _ _ ok2 c2
              hb1W hb2W hb1C hb2C hfvs' hcl' hc1a h2
            cases ok2 with
            | false => cases h; exact ⟨hc2, fun hr => nomatch hr⟩
            | true =>
              by_cases hpw : pwEqFO bp.m₁.pw bp.m₂.pw = true
              · simp only [hpw, ↓reduceIte] at h; cases h
                refine ⟨hc2, fun _ => ?_⟩
                have hde2 := hde2S rfl
                simp only [List.map_cons, hfvE] at hde2
                rw [Expr.instantiateList_cons, Expr.instantiateList_cons] at hde2
                have hpwEq : bp.m₁.pw = bp.m₂.pw := beq_iff_eq.mp (pwEqFO_eq bp.m₁.pw bp.m₂.pw ▸ hpw)
                cases isForall with
                | true =>
                  obtain ⟨haE, hbE⟩ := habShape
                  rw [haE, hbE, Expr.instantiateList, Expr.instantiateList]
                  exact .forallE (hde1S rfl) hde2 hpwEq
                | false =>
                  obtain ⟨haE, hbE⟩ := habShape
                  rw [haE, hbE, Expr.instantiateList, Expr.instantiateList]
                  exact .lam (hde1S rfl) hde2 hpwEq
              · simp only [hpw, ↓reduceIte] at h; exact nomatch h

private theorem step_defeqStuckCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d a' b' c res c',
      a'.Wf → b'.Wf → a'.toExpr.constsResolve env = true → b'.toExpr.constsResolve env = true →
      c.Ok env → defeqStuckCached (fuel + 1) ctx d a' b' c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a'.toExpr b'.toExpr) := by
  intro d a' b' c res c' haW hbW haC hbC hc h
  unfold defeqStuckCached at h
  have hcl := hClassifyStuck_spec (env := env) (d := d) haW hbW haC hbC
  cases hst : hClassifyStuck a' b' with
  | okTrue => simp only [hst] at h hcl; cases h; exact ⟨hc, fun _ => hcl⟩
  | okFalse => simp only [hst] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩
  | eqLevel u v =>
    simp only [hst] at h hcl
    obtain ⟨heq, hc'⟩ := isEquivLvlCached_sound hc h
    exact ⟨hc', fun hr => hcl (heq hr)⟩
  | eqConst us us' =>
    simp only [hst] at h hcl
    cases hl : isEquivLvlListCached fuel us us' c with
    | err => simp only [hl] at h; exact nomatch h
    | ok okL c1 =>
      simp only [hl] at h
      obtain ⟨heq, hc1⟩ := isEquivLvlListCached_sound hc hl
      cases okL with
      | true => cases h; exact ⟨hc1, fun _ => hcl (heq rfl)⟩
      | false => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
  | defeqPair x y =>
    simp only [hst] at h hcl
    obtain ⟨hxW, hyW, hxC, hyC, hto⟩ := hcl
    obtain ⟨hc', hde⟩ := ih.defeq d true x y c res c' hxW hyW hxC hyC hc h
    exact ⟨hc', fun hr => hto (hde hr)⟩
  | strLitL st =>
    simp only [hst] at h hcl
    obtain ⟨hc1, hstep⟩ := hStrLitDefEqStepL_spec (d := d) hfa hwf st hbW hbC hc
    cases hs : hStrLitDefEqStepL ctx st b' c with
    | mk opt c1 =>
      rw [hs] at hc1 hstep; simp only [hs] at h
      cases opt with
      | none => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
      | some p =>
        obtain ⟨hlW, hrW, hlC, hrC, hto⟩ := hstep p rfl
        obtain ⟨hc', hde⟩ := ih.defeq d true p.lhs p.rhs c1 res c' hlW hrW hlC hrC hc1 h
        exact ⟨hc', fun hr => by rw [hcl]; exact hto (hde hr)⟩
  | strLitR st =>
    simp only [hst] at h hcl
    obtain ⟨hc1, hstep⟩ := hStrLitDefEqStepR_spec (d := d) hfa hwf st haW haC hc
    cases hs : hStrLitDefEqStepR ctx a' st c with
    | mk opt c1 =>
      rw [hs] at hc1 hstep; simp only [hs] at h
      cases opt with
      | none => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
      | some p =>
        obtain ⟨hlW, hrW, hlC, hrC, hto⟩ := hstep p rfl
        obtain ⟨hc', hde⟩ := ih.defeq d true p.lhs p.rhs c1 res c' hlW hrW hlC hrC hc1 h
        exact ⟨hc', fun hr => by rw [hcl]; exact hto (hde hr)⟩
  | binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
    simp only [hst] at h hcl
    obtain ⟨ht1W, hb1W, ht2W, hb2W, ht1C, hb1C, ht2C, hb2C, habShape⟩ := hcl
    cases h1 : defeqCached fuel ctx d true ty₁ ty₂ c with
    | err => simp only [h1] at h; exact nomatch h
    | ok ok1 c1 =>
      simp only [h1] at h
      obtain ⟨hc1, hde1⟩ := ih.defeq d true ty₁ ty₂ c ok1 c1 ht1W ht2W ht1C ht2C hc h1
      cases ok1 with
      | false => cases h; exact ⟨hc1, fun hr => nomatch hr⟩
      | true =>
        obtain ⟨hfvEq, hc1a⟩ := CheckCache.internFVarC_spec hc1 d ht2W
        have hfvW : (c1.internFVarC d ty₂).val.Wf := by rw [hfvEq]; exact .fvar d ht2W
        have hfvE : (c1.internFVarC d ty₂).val.toExpr = .fvar d ty₂.toExpr := by
          rw [hfvEq, HExpr.toExpr_mkFVar]
        have hfvC : (c1.internFVarC d ty₂).val.toExpr.constsResolve env = true := by
          rw [hfvE]; exact ht2C
        have hfvs : ∀ s ∈ [(c1.internFVarC d ty₂).val], s.Wf ∧ s.toExpr.constsResolve env = true := by
          intro s hs; simp at hs; subst hs; exact ⟨hfvW, hfvC⟩
        have hcl1 : hAllBVarClosed [(c1.internFVarC d ty₂).val] = true := by
          have hbb0 : (c1.internFVarC d ty₂).val.bvarBound = 0 := by rw [hfvW.bvarBound_eq, hfvE]; rfl
          simp only [hAllBVarClosed, hbb0, Nat.beq_refl, Bool.and_true]
        cases h2 : defeqTeleCached fuel ctx (d + 1) isForall body₁ body₂ [(c1.internFVarC d ty₂).val]
            (c1.internFVarC d ty₂).cache with
        | err => simp only [h2] at h; exact nomatch h
        | ok ok2 c2 =>
          simp only [h2] at h
          obtain ⟨hc2, hde2⟩ := ih.defeqTele (d + 1) isForall body₁ body₂ _ _ ok2 c2
            hb1W hb2W hb1C hb2C hfvs hcl1 hc1a h2
          cases ok2 with
          | false => cases h; exact ⟨hc2, fun hr => nomatch hr⟩
          | true =>
            by_cases hpw : pwEqFO m₁.pw m₂.pw = true
            · simp only [hpw, ↓reduceIte] at h; cases h
              refine ⟨hc2, fun _ => ?_⟩
              have hde2' := hde2 rfl
              simp only [List.map_singleton, hfvE, Expr.instantiateList_cons, Expr.instantiateList_nil] at hde2'
              have hpwEq : m₁.pw = m₂.pw := beq_iff_eq.mp (pwEqFO_eq m₁.pw m₂.pw ▸ hpw)
              cases isForall with
              | true =>
                obtain ⟨haE, hbE⟩ := habShape; rw [haE, hbE]; exact .forallE (hde1 rfl) hde2' hpwEq
              | false =>
                obtain ⟨haE, hbE⟩ := habShape; rw [haE, hbE]; exact .lam (hde1 rfl) hde2' hpwEq
            · simp only [hpw, ↓reduceIte] at h; exact nomatch h
  | appApp fn₁ fn₂ as₁ as₂ =>
    simp only [hst] at h hcl
    obtain ⟨hf1W, hf2W, hf1C, hf2C, has1, has2, hto⟩ := hcl
    cases h1 : defeqCached fuel ctx d true fn₁ fn₂ c with
    | err => simp only [h1] at h; exact nomatch h
    | ok ok1 c1 =>
      simp only [h1] at h
      obtain ⟨hc1, hde1⟩ := ih.defeq d true fn₁ fn₂ c ok1 c1 hf1W hf2W hf1C hf2C hc h1
      cases ok1 with
      | false => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
      | true =>
        cases h2 : defEqListCached fuel ctx d as₁ as₂ c1 with
        | err => simp only [h2] at h; exact nomatch h
        | ok ok2 c2 =>
          simp only [h2] at h
          obtain ⟨hc2, hde2⟩ := ih.defEqList d as₁ as₂ c1 ok2 c2 has1 has2 hc1 h2
          cases ok2 with
          | true => cases h; exact ⟨hc2, fun _ => hto (hde1 rfl) (hde2 rfl)⟩
          | false => exact ih.stuckIrrel d a' b' c2 res c' haW hbW haC hbC hc2 h
  | projSub e₁ e₂ =>
    simp only [hst] at h hcl
    obtain ⟨he1W, he2W, he1C, he2C, hto⟩ := hcl
    cases h1 : defeqCached fuel ctx d true e₁ e₂ c with
    | err => simp only [h1] at h; exact nomatch h
    | ok ok1 c1 =>
      simp only [h1] at h
      obtain ⟨hc1, hde1⟩ := ih.defeq d true e₁ e₂ c ok1 c1 he1W he2W he1C he2C hc h1
      cases ok1 with
      | true => cases h; exact ⟨hc1, fun _ => hto (hde1 rfl)⟩
      | false => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
  | etaL ty₁ body₁ m₁ =>
    simp only [hst] at h hcl
    obtain ⟨ht1W, hb1W, ht1C, hb1C, haE⟩ := hcl
    cases h1 : etaCertCached fuel ctx d ty₁ body₁ m₁ b' c with
    | err => simp only [h1] at h; exact nomatch h
    | ok ok1 c1 =>
      simp only [h1] at h
      obtain ⟨hc1, hde1⟩ := ih.etaCert d ty₁ body₁ m₁ b' c ok1 c1 ht1W hb1W hbW ht1C hb1C hbC hc h1
      cases ok1 with
      | true => cases h; exact ⟨hc1, fun _ => by rw [haE]; exact hde1 rfl⟩
      | false => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
  | etaR ty₂ body₂ m₂ =>
    simp only [hst] at h hcl
    obtain ⟨ht2W, hb2W, ht2C, hb2C, hbE⟩ := hcl
    cases h1 : etaCertCached fuel ctx d ty₂ body₂ m₂ a' c with
    | err => simp only [h1] at h; exact nomatch h
    | ok ok1 c1 =>
      simp only [h1] at h
      obtain ⟨hc1, hde1⟩ := ih.etaCert d ty₂ body₂ m₂ a' c ok1 c1 ht2W hb2W haW ht2C hb2C haC hc h1
      cases ok1 with
      | true => cases h; exact ⟨hc1, fun _ => by rw [hbE]; exact .symm (hde1 rfl)⟩
      | false => exact ih.stuckIrrel d a' b' c1 res c' haW hbW haC hbC hc1 h
  | irrel =>
    simp only [hst] at h
    exact ih.stuckIrrel d a' b' c res c' haW hbW haC hbC hc h

private theorem clampDepthPair_lt_spec {md : Mode} {d : Nat} {a b : HExpr md}
    (haW : a.Wf) (hbW : b.Wf) (hlt : Nat.blt (HExpr.clampDepthPair d a b) d = true) :
    HExpr.clampDepthPair d a b ≤ d ∧
    HExpr.clampDepthPair d a b = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
  refine ⟨Nat.le_of_lt (Nat.le_of_ble_eq_true hlt), ?_⟩
  unfold HExpr.clampDepthPair at hlt ⊢
  dsimp only at hlt ⊢
  have h1 : natMaxFO a.fvarBound b.fvarBound = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
    rw [natMaxFO_eq, haW.fvarBound_eq, hbW.fvarBound_eq]
  by_cases hd0 : Nat.beq d 0 = true
  · rw [ite_eq_left hd0] at hlt
    have := Nat.eq_of_beq_eq_true hd0; subst this
    exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_ble_eq_true hlt))
  · rw [ite_eq_right hd0] at hlt ⊢
    by_cases hbl : Nat.blt (natMaxFO a.fvarBound b.fvarBound) d = true
    · rw [ite_eq_left hbl, h1]
    · rw [ite_eq_right hbl] at hlt
      exact False.elim (Nat.lt_irrefl d (Nat.le_of_ble_eq_true hlt))

private theorem match_boolRes_eq {md : Mode} {x : CacheBoolRes md}
    {fErr : CacheBoolRes md} {fT fF : CheckCache md → CacheBoolRes md} {y : CacheBoolRes md}
    (h : (match x with | .err => fErr | .ok true c => fT c | .ok false c => fF c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok true c ∧ fT c = y) ∨
    (∃ c, x = .ok false c ∧ fF c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok b c => cases b with
    | true => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | false => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem match_optRes_eq {md : Mode} {x : CacheOptRes md}
    {fErr : CacheBoolRes md} {fS : HExpr md → CheckCache md → CacheBoolRes md}
    {fN : CheckCache md → CacheBoolRes md} {y : CacheBoolRes md}
    (h : (match x with | .err => fErr | .ok (some e) c => fS e c | .ok none c => fN c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ e c, x = .ok (some e) c ∧ fS e c = y) ∨
    (∃ c, x = .ok none c ∧ fN c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok o c => cases o with
    | some e => exact Or.inr (Or.inl ⟨e, c, rfl, h⟩)
    | none => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem match_option_eq {md : Mode} {x : Option (HUnfoldInfo md)}
    {fSome : HUnfoldInfo md → CacheBoolRes md} {fNone : CacheBoolRes md} {y : CacheBoolRes md}
    (h : (match x with | some a => fSome a | none => fNone) = y) :
    (∃ a, x = some a ∧ fSome a = y) ∨ (x = none ∧ fNone = y) := by
  cases x with
  | some a => exact Or.inl ⟨a, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

private theorem match_optLvl_eq {md : Mode} {x : Option Level}
    {fSome : Level → CacheLvlPwRes md} {fNone : CacheLvlPwRes md} {y : CacheLvlPwRes md}
    (h : (match x with | some v => fSome v | none => fNone) = y) :
    (∃ v, x = some v ∧ fSome v = y) ∨ (x = none ∧ fNone = y) := by
  cases x with
  | some v => exact Or.inl ⟨v, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

private theorem match_optExpr_eq {md : Mode} {x : Option (HExpr md)}
    {fSome : HExpr md → CacheRes md} {fNone : CacheRes md} {y : CacheRes md}
    (h : (match x with | some v => fSome v | none => fNone) = y) :
    (∃ v, x = some v ∧ fSome v = y) ∨ (x = none ∧ fNone = y) := by
  cases x with
  | some v => exact Or.inl ⟨v, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

private theorem match_cacheRes_eq {md : Mode} {x : CacheRes md}
    {fErr : CacheBoolRes md} {fOk : HExpr md → CheckCache md → CacheBoolRes md} {y : CacheBoolRes md}
    (h : (match x with | .err => fErr | .ok e c => fOk e c) = y) :
    (x = .err ∧ fErr = y) ∨ (∃ e c, x = .ok e c ∧ fOk e c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok e c => exact Or.inr ⟨e, c, rfl, h⟩

private theorem defeqCoreCached_succ {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (depth : Nat) (pi : Bool) (a' b' : HExpr md) (cache : CheckCache md) :
    defeqCoreCached (fuel + 1) ctx depth pi a' b' cache =
    (if hexprEqFO a' b' then .ok true cache
    else if Nat.blt (HExpr.clampDepthPair depth a' b') depth then
      defeqCoreCached fuel ctx (HExpr.clampDepthPair depth a' b') pi a' b' cache
    else
      let piRes : ProofFastResult :=
        if pi && !hExprQuickPair a' b' then hProofFastPair ctx a' b' else .no
      match (if proofFastIsYesFO piRes then CacheBoolRes.ok true cache
             else if proofFastIsNoFO piRes then .ok false cache
             else propIrrelCached fuel ctx depth a' b' cache) with
      | .err => .err
      | .ok true c1 => .ok true c1
      | .ok false c1 =>
        match (if hIsNatRedCandidate a' && Nat.beq (HExpr.fvarBound a') 0 then
                 reduceNatCached fuel ctx 0 a' c1
               else CacheOptRes.ok none c1) with
        | .err => .err
        | .ok (some a₂) c2 =>
          if hExprIsLit a₂ then defeqCoreCached fuel ctx depth true a₂ b' c2
          else
            match whnfCoreCached fuel ctx true depth a₂ c2 with
            | .err => .err
            | .ok a₂' c3 => defeqCoreCached fuel ctx depth true a₂' b' c3
        | .ok none c2 =>
          match (if hIsNatRedCandidate b' && Nat.beq (HExpr.fvarBound b') 0 then
                   reduceNatCached fuel ctx 0 b' c2
                 else CacheOptRes.ok none c2) with
          | .err => .err
          | .ok (some b₂) c3 =>
            if hExprIsLit b₂ then defeqCoreCached fuel ctx depth true a' b₂ c3
            else
              match whnfCoreCached fuel ctx true depth b₂ c3 with
              | .err => .err
              | .ok b₂' c4 => defeqCoreCached fuel ctx depth true a' b₂' c4
          | .ok none c3 =>
            match (match hMatchNatOffsetPair a' b' with
              | .none => CacheBoolRes.ok false c3
              | .eq ba bb needsAdd =>
                if ctx.hasNat && (!needsAdd || hNatAddTyOk ctx) then
                  defeqCached fuel ctx depth true ba bb c3
                else .ok false c3
              | .zeroL ba =>
                if ctx.hasNat && hNatAddTyOk ctx then defeqCached fuel ctx depth true ba b' c3
                else .ok false c3
              | .zeroR bb =>
                if ctx.hasNat && hNatAddTyOk ctx then defeqCached fuel ctx depth true a' bb c3
                else .ok false c3) with
            | .err => .err
            | .ok true c4 => .ok true c4
            | .ok false c4 =>
              match hUnfoldInfo ctx a' with
              | some infoA =>
                match hUnfoldInfo ctx b' with
                | some infoB =>
                  if reducibilityHintLtFO infoB.hint infoA.hint then
                    let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                    if hExprNeedsWhnfCore ua then
                      match whnfCoreCached fuel ctx true depth ua c4a with
                      | .err => .err
                      | .ok a₂' c5 => defeqCoreCached fuel ctx depth false a₂' b' c5
                    else defeqCoreCached fuel ctx depth false ua b' c4a
                  else if reducibilityHintLtFO infoA.hint infoB.hint then
                    let (ub, c4a) := hApplyUnfoldInfo infoB b' c4
                    if hExprNeedsWhnfCore ub then
                      match whnfCoreCached fuel ctx true depth ub c4a with
                      | .err => .err
                      | .ok b₂' c5 => defeqCoreCached fuel ctx depth false a' b₂' c5
                    else defeqCoreCached fuel ctx depth false a' ub c4a
                  else if reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                      keyEqArr infoA.key infoB.key then
                    match (match hSameHeadMatch a' b' with
                      | .constEq us us' as bs =>
                        match isEquivLvlListCached fuel us us' c4 with
                        | .err => CacheBoolRes.ok false c4
                        | .ok true c4a => defEqListCached fuel ctx depth as bs c4a
                        | .ok false c4a => .ok false c4a
                      | .fvarEq _ _ => .ok false c4
                      | .none => .ok false c4) with
                    | .err => .err
                    | .ok true c5 => .ok true c5
                    | .ok false c5 =>
                      let (ua, c5a) := hApplyUnfoldInfo infoA a' c5
                      let (ub, c5b) := hApplyUnfoldInfo infoB b' c5a
                      defeqCached fuel ctx depth false ua ub c5b
                  else
                    let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                    let (ub, c4b) := hApplyUnfoldInfo infoB b' c4a
                    defeqCached fuel ctx depth false ua ub c4b
                | none =>
                  if hHeadIsProj b' then
                    match whnfCoreCached fuel ctx false depth b' c4 with
                    | .err => .err
                    | .ok b₂ c5 =>
                      if !hexprEqFO b₂ b' then defeqCoreCached fuel ctx depth true a' b₂ c5
                      else
                        let (ua, c5a) := hApplyUnfoldInfo infoA a' c5
                        if hExprNeedsWhnfCore ua then
                          match whnfCoreCached fuel ctx true depth ua c5a with
                          | .err => .err
                          | .ok a₂' c6 => defeqCoreCached fuel ctx depth false a₂' b' c6
                        else defeqCoreCached fuel ctx depth false ua b' c5a
                  else
                    let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                    if hExprNeedsWhnfCore ua then
                      match whnfCoreCached fuel ctx true depth ua c4a with
                      | .err => .err
                      | .ok a₂' c5 => defeqCoreCached fuel ctx depth false a₂' b' c5
                    else defeqCoreCached fuel ctx depth false ua b' c4a
              | none =>
                match hUnfoldInfo ctx b' with
                | some infoB =>
                  if hHeadIsProj a' then
                    match whnfCoreCached fuel ctx false depth a' c4 with
                    | .err => .err
                    | .ok a₂ c5 =>
                      if !hexprEqFO a₂ a' then defeqCoreCached fuel ctx depth true a₂ b' c5
                      else
                        let (ub, c5a) := hApplyUnfoldInfo infoB b' c5
                        if hExprNeedsWhnfCore ub then
                          match whnfCoreCached fuel ctx true depth ub c5a with
                          | .err => .err
                          | .ok b₂' c6 => defeqCoreCached fuel ctx depth false a' b₂' c6
                        else defeqCoreCached fuel ctx depth false a' ub c5a
                  else
                    let (ub, c4a) := hApplyUnfoldInfo infoB b' c4
                    if hExprNeedsWhnfCore ub then
                      match whnfCoreCached fuel ctx true depth ub c4a with
                      | .err => .err
                      | .ok b₂' c5 => defeqCoreCached fuel ctx depth false a' b₂' c5
                    else defeqCoreCached fuel ctx depth false a' ub c4a
                | none =>
                  let hpA := hHeadIsProj a'
                  let hpB := hHeadIsProj b'
                  if !hpA && !hpB then
                    defeqStuckCached fuel ctx depth a' b' c4
                  else
                    let projPairRes : CacheBoolRes md :=
                      if hpA && hpB then
                        let spA := hCollectAppSpineRev a'
                        let spB := hCollectAppSpineRev b'
                        match spA.fn, spB.fn with
                        | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                          if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                              Nat.beq spA.argsRev.length spB.argsRev.length then
                            match defeqCached fuel ctx depth true e₁ e₂ c4 with
                            | .err => .err
                            | .ok false c5 => .ok false c5
                            | .ok true c5 =>
                              match spA.argsRev with
                              | [] => .ok true c5
                              | _ :: _ =>
                                defEqListCached fuel ctx depth spA.argsRev spB.argsRev c5
                          else .ok false c4
                        | _, _ => .ok false c4
                      else .ok false c4
                    match projPairRes with
                    | .err => .err
                    | .ok true c5 => .ok true c5
                    | .ok false c5 =>
                      let fullA : CacheRes md :=
                        if hpA then whnfCoreCached fuel ctx false depth a' c5 else .ok a' c5
                      match fullA with
                      | .err => .err
                      | .ok a₂ c6 =>
                        let fullB : CacheRes md :=
                          if hpB then whnfCoreCached fuel ctx false depth b' c6 else .ok b' c6
                        match fullB with
                        | .err => .err
                        | .ok b₂ c7 =>
                          if hexprEqFO a₂ a' && hexprEqFO b₂ b' then
                            defeqStuckCached fuel ctx depth a' b' c7
                          else defeqCoreCached fuel ctx depth true a₂ b₂ c7) := rfl

private theorem step_defeqCoreCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d pi a' b' c res c',
      a'.Wf → b'.Wf → a'.toExpr.constsResolve env = true → b'.toExpr.constsResolve env = true →
      c.Ok env → defeqCoreCached (fuel + 1) ctx d pi a' b' c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a'.toExpr b'.toExpr) := by
  intro d pi a' b' c res c' haW hbW haC hbC hc h
  rw [defeqCoreCached_succ] at h
  have hSC := StoreClosed.of_envWF hwf
  by_cases heq : hexprEqFO a' b' = true
  · rw [ite_eq_left heq] at h; cases h
    have hab : a'.toExpr = b'.toExpr := congrArg HExpr.toExpr (HExpr.Wf.eq_of_hexprEqFO haW hbW heq)
    exact ⟨hc, fun _ => by rw [hab]; exact .refl⟩
  · rw [ite_eq_right heq] at h
    by_cases hlt : Nat.blt (HExpr.clampDepthPair d a' b') d = true
    · rw [ite_eq_left hlt] at h
      obtain ⟨hc', hde⟩ := ih.defeqCore (HExpr.clampDepthPair d a' b') pi a' b' c res c' haW hbW haC hbC hc h
      obtain ⟨hkLe, hkVal⟩ := clampDepthPair_lt_spec haW hbW hlt
      exact ⟨hc', fun hr => DefEq.lift_fvarBound hSC hkLe
        (by rw [hkVal]; exact Nat.le_max_left _ _)
        (by rw [hkVal]; exact Nat.le_max_right _ _)
        (hde hr)⟩
    · rw [ite_eq_right hlt] at h
      let piRes : ProofFastResult :=
        if pi && !hExprQuickPair a' b' then hProofFastPair ctx a' b' else .no
      rcases match_boolRes_eq h with ⟨_, h⟩ | ⟨c1, hprop, h⟩ | ⟨c1, hprop, h⟩
      · exact nomatch h
      · cases h
        by_cases hy : proofFastIsYesFO piRes = true
        · rw [ite_eq_left hy] at hprop; cases hprop
          have hpy : hProofFastPair ctx a' b' = .yes := by
            by_cases hp : (pi && !hExprQuickPair a' b') = true
            · simp only [piRes, hp, ↓reduceIte] at hy
              cases hpf0 : hProofFastPair ctx a' b' <;> simp [hpf0, proofFastIsYesFO] at hy ⊢
            · simp only [piRes, hp, ↓reduceIte, proofFastIsYesFO] at hy
              exact nomatch hy
          obtain ⟨hpa, hpb⟩ := hProofFastPair_yes hfa hwf haC hbC hpy
          exact ⟨hc, fun _ => .proofFast hpa hpb⟩
        · rw [ite_eq_right hy] at hprop
          by_cases hn : proofFastIsNoFO piRes = true
          · rw [ite_eq_left hn] at hprop; exact nomatch hprop
          · rw [ite_eq_right hn] at hprop
            exact ih.propIrrel d a' b' c true c' haW hbW haC hbC hc hprop
      ·
          have hc1 : c1.Ok env := by
            by_cases hy : proofFastIsYesFO piRes = true
            · rw [ite_eq_left hy] at hprop; exact nomatch hprop
            · rw [ite_eq_right hy] at hprop
              by_cases hn : proofFastIsNoFO piRes = true
              · rw [ite_eq_left hn] at hprop; cases hprop; exact hc
              · rw [ite_eq_right hn] at hprop
                exact (ih.propIrrel d a' b' c false c1 haW hbW haC hbC hc hprop).1
          rcases match_optRes_eq h with ⟨_, h⟩ | ⟨a₂, c2, hredL, h⟩ | ⟨c2, hredL, h⟩
          · exact nomatch h
          · have ⟨hc2, ha2W, ha2C, hredA⟩ : c2.Ok env ∧ a₂.Wf ∧ a₂.toExpr.constsResolve env = true ∧
                Red env d a'.toExpr a₂.toExpr := by
              by_cases hnr : (hIsNatRedCandidate a' && Nat.beq (HExpr.fvarBound a') 0) = true
              · rw [ite_eq_left hnr] at hredL
                have ha0 : fvarBoundDeep a'.toExpr ≤ 0 := by
                  have h0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true .. |>.mp hnr).2
                  rw [← haW.fvarBound_eq, h0]; exact Nat.le_refl 0
                obtain ⟨hc2, hopt⟩ := ih.reduceNat 0 a' c1 (some a₂) c2 haW haC hc1 hredL
                obtain ⟨ha2W, ha2C, ha2Fv, hred0⟩ := hopt a₂ rfl
                exact ⟨hc2, ha2W, ha2C, Red.lift_fvarBound hSC (Nat.zero_le d) ha0 (ha2Fv ha0) hred0⟩
              · rw [ite_eq_right hnr] at hredL; exact nomatch hredL
            by_cases hlit : hExprIsLit a₂ = true
            · rw [ite_eq_left hlit] at h
              obtain ⟨hc', hde⟩ := ih.defeqCore d true a₂ b' c2 res c' ha2W hbW ha2C hbC hc2 h
              exact ⟨hc', fun hr => .redL hredA (hde hr)⟩
            · rw [ite_eq_right hlit] at h
              cases hwc : whnfCoreCached fuel ctx true d a₂ c2 with
              | err => simp only [hwc] at h; exact nomatch h
              | ok a₂' c3 =>
                simp only [hwc] at h
                obtain ⟨ha2'W, ha2'C, _, hredA2, hc3⟩ := ih.whnfCore true d a₂ c2 a₂' c3 ha2W ha2C hc2 hwc
                obtain ⟨hc', hde⟩ := ih.defeqCore d true a₂' b' c3 res c' ha2'W hbW ha2'C hbC hc3 h
                exact ⟨hc', fun hr => .redL (.trans hredA hredA2) (hde hr)⟩
          · have hc2 : c2.Ok env := by
              by_cases hnr : (hIsNatRedCandidate a' && Nat.beq (HExpr.fvarBound a') 0) = true
              · rw [ite_eq_left hnr] at hredL
                exact (ih.reduceNat 0 a' c1 none c2 haW haC hc1 hredL).1
              · rw [ite_eq_right hnr] at hredL; cases hredL; exact hc1
            rcases match_optRes_eq h with ⟨_, h⟩ | ⟨b₂, c3, hredR, h⟩ | ⟨c3, hredR, h⟩
            · exact nomatch h
            · have ⟨hc3, hb2W, hb2C, hredB⟩ : c3.Ok env ∧ b₂.Wf ∧ b₂.toExpr.constsResolve env = true ∧
                  Red env d b'.toExpr b₂.toExpr := by
                by_cases hnr : (hIsNatRedCandidate b' && Nat.beq (HExpr.fvarBound b') 0) = true
                · rw [ite_eq_left hnr] at hredR
                  have hb0 : fvarBoundDeep b'.toExpr ≤ 0 := by
                    have h0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true .. |>.mp hnr).2
                    rw [← hbW.fvarBound_eq, h0]; exact Nat.le_refl 0
                  obtain ⟨hc3, hopt⟩ := ih.reduceNat 0 b' c2 (some b₂) c3 hbW hbC hc2 hredR
                  obtain ⟨hb2W, hb2C, hb2Fv, hred0⟩ := hopt b₂ rfl
                  exact ⟨hc3, hb2W, hb2C, Red.lift_fvarBound hSC (Nat.zero_le d) hb0 (hb2Fv hb0) hred0⟩
                · rw [ite_eq_right hnr] at hredR; exact nomatch hredR
              by_cases hlit : hExprIsLit b₂ = true
              · rw [ite_eq_left hlit] at h
                obtain ⟨hc', hde⟩ := ih.defeqCore d true a' b₂ c3 res c' haW hb2W haC hb2C hc3 h
                exact ⟨hc', fun hr => .redR hredB (hde hr)⟩
              · rw [ite_eq_right hlit] at h
                cases hwc : whnfCoreCached fuel ctx true d b₂ c3 with
                | err => simp only [hwc] at h; exact nomatch h
                | ok b₂' c4 =>
                  simp only [hwc] at h
                  obtain ⟨hb2'W, hb2'C, _, hredB2, hc4⟩ := ih.whnfCore true d b₂ c3 b₂' c4 hb2W hb2C hc3 hwc
                  obtain ⟨hc', hde⟩ := ih.defeqCore d true a' b₂' c4 res c' haW hb2'W haC hb2'C hc4 h
                  exact ⟨hc', fun hr => .redR (.trans hredB hredB2) (hde hr)⟩
            · have hc3 : c3.Ok env := by
                by_cases hnr : (hIsNatRedCandidate b' && Nat.beq (HExpr.fvarBound b') 0) = true
                · rw [ite_eq_left hnr] at hredR
                  exact (ih.reduceNat 0 b' c2 none c3 hbW hbC hc2 hredR).1
                · rw [ite_eq_right hnr] at hredR; cases hredR; exact hc2
              rcases match_boolRes_eq h with ⟨_, h⟩ | ⟨c4, hoff, h⟩ | ⟨c4, hoff, h⟩
              · exact nomatch h
              · cases h
                have hm := hMatchNatOffsetPair_spec (d := d) hfa haW hbW haC hbC
                cases hmo : hMatchNatOffsetPair a' b' with
                | none => simp only [hmo] at hoff; exact nomatch hoff
                | eq ba bb needsAdd =>
                  simp only [hmo] at hoff hm
                  by_cases hcond : (ctx.hasNat && (!needsAdd || hNatAddTyOk ctx)) = true
                  · rw [ite_eq_left hcond] at hoff
                    obtain ⟨hnat, hadd⟩ := (Bool.and_eq_true ..).mp hcond
                    obtain ⟨hbaW, hbbW, hbaC, hbbC, hto⟩ := hm hnat hadd
                    obtain ⟨hc4, hdeS⟩ := ih.defeq d true ba bb c3 true c' hbaW hbbW hbaC hbbC hc3 hoff
                    exact ⟨hc4, fun _ => hto (hdeS rfl)⟩
                  · rw [ite_eq_right hcond] at hoff; exact nomatch hoff
                | zeroL ba =>
                  simp only [hmo] at hoff hm
                  by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                  · rw [ite_eq_left hcond] at hoff
                    obtain ⟨hnat, hadd⟩ := (Bool.and_eq_true ..).mp hcond
                    obtain ⟨hbaW, hbaC, hred⟩ := hm hnat hadd
                    obtain ⟨hc4, hdeS⟩ := ih.defeq d true ba b' c3 true c' hbaW hbW hbaC hbC hc3 hoff
                    exact ⟨hc4, fun _ => .redL hred (hdeS rfl)⟩
                  · rw [ite_eq_right hcond] at hoff; exact nomatch hoff
                | zeroR bb =>
                  simp only [hmo] at hoff hm
                  by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                  · rw [ite_eq_left hcond] at hoff
                    obtain ⟨hnat, hadd⟩ := (Bool.and_eq_true ..).mp hcond
                    obtain ⟨hbbW, hbbC, hred⟩ := hm hnat hadd
                    obtain ⟨hc4, hdeS⟩ := ih.defeq d true a' bb c3 true c' haW hbbW haC hbbC hc3 hoff
                    exact ⟨hc4, fun _ => .redR hred (hdeS rfl)⟩
                  · rw [ite_eq_right hcond] at hoff; exact nomatch hoff
              · have hc4 : c4.Ok env := by
                  have hm := hMatchNatOffsetPair_spec (d := d) hfa haW hbW haC hbC
                  cases hmo : hMatchNatOffsetPair a' b' with
                  | none => simp only [hmo] at hoff; cases hoff; exact hc3
                  | eq ba bb needsAdd =>
                    simp only [hmo] at hoff hm
                    by_cases hcond : (ctx.hasNat && (!needsAdd || hNatAddTyOk ctx)) = true
                    · rw [ite_eq_left hcond] at hoff
                      obtain ⟨hnat, hadd⟩ := (Bool.and_eq_true ..).mp hcond
                      obtain ⟨hbaW, hbbW, hbaC, hbbC, _⟩ := hm hnat hadd
                      exact (ih.defeq d true ba bb c3 false c4 hbaW hbbW hbaC hbbC hc3 hoff).1
                    · rw [ite_eq_right hcond] at hoff; cases hoff; exact hc3
                  | zeroL ba =>
                    simp only [hmo] at hoff hm
                    by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                    · rw [ite_eq_left hcond] at hoff
                      obtain ⟨hnat, hadd⟩ := (Bool.and_eq_true ..).mp hcond
                      obtain ⟨hbaW, hbaC, _⟩ := hm hnat hadd
                      exact (ih.defeq d true ba b' c3 false c4 hbaW hbW hbaC hbC hc3 hoff).1
                    · rw [ite_eq_right hcond] at hoff; cases hoff; exact hc3
                  | zeroR bb =>
                    simp only [hmo] at hoff hm
                    by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                    · rw [ite_eq_left hcond] at hoff
                      obtain ⟨hnat, hadd⟩ := (Bool.and_eq_true ..).mp hcond
                      obtain ⟨hbbW, hbbC, _⟩ := hm hnat hadd
                      exact (ih.defeq d true a' bb c3 false c4 haW hbbW haC hbbC hc3 hoff).1
                    · rw [ite_eq_right hcond] at hoff; cases hoff; exact hc3
                have hunfL : ∀ {infoA ua} {c0 c4a : CheckCache md},
                    c0.Ok env → hUnfoldInfo ctx a' = some infoA →
                    hApplyUnfoldInfo infoA a' c0 = (ua, c4a) →
                    (if hExprNeedsWhnfCore ua then
                      match whnfCoreCached fuel ctx true d ua c4a with
                      | .err => .err
                      | .ok a₂' c5 => defeqCoreCached fuel ctx d false a₂' b' c5
                    else defeqCoreCached fuel ctx d false ua b' c4a) = .ok res c' →
                    c'.Ok env ∧ (res = true → DefEq env d a'.toExpr b'.toExpr) := by
                  intro infoA ua c0 c4a hc0 huA hpA hstep
                  obtain ⟨huaW, huaC, hredA, _, hc0a⟩ := hApplyUnfoldInfo_spec hfa hwf haW haC hc0 huA
                  rw [hpA] at huaW huaC hredA hc0a
                  by_cases hnw : hExprNeedsWhnfCore ua = true
                  · rw [ite_eq_left hnw] at hstep
                    rcases match_cacheRes_eq hstep with ⟨_, hstep⟩ | ⟨a₂', c5, hwc, hL⟩
                    · exact nomatch hstep
                    · obtain ⟨ha2'W, ha2'C, _, hredA2, hc5⟩ := ih.whnfCore true d ua c4a a₂' c5 huaW huaC hc0a hwc
                      obtain ⟨hc', hde⟩ := ih.defeqCore d false a₂' b' c5 res c' ha2'W hbW ha2'C hbC hc5 hL
                      exact ⟨hc', fun hr => .redL (.trans (hredA d) hredA2) (hde hr)⟩
                  · rw [ite_eq_right hnw] at hstep
                    obtain ⟨hc', hde⟩ := ih.defeqCore d false ua b' c4a res c' huaW hbW huaC hbC hc0a hstep
                    exact ⟨hc', fun hr => .redL (hredA d) (hde hr)⟩
                have hunfR : ∀ {infoB ub} {c0 c4a : CheckCache md},
                    c0.Ok env → hUnfoldInfo ctx b' = some infoB →
                    hApplyUnfoldInfo infoB b' c0 = (ub, c4a) →
                    (if hExprNeedsWhnfCore ub then
                      match whnfCoreCached fuel ctx true d ub c4a with
                      | .err => .err
                      | .ok b₂' c5 => defeqCoreCached fuel ctx d false a' b₂' c5
                    else defeqCoreCached fuel ctx d false a' ub c4a) = .ok res c' →
                    c'.Ok env ∧ (res = true → DefEq env d a'.toExpr b'.toExpr) := by
                  intro infoB ub c0 c4a hc0 huB hpB hstep
                  obtain ⟨hubW, hubC, hredB, _, hc0a⟩ := hApplyUnfoldInfo_spec hfa hwf hbW hbC hc0 huB
                  rw [hpB] at hubW hubC hredB hc0a
                  by_cases hnw : hExprNeedsWhnfCore ub = true
                  · rw [ite_eq_left hnw] at hstep
                    rcases match_cacheRes_eq hstep with ⟨_, hstep⟩ | ⟨b₂', c5, hwc, hR⟩
                    · exact nomatch hstep
                    · obtain ⟨hb2'W, hb2'C, _, hredB2, hc5⟩ := ih.whnfCore true d ub c4a b₂' c5 hubW hubC hc0a hwc
                      obtain ⟨hc', hde⟩ := ih.defeqCore d false a' b₂' c5 res c' haW hb2'W haC hb2'C hc5 hR
                      exact ⟨hc', fun hr => .redR (.trans (hredB d) hredB2) (hde hr)⟩
                  · rw [ite_eq_right hnw] at hstep
                    obtain ⟨hc', hde⟩ := ih.defeqCore d false a' ub c4a res c' haW hubW haC hubC hc0a hstep
                    exact ⟨hc', fun hr => .redR (hredB d) (hde hr)⟩
                have hunfBoth : ∀ {infoA infoB ua ub} {c0 c4a c4b : CheckCache md},
                    c0.Ok env → hUnfoldInfo ctx a' = some infoA → hUnfoldInfo ctx b' = some infoB →
                    hApplyUnfoldInfo infoA a' c0 = (ua, c4a) →
                    hApplyUnfoldInfo infoB b' c4a = (ub, c4b) →
                    defeqCached fuel ctx d false ua ub c4b = .ok res c' →
                    c'.Ok env ∧ (res = true → DefEq env d a'.toExpr b'.toExpr) := by
                  intro infoA infoB ua ub c0 c4a c4b hc0 huA huB hpA hpB hB
                  obtain ⟨huaW, huaC, hredA, _, hc0a⟩ := hApplyUnfoldInfo_spec hfa hwf haW haC hc0 huA
                  rw [hpA] at huaW huaC hredA hc0a
                  obtain ⟨hubW, hubC, hredB, _, hc0b⟩ := hApplyUnfoldInfo_spec hfa hwf hbW hbC hc0a huB
                  rw [hpB] at hubW hubC hredB hc0b
                  obtain ⟨hc', hde⟩ := ih.defeq d false ua ub c4b res c' huaW hubW huaC hubC hc0b hB
                  exact ⟨hc', fun hr => .redL (hredA d) (.redR (hredB d) (hde hr))⟩
                rcases match_option_eq h with ⟨infoA, huA, h⟩ | ⟨huA, h⟩
                · rcases match_option_eq h with ⟨infoB, huB, h⟩ | ⟨huB, h⟩
                  · by_cases hlt1 : reducibilityHintLtFO infoB.hint infoA.hint = true
                    · rw [ite_eq_left hlt1] at h
                      generalize hpA : hApplyUnfoldInfo infoA a' c4 = pA at h
                      cases pA with | mk ua c4a => exact hunfL hc4 huA hpA h
                    · rw [ite_eq_right hlt1] at h
                      by_cases hlt2 : reducibilityHintLtFO infoA.hint infoB.hint = true
                      · rw [ite_eq_left hlt2] at h
                        generalize hpB : hApplyUnfoldInfo infoB b' c4 = pB at h
                        cases pB with | mk ub c4a => exact hunfR hc4 huB hpB h
                      · rw [ite_eq_right hlt2] at h
                        by_cases hsr : (reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                            keyEqArr infoA.key infoB.key) = true
                        · rw [ite_eq_left hsr] at h
                          rcases match_boolRes_eq h with ⟨_, h⟩ | ⟨c5, hsh, h⟩ | ⟨c5, hsh, h⟩
                          · exact nomatch h
                          · cases h
                            have hshm := hSameHeadMatch_spec (env := env) (d := d) haW hbW haC hbC
                            cases hm : hSameHeadMatch a' b' with
                            | none => simp only [hm] at hsh; exact nomatch hsh
                            | fvarEq _ _ => simp only [hm] at hsh; exact nomatch hsh
                            | constEq us us' as bs =>
                              simp only [hm] at hsh hshm
                              obtain ⟨has, hbs, hto⟩ := hshm
                              cases hlvl : isEquivLvlListCached fuel us us' c4 with
                              | err => simp only [hlvl] at hsh; exact nomatch hsh
                              | ok okL c4a =>
                                simp only [hlvl] at hsh
                                obtain ⟨hlvlS, hc4a⟩ := isEquivLvlListCached_sound hc4 hlvl
                                cases okL with
                                | false => exact nomatch hsh
                                | true =>
                                  obtain ⟨hc5, hdlS⟩ := ih.defEqList d as bs c4a true c' has hbs hc4a hsh
                                  exact ⟨hc5, fun _ => hto (hlvlS rfl) (hdlS rfl)⟩
                          · have hc5 : c5.Ok env := by
                              have hshm := hSameHeadMatch_spec (env := env) (d := d) haW hbW haC hbC
                              cases hm : hSameHeadMatch a' b' with
                              | none => simp only [hm] at hsh; cases hsh; exact hc4
                              | fvarEq _ _ => simp only [hm] at hsh; cases hsh; exact hc4
                              | constEq us us' as bs =>
                                simp only [hm] at hsh hshm
                                obtain ⟨has, hbs, _⟩ := hshm
                                cases hlvl : isEquivLvlListCached fuel us us' c4 with
                                | err => simp only [hlvl] at hsh; cases hsh; exact hc4
                                | ok okL c4a =>
                                  simp only [hlvl] at hsh
                                  obtain ⟨_, hc4a⟩ := isEquivLvlListCached_sound hc4 hlvl
                                  cases okL with
                                  | false => cases hsh; exact hc4a
                                  | true => exact (ih.defEqList d as bs c4a false c5 has hbs hc4a hsh).1
                            cases hpA : hApplyUnfoldInfo infoA a' c5 with
                            | mk ua c5a =>
                              have h1 : (let (ub, c5b) := hApplyUnfoldInfo infoB b' c5a
                                  defeqCached fuel ctx d false ua ub c5b) = .ok res c' := by
                                rw [hpA] at h; exact h
                              cases hpB : hApplyUnfoldInfo infoB b' c5a with
                              | mk ub c5b =>
                                have h2 : defeqCached fuel ctx d false ua ub c5b = .ok res c' := by
                                  rw [hpB] at h1; exact h1
                                exact hunfBoth hc5 huA huB hpA hpB h2
                        · rw [ite_eq_right hsr] at h
                          cases hpA : hApplyUnfoldInfo infoA a' c4 with
                          | mk ua c4a =>
                            have h1 : (let (ub, c4b) := hApplyUnfoldInfo infoB b' c4a
                                defeqCached fuel ctx d false ua ub c4b) = .ok res c' := by
                              rw [hpA] at h; exact h
                            cases hpB : hApplyUnfoldInfo infoB b' c4a with
                            | mk ub c4b =>
                              have h2 : defeqCached fuel ctx d false ua ub c4b = .ok res c' := by
                                rw [hpB] at h1; exact h1
                              exact hunfBoth hc4 huA huB hpA hpB h2
                  · by_cases hpb : hHeadIsProj b' = true
                    · rw [ite_eq_left hpb] at h
                      rcases match_cacheRes_eq h with ⟨_, h⟩ | ⟨b₂, c5, hwcB, h⟩
                      · exact nomatch h
                      · obtain ⟨hb2W, hb2C, _, hredB, hc5⟩ := ih.whnfCore false d b' c4 b₂ c5 hbW hbC hc4 hwcB
                        by_cases hchg : (!hexprEqFO b₂ b') = true
                        · rw [ite_eq_left hchg] at h
                          obtain ⟨hc', hde⟩ := ih.defeqCore d true a' b₂ c5 res c' haW hb2W haC hb2C hc5 h
                          exact ⟨hc', fun hr => .redR hredB (hde hr)⟩
                        · rw [ite_eq_right hchg] at h
                          generalize hpA : hApplyUnfoldInfo infoA a' c5 = pA at h
                          cases pA with | mk ua c5a => exact hunfL hc5 huA hpA h
                    · rw [ite_eq_right hpb] at h
                      generalize hpA : hApplyUnfoldInfo infoA a' c4 = pA at h
                      cases pA with | mk ua c4a => exact hunfL hc4 huA hpA h
                · rcases match_option_eq h with ⟨infoB, huB, h⟩ | ⟨huB, h⟩
                  · by_cases hpa : hHeadIsProj a' = true
                    · rw [ite_eq_left hpa] at h
                      rcases match_cacheRes_eq h with ⟨_, h⟩ | ⟨a₂, c5, hwcA, h⟩
                      · exact nomatch h
                      · obtain ⟨ha2W, ha2C, _, hredA, hc5⟩ := ih.whnfCore false d a' c4 a₂ c5 haW haC hc4 hwcA
                        by_cases hchg : (!hexprEqFO a₂ a') = true
                        · rw [ite_eq_left hchg] at h
                          obtain ⟨hc', hde⟩ := ih.defeqCore d true a₂ b' c5 res c' ha2W hbW ha2C hbC hc5 h
                          exact ⟨hc', fun hr => .redL hredA (hde hr)⟩
                        · rw [ite_eq_right hchg] at h
                          generalize hpB : hApplyUnfoldInfo infoB b' c5 = pB at h
                          cases pB with | mk ub c5a => exact hunfR hc5 huB hpB h
                    · rw [ite_eq_right hpa] at h
                      generalize hpB : hApplyUnfoldInfo infoB b' c4 = pB at h
                      cases pB with | mk ub c4a => exact hunfR hc4 huB hpB h
                  · by_cases hno : (!hHeadIsProj a' && !hHeadIsProj b') = true
                    · rw [ite_eq_left hno] at h
                      exact ih.defeqStuck d a' b' c4 res c' haW hbW haC hbC hc4 h
                    · rw [ite_eq_right hno] at h
                      rcases match_boolRes_eq h with ⟨_, h⟩ | ⟨c5, hpp, h⟩ | ⟨c5, hpp, h⟩
                      · exact nomatch h
                      · cases h
                        by_cases hboth : (hHeadIsProj a' && hHeadIsProj b') = true
                        · rw [ite_eq_left hboth] at hpp; dsimp only at hpp
                          obtain ⟨hspAFnW, hspAAW, hspAFnE, hspAAE⟩ := hCollectAppSpineRev_spec haW
                          obtain ⟨hspBFnW, hspBAW, hspBFnE, hspBAE⟩ := hCollectAppSpineRev_spec hbW
                          have hfnAC : (hCollectAppSpineRev a').fn.toExpr.constsResolve env = true :=
                            hspAFnE ▸ constsResolve_getAppFn haC
                          have hfnBC : (hCollectAppSpineRev b').fn.toExpr.constsResolve env = true :=
                            hspBFnE ▸ constsResolve_getAppFn hbC
                          cases hfnA : (hCollectAppSpineRev a').fn with
                          | proj _ _ s₁ i₁ e₁ =>
                            rw [hfnA] at hpp hspAFnW hspAFnE hfnAC
                            cases hfnB : (hCollectAppSpineRev b').fn with
                            | proj _ _ s₂ i₂ e₂ =>
                              rw [hfnB] at hpp hspBFnW hspBFnE hfnBC
                              dsimp only at hpp
                              by_cases hcond : (keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                  Nat.beq (hCollectAppSpineRev a').argsRev.length
                                    (hCollectAppSpineRev b').argsRev.length) = true
                              · rw [ite_eq_left hcond] at hpp
                                simp only [Bool.and_eq_true] at hcond
                                have hs : s₁ = s₂ := keyEqArr_sound hcond.1.1; subst hs
                                have hi : i₁ = i₂ := Nat.eq_of_beq_eq_true hcond.1.2; subst hi
                                have hlen : (hCollectAppSpineRev a').argsRev.length =
                                    (hCollectAppSpineRev b').argsRev.length := Nat.eq_of_beq_eq_true hcond.2
                                have he1C : e₁.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hfnAC).2
                                have he2C : e₂.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hfnBC).2
                                cases hde1 : defeqCached fuel ctx d true e₁ e₂ c4 with
                                | err => simp only [hde1] at hpp; exact nomatch hpp
                                | ok ok1 c5a =>
                                  simp only [hde1] at hpp
                                  cases ok1 with
                                  | false => exact nomatch hpp
                                  | true =>
                                    dsimp only at hpp
                                    obtain ⟨hc5a, hde1S⟩ := ih.defeq d true e₁ e₂ c4 true c5a
                                      hspAFnW.inv_proj hspBFnW.inv_proj he1C he2C hc4 hde1
                                    have hfnDe : DefEq env d a'.toExpr.getAppFn b'.toExpr.getAppFn := by
                                      rw [← hspAFnE, ← hspBFnE]; exact .proj (hde1S rfl)
                                    cases hargsA : (hCollectAppSpineRev a').argsRev with
                                    | nil =>
                                      rw [hargsA] at hpp hlen hspAAE; dsimp only at hpp
                                      cases hpp
                                      have hargsB : (hCollectAppSpineRev b').argsRev = [] :=
                                        List.eq_nil_of_length_eq_zero hlen.symm
                                      rw [hargsB] at hspBAE
                                      have hgaA : a'.toExpr.getAppArgs = [] := by
                                        have := congrArg List.reverse hspAAE; simpa using this.symm
                                      have hgaB : b'.toExpr.getAppArgs = [] := by
                                        have := congrArg List.reverse hspBAE; simpa using this.symm
                                      exact ⟨hc5a, fun _ => .spine hfnDe (by rw [hgaA, hgaB]; exact .nil)⟩
                                    | cons _ _ =>
                                      rw [hargsA] at hpp; dsimp only at hpp
                                      have hAWC : ∀ x ∈ (hCollectAppSpineRev a').argsRev,
                                          x.Wf ∧ x.toExpr.constsResolve env = true := fun x hx =>
                                        ⟨hspAAW x hx, constsResolve_getAppArgs haC x.toExpr
                                          (List.mem_reverse.mp (hspAAE ▸ List.mem_map_of_mem hx))⟩
                                      have hBWC : ∀ x ∈ (hCollectAppSpineRev b').argsRev,
                                          x.Wf ∧ x.toExpr.constsResolve env = true := fun x hx =>
                                        ⟨hspBAW x hx, constsResolve_getAppArgs hbC x.toExpr
                                          (List.mem_reverse.mp (hspBAE ▸ List.mem_map_of_mem hx))⟩
                                      rw [← hargsA] at hpp
                                      obtain ⟨hc', hdlS⟩ := ih.defEqList d _ _ c5a true c' hAWC hBWC hc5a hpp
                                      have hdl := DefEqList_reverse (hdlS rfl)
                                      rw [hspAAE, hspBAE, List.reverse_reverse, List.reverse_reverse] at hdl
                                      exact ⟨hc', fun _ => .spine hfnDe hdl⟩
                              · rw [ite_eq_right hcond] at hpp; exact nomatch hpp
                            | _ => rw [hfnB] at hpp; exact nomatch hpp
                          | _ => rw [hfnA] at hpp; exact nomatch hpp
                        · rw [ite_eq_right hboth] at hpp; exact nomatch hpp
                      · have hc5 : c5.Ok env := by
                          by_cases hboth : (hHeadIsProj a' && hHeadIsProj b') = true
                          · rw [ite_eq_left hboth] at hpp; dsimp only at hpp
                            obtain ⟨hspAFnW, hspAAW, hspAFnE, hspAAE⟩ := hCollectAppSpineRev_spec haW
                            obtain ⟨hspBFnW, hspBAW, hspBFnE, hspBAE⟩ := hCollectAppSpineRev_spec hbW
                            have hfnAC : (hCollectAppSpineRev a').fn.toExpr.constsResolve env = true :=
                              hspAFnE ▸ constsResolve_getAppFn haC
                            have hfnBC : (hCollectAppSpineRev b').fn.toExpr.constsResolve env = true :=
                              hspBFnE ▸ constsResolve_getAppFn hbC
                            cases hfnA : (hCollectAppSpineRev a').fn with
                            | proj _ _ s₁ i₁ e₁ =>
                              rw [hfnA] at hpp hspAFnW hspAFnE hfnAC
                              cases hfnB : (hCollectAppSpineRev b').fn with
                              | proj _ _ s₂ i₂ e₂ =>
                                rw [hfnB] at hpp hspBFnW hspBFnE hfnBC
                                dsimp only at hpp
                                by_cases hcond : (keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                    Nat.beq (hCollectAppSpineRev a').argsRev.length
                                      (hCollectAppSpineRev b').argsRev.length) = true
                                · rw [ite_eq_left hcond] at hpp
                                  have he1C : e₁.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hfnAC).2
                                  have he2C : e₂.toExpr.constsResolve env = true := (Bool.and_eq_true .. |>.mp hfnBC).2
                                  cases hde1 : defeqCached fuel ctx d true e₁ e₂ c4 with
                                  | err => simp only [hde1] at hpp; exact nomatch hpp
                                  | ok ok1 c5a =>
                                    simp only [hde1] at hpp
                                    cases ok1 with
                                    | false =>
                                      dsimp only at hpp; cases hpp
                                      exact (ih.defeq d true e₁ e₂ c4 false c5
                                        hspAFnW.inv_proj hspBFnW.inv_proj he1C he2C hc4 hde1).1
                                    | true =>
                                      dsimp only at hpp
                                      have hc5a := (ih.defeq d true e₁ e₂ c4 true c5a
                                        hspAFnW.inv_proj hspBFnW.inv_proj he1C he2C hc4 hde1).1
                                      cases hargsA : (hCollectAppSpineRev a').argsRev with
                                      | nil => rw [hargsA] at hpp; exact nomatch hpp
                                      | cons _ _ =>
                                        rw [hargsA] at hpp; dsimp only at hpp
                                        have hAWC : ∀ x ∈ (hCollectAppSpineRev a').argsRev,
                                            x.Wf ∧ x.toExpr.constsResolve env = true := fun x hx =>
                                          ⟨hspAAW x hx, constsResolve_getAppArgs haC x.toExpr
                                            (List.mem_reverse.mp (hspAAE ▸ List.mem_map_of_mem hx))⟩
                                        have hBWC : ∀ x ∈ (hCollectAppSpineRev b').argsRev,
                                            x.Wf ∧ x.toExpr.constsResolve env = true := fun x hx =>
                                          ⟨hspBAW x hx, constsResolve_getAppArgs hbC x.toExpr
                                            (List.mem_reverse.mp (hspBAE ▸ List.mem_map_of_mem hx))⟩
                                        rw [← hargsA] at hpp
                                        exact (ih.defEqList d _ _ c5a false c5 hAWC hBWC hc5a hpp).1
                                · rw [ite_eq_right hcond] at hpp; cases hpp; exact hc4
                              | _ => rw [hfnB] at hpp; cases hpp; exact hc4
                            | _ => rw [hfnA] at hpp; cases hpp; exact hc4
                          · rw [ite_eq_right hboth] at hpp; cases hpp; exact hc4
                        rcases match_cacheRes_eq h with ⟨_, h⟩ | ⟨a₂, c6, hfullA, h⟩
                        · exact nomatch h
                        · have ⟨ha2W, ha2C, hredA, hc6⟩ : a₂.Wf ∧ a₂.toExpr.constsResolve env = true ∧
                              Red env d a'.toExpr a₂.toExpr ∧ c6.Ok env := by
                            by_cases hpa : hHeadIsProj a' = true
                            · rw [ite_eq_left hpa] at hfullA
                              obtain ⟨hw, hcr, _, hr, hc6⟩ := ih.whnfCore false d a' c5 a₂ c6 haW haC hc5 hfullA
                              exact ⟨hw, hcr, hr, hc6⟩
                            · rw [ite_eq_right hpa] at hfullA; cases hfullA; exact ⟨haW, haC, .refl, hc5⟩
                          rcases match_cacheRes_eq h with ⟨_, h⟩ | ⟨b₂, c7, hfullB, h⟩
                          · exact nomatch h
                          · have ⟨hb2W, hb2C, hredB, hc7⟩ : b₂.Wf ∧ b₂.toExpr.constsResolve env = true ∧
                                Red env d b'.toExpr b₂.toExpr ∧ c7.Ok env := by
                              by_cases hpb : hHeadIsProj b' = true
                              · rw [ite_eq_left hpb] at hfullB
                                obtain ⟨hw, hcr, _, hr, hc7⟩ := ih.whnfCore false d b' c6 b₂ c7 hbW hbC hc6 hfullB
                                exact ⟨hw, hcr, hr, hc7⟩
                              · rw [ite_eq_right hpb] at hfullB; cases hfullB; exact ⟨hbW, hbC, .refl, hc6⟩
                            by_cases hsame : (hexprEqFO a₂ a' && hexprEqFO b₂ b') = true
                            · rw [ite_eq_left hsame] at h
                              exact ih.defeqStuck d a' b' c7 res c' haW hbW haC hbC hc7 h
                            · rw [ite_eq_right hsame] at h
                              obtain ⟨hc', hde⟩ := ih.defeqCore d true a₂ b₂ c7 res c' ha2W hb2W ha2C hb2C hc7 h
                              exact ⟨hc', fun hr => .redL hredA (.redR hredB (hde hr))⟩

private theorem match_boolRes_ok_eq {md : Mode} {x : CacheBoolRes md}
    {fErr : CacheBoolRes md} {fOk : Bool → CheckCache md → CacheBoolRes md} {y : CacheBoolRes md}
    (h : (match x with | .err => fErr | .ok b c => fOk b c) = y) :
    (x = .err ∧ fErr = y) ∨ (∃ b c, x = .ok b c ∧ fOk b c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok b c => exact Or.inr ⟨b, c, rfl, h⟩

private theorem step_defeqCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d pi a b c res c',
      a.Wf → b.Wf → a.toExpr.constsResolve env = true → b.toExpr.constsResolve env = true →
      c.Ok env → defeqCached (fuel + 1) ctx d pi a b c = .ok res c' →
      c'.Ok env ∧ (res = true → DefEq env d a.toExpr b.toExpr) := by
  intro d pi a b c res c' haW hbW haC hbC hc h
  unfold defeqCached at h
  dsimp only at h
  have hSC := StoreClosed.of_envWF hwf
  by_cases heq : hexprEqFO a b = true
  · rw [ite_eq_left heq] at h; cases h
    have hab : a.toExpr = b.toExpr := congrArg HExpr.toExpr (HExpr.Wf.eq_of_hexprEqFO haW hbW heq)
    exact ⟨hc, fun _ => by rw [hab]; exact .refl⟩
  · rw [ite_eq_right heq] at h
    have hkEq : natMaxFO a.fvarBound b.fvarBound = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
      rw [natMaxFO_eq, haW.fvarBound_eq, hbW.fvarBound_eq]
    by_cases hhit2 : ((if Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true then c.defeqC.getRaw a b else 0) == (2 : UInt8)) = true
    · rw [ite_eq_left hhit2] at h; cases h
      refine ⟨hc, fun _ => ?_⟩
      by_cases hin : Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true
      · rw [ite_eq_left hin] at hhit2
        have hraw : c.defeqC.getRaw a b = (2 : UInt8) := beq_iff_eq.mp hhit2
        have hdeK := DefEqCache.getRaw_sound hc.defeqOk haW hbW hraw
        have hle : max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) ≤ d := by
          rw [← hkEq]; exact Nat.le_of_ble_eq_true hin
        exact DefEq.lift_fvarBound hSC hle (Nat.le_max_left _ _) (Nat.le_max_right _ _) hdeK
      · rw [ite_eq_right hin] at hhit2; exact nomatch hhit2
    · rw [ite_eq_right hhit2] at h
      by_cases hhit1 : (pi && ((if Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true then c.defeqC.getRaw a b else 0) == (1 : UInt8))) = true
      · rw [ite_eq_left hhit1] at h; cases h; exact ⟨hc, fun hr => nomatch hr⟩
      · rw [ite_eq_right hhit1] at h
        by_cases hpfYes : proofFastIsYesFO (if pi && !hExprQuickPair a b then hProofFastPair ctx a b else .slow) = true
        · rw [ite_eq_left hpfYes] at h; cases h
          have hpy : hProofFastPair ctx a b = .yes := by
            by_cases hq : (pi && !hExprQuickPair a b) = true
            · rw [ite_eq_left hq] at hpfYes
              cases hp : hProofFastPair ctx a b <;> simp [hp, proofFastIsYesFO] at hpfYes ⊢
            · rw [ite_eq_right hq] at hpfYes; exact nomatch hpfYes
          obtain ⟨hpa, hpb⟩ := hProofFastPair_yes hfa hwf haC hbC hpy
          refine ⟨?_, fun _ => .proofFast hpa hpb⟩
          by_cases hin : Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true
          · rw [ite_eq_left hin]
            exact hc.setDefeq haW hbW (fun _ => .proofFast hpa hpb)
          · rw [ite_eq_right hin]; exact hc
        · rw [ite_eq_right hpfYes] at h
          rcases match_boolRes_ok_eq h with ⟨_, h⟩ | ⟨ok0, cEnd, hbody, hfin⟩
          · exact nomatch h
          · let effDepth := if Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true then natMaxFO a.fvarBound b.fvarBound else d
            let pi' : Bool := if proofFastIsNoFO (if pi && !hExprQuickPair a b then hProofFastPair ctx a b else .slow) then false else pi
            have hbodySpec : cEnd.Ok env ∧ (ok0 = true → DefEq env effDepth a.toExpr b.toExpr) := by
              cases hact : (if Nat.beq (if Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true then natMaxFO a.fvarBound b.fvarBound else d) 0 = true then hClassifyCtorPair ctx a b else .neither) with
              | diffCtor =>
                simp only [hact] at hbody; cases hbody; exact ⟨hc, fun hr => nomatch hr⟩
              | sameCtor =>
                simp only [hact] at hbody
                exact ih.defeqCore effDepth pi' a b c ok0 cEnd haW hbW haC hbC hc hbody
              | rightCtor cB =>
                simp only [hact] at hbody
                have heff0 : effDepth = 0 := by
                  by_cases h0 : Nat.beq effDepth 0 = true
                  · exact Nat.eq_of_beq_eq_true h0
                  · rw [ite_eq_right h0] at hact; exact nomatch hact
                cases hw : whnfCached fuel ctx 0 a c with
                | err => simp only [hw] at hbody; exact nomatch hbody
                | ok w c1 =>
                  simp only [hw] at hbody
                  obtain ⟨hwW, hwC, _, hredA, hc1⟩ := ih.whnf 0 a c w c1 haW haC hc hw
                  by_cases hwb : hexprEqFO w b = true
                  · rw [ite_eq_left hwb] at hbody; cases hbody
                    have hwbE : w.toExpr = b.toExpr := congrArg HExpr.toExpr (HExpr.Wf.eq_of_hexprEqFO hwW hbW hwb)
                    exact ⟨hc1, fun _ => by rw [heff0]; exact .redL hredA (by rw [hwbE]; exact .refl)⟩
                  · rw [ite_eq_right hwb] at hbody
                    cases hcl : hClosedCtorHead ctx w with
                    | none =>
                      simp only [hcl] at hbody
                      obtain ⟨hcEnd, hdeE⟩ := ih.defeqCore 0 pi' w b c1 ok0 cEnd hwW hbW hwC hbC hc1 hbody
                      exact ⟨hcEnd, fun ht => by rw [heff0]; exact .redL hredA (hdeE ht)⟩
                    | some cW =>
                      simp only [hcl] at hbody
                      by_cases hck : keyEqArr cW cB = true
                      · rw [ite_eq_left hck] at hbody
                        obtain ⟨hcEnd, hdeE⟩ := ih.defeqCore 0 pi' w b c1 ok0 cEnd hwW hbW hwC hbC hc1 hbody
                        exact ⟨hcEnd, fun ht => by rw [heff0]; exact .redL hredA (hdeE ht)⟩
                      · rw [ite_eq_right hck] at hbody; cases hbody; exact ⟨hc1, fun hr => nomatch hr⟩
              | leftCtor cA =>
                simp only [hact] at hbody
                have heff0 : effDepth = 0 := by
                  by_cases h0 : Nat.beq effDepth 0 = true
                  · exact Nat.eq_of_beq_eq_true h0
                  · rw [ite_eq_right h0] at hact; exact nomatch hact
                cases hw : whnfCached fuel ctx 0 b c with
                | err => simp only [hw] at hbody; exact nomatch hbody
                | ok w c1 =>
                  simp only [hw] at hbody
                  obtain ⟨hwW, hwC, _, hredB, hc1⟩ := ih.whnf 0 b c w c1 hbW hbC hc hw
                  by_cases haw : hexprEqFO a w = true
                  · rw [ite_eq_left haw] at hbody; cases hbody
                    have hawE : a.toExpr = w.toExpr := congrArg HExpr.toExpr (HExpr.Wf.eq_of_hexprEqFO haW hwW haw)
                    exact ⟨hc1, fun _ => by rw [heff0]; exact .redR hredB (by rw [hawE]; exact .refl)⟩
                  · rw [ite_eq_right haw] at hbody
                    cases hcl : hClosedCtorHead ctx w with
                    | none =>
                      simp only [hcl] at hbody
                      obtain ⟨hcEnd, hdeE⟩ := ih.defeqCore 0 pi' a w c1 ok0 cEnd haW hwW haC hwC hc1 hbody
                      exact ⟨hcEnd, fun ht => by rw [heff0]; exact .redR hredB (hdeE ht)⟩
                    | some cW =>
                      simp only [hcl] at hbody
                      by_cases hck : keyEqArr cA cW = true
                      · rw [ite_eq_left hck] at hbody
                        obtain ⟨hcEnd, hdeE⟩ := ih.defeqCore 0 pi' a w c1 ok0 cEnd haW hwW haC hwC hc1 hbody
                        exact ⟨hcEnd, fun ht => by rw [heff0]; exact .redR hredB (hdeE ht)⟩
                      · rw [ite_eq_right hck] at hbody; cases hbody; exact ⟨hc1, fun hr => nomatch hr⟩
              | neither =>
                simp only [hact] at hbody
                rcases match_cacheRes_eq hbody with ⟨_, hbody⟩ | ⟨a', c1, hstepA, hbody⟩
                · exact nomatch hbody
                · have ⟨ha'W, ha'C, hredA, hc1⟩ : a'.Wf ∧ a'.toExpr.constsResolve env = true ∧
                      Red env effDepth a.toExpr a'.toExpr ∧ c1.Ok env := by
                    by_cases hna : hExprNeedsWhnfCore a = true
                    · rw [ite_eq_left hna] at hstepA
                      obtain ⟨hw, hcr, _, hred, hc1⟩ := ih.whnfCore true effDepth a c a' c1 haW haC hc hstepA
                      exact ⟨hw, hcr, hred, hc1⟩
                    · rw [ite_eq_right hna] at hstepA; cases hstepA; exact ⟨haW, haC, .refl, hc⟩
                  rcases match_cacheRes_eq hbody with ⟨_, hbody⟩ | ⟨b', c2, hstepB, hbody⟩
                  · exact nomatch hbody
                  · have ⟨hb'W, hb'C, hredB, hc2⟩ : b'.Wf ∧ b'.toExpr.constsResolve env = true ∧
                        Red env effDepth b.toExpr b'.toExpr ∧ c2.Ok env := by
                      by_cases hnb : hExprNeedsWhnfCore b = true
                      · rw [ite_eq_left hnb] at hstepB
                        obtain ⟨hw, hcr, _, hred, hc2⟩ := ih.whnfCore true effDepth b c1 b' c2 hbW hbC hc1 hstepB
                        exact ⟨hw, hcr, hred, hc2⟩
                      · rw [ite_eq_right hnb] at hstepB; cases hstepB; exact ⟨hbW, hbC, .refl, hc1⟩
                    obtain ⟨hcEnd, hdeE⟩ := ih.defeqCore effDepth pi' a' b' c2 ok0 cEnd ha'W hb'W ha'C hb'C hc2 hbody
                    exact ⟨hcEnd, fun ht => .redL hredA (.redR hredB (hdeE ht))⟩
            obtain ⟨hcEnd, hdeE⟩ := hbodySpec
            have hdeD : ok0 = true → DefEq env d a.toExpr b.toExpr := fun ht => by
              by_cases hin : Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true
              · have heff : effDepth = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
                  simp only [effDepth, ite_eq_left hin, hkEq]
                have hle : max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) ≤ d := by
                  rw [← hkEq]; exact Nat.le_of_ble_eq_true hin
                exact DefEq.lift_fvarBound hSC hle (Nat.le_max_left _ _) (Nat.le_max_right _ _) (heff ▸ hdeE ht)
              · have heff : effDepth = d := by simp only [effDepth, ite_eq_right hin]
                exact heff ▸ hdeE ht
            by_cases hst : (Nat.ble (natMaxFO a.fvarBound b.fvarBound) d && (pi || ok0)) = true
            · rw [ite_eq_left hst] at hfin; cases hfin
              have hin : Nat.ble (natMaxFO a.fvarBound b.fvarBound) d = true := (Bool.and_eq_true .. |>.mp hst).1
              have heff : effDepth = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
                simp only [effDepth, ite_eq_left hin, hkEq]
              exact ⟨hcEnd.setDefeq haW hbW (fun ht => heff ▸ hdeE ht), hdeD⟩
            · rw [ite_eq_right hst] at hfin; cases hfin
              exact ⟨hcEnd, hdeD⟩

private theorem step_whnfBetaSpineCached (ih : CoreCachedSound env ctx fuel) :
    ∀ cheap d e subsRev args c out c',
      e.Wf → e.toExpr.constsResolve env = true →
      (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
      hAllBVarClosed subsRev = true → c.Ok env →
      whnfBetaSpineCached (fuel + 1) ctx cheap d e subsRev args c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      ((fvarBoundDeep e.toExpr ≤ d ∧ (∀ s ∈ subsRev, fvarBoundDeep s.toExpr ≤ d) ∧
        (∀ a ∈ args, fvarBoundDeep a.toExpr ≤ d)) → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d (Expr.mkAppN (e.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0)
        (args.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
  intro cheap d e subsRev args c out c' heW heC hsubs hargs hcl hc h
  unfold whnfBetaSpineCached at h
  have hsubsW : ∀ s ∈ subsRev, s.Wf := fun s hs => (hsubs s hs).1
  have hcl0 : ∀ s ∈ subsRev, s.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hsubsW).mp hcl
  have hsubsC : ∀ x ∈ subsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hsubs s hs).2
  cases args with
  | nil =>
    obtain ⟨he'W, he'E, hc0⟩ := CheckCache.instListClosedC_spec hc heW hsubsW hcl0 0
    have he'C : (c.instListClosedC e subsRev 0).val.toExpr.constsResolve env = true := by
      rw [he'E]; exact constsResolve_instantiateList _ e.toExpr 0 heC hsubsC
    have he'Fv : (fvarBoundDeep e.toExpr ≤ d ∧ ∀ s ∈ subsRev, fvarBoundDeep s.toExpr ≤ d) →
        fvarBoundDeep (c.instListClosedC e subsRev 0).val.toExpr ≤ d := fun ⟨hfve, hfvs⟩ => by
      rw [he'E]
      exact fvarBoundDeep_instantiateList_le _ e.toExpr 0 hfve
        (fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hfvs s hs)
    cases hlam : hExprAsLam? (c.instListClosedC e subsRev 0).val with
    | some _ =>
      simp only [hlam] at h; cases h
      refine ⟨he'W, he'C, fun ⟨hfve, hfvs, _⟩ => he'Fv ⟨hfve, hfvs⟩, ?_, hc0⟩
      simp only [List.map_nil, Expr.mkAppN, he'E]; exact .refl
    | none =>
      simp only [hlam] at h
      obtain ⟨hoW, hoC, hoFv, hred, hc'⟩ := ih.whnfCoreStep cheap d _ _ out c' he'W he'C hc0 h
      refine ⟨hoW, hoC, fun ⟨hfve, hfvs, _⟩ => hoFv (he'Fv ⟨hfve, hfvs⟩), ?_, hc'⟩
      simp only [List.map_nil, Expr.mkAppN]; rwa [he'E] at hred
  | cons arg rest =>
    have ha := hargs arg (List.mem_cons_self ..)
    have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    have hfallback : ∀ (c0 : CheckCache md), c0.Ok env →
        (let r0 := c0.instListClosedC e subsRev 0
         let r1 := r0.cache.mkAppNC r0.val (arg :: rest)
         CacheRes.ok r1.val r1.cache) = .ok out c' →
        out.Wf ∧ out.toExpr.constsResolve env = true ∧
        ((fvarBoundDeep e.toExpr ≤ d ∧ (∀ s ∈ subsRev, fvarBoundDeep s.toExpr ≤ d) ∧
          (∀ a ∈ arg :: rest, fvarBoundDeep a.toExpr ≤ d)) → fvarBoundDeep out.toExpr ≤ d) ∧
        Red env d (Expr.mkAppN (e.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0)
          ((arg :: rest).map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
      intro c0 hc0 hfb
      obtain ⟨he'W, he'E, hc1⟩ := CheckCache.instListClosedC_spec hc0 heW hsubsW hcl0 0
      obtain ⟨hapW, hapE, hc2⟩ := CheckCache.mkAppNC_spec hc1 he'W (fun x hx => (hargs x hx).1) (args := arg :: rest)
      cases hfb
      have he'C : (c0.instListClosedC e subsRev 0).val.toExpr.constsResolve env = true := by
        rw [he'E]; exact constsResolve_instantiateList _ e.toExpr 0 heC hsubsC
      have hapC : ((c0.instListClosedC e subsRev 0).cache.mkAppNC (c0.instListClosedC e subsRev 0).val (arg :: rest)).val.toExpr.constsResolve env = true := by
        rw [hapE]
        exact constsResolve_mkAppN _ _ he'C (fun x hx => by
          obtain ⟨a, ha0, rfl⟩ := List.mem_map.mp hx; exact (hargs a ha0).2)
      refine ⟨hapW, hapC, fun ⟨hfve, hfvs, hfva⟩ => ?_, ?_, hc2⟩
      · rw [hapE, he'E]
        exact fvarBoundDeep_mkAppN_le _ _
          (fvarBoundDeep_instantiateList_le _ e.toExpr 0 hfve
            (fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hfvs s hs))
          (fun x hx => by obtain ⟨a, ha0, rfl⟩ := List.mem_map.mp hx; exact hfva a ha0)
      · rw [hapE, he'E]; exact .refl
    cases hlam : hExprAsLam? e with
    | none =>
      simp only [hlam] at h
      obtain ⟨he'W, he'E, hc0⟩ := CheckCache.instListClosedC_spec hc heW hsubsW hcl0 0
      obtain ⟨hapW, hapE, hc1⟩ := CheckCache.mkAppNC_spec hc0 he'W (fun x hx => (hargs x hx).1) (args := arg :: rest)
      have he'C : (c.instListClosedC e subsRev 0).val.toExpr.constsResolve env = true := by
        rw [he'E]; exact constsResolve_instantiateList _ e.toExpr 0 heC hsubsC
      have hapC : ((c.instListClosedC e subsRev 0).cache.mkAppNC (c.instListClosedC e subsRev 0).val (arg :: rest)).val.toExpr.constsResolve env = true := by
        rw [hapE]
        exact constsResolve_mkAppN _ _ he'C (fun x hx => by
          obtain ⟨a, ha0, rfl⟩ := List.mem_map.mp hx; exact (hargs a ha0).2)
      obtain ⟨hoW, hoC, hoFv, hred, hc'⟩ := ih.whnfCoreStep cheap d _ _ out c' hapW hapC hc1 h
      refine ⟨hoW, hoC, fun ⟨hfve, hfvs, hfva⟩ => hoFv ?_, ?_, hc'⟩
      · rw [hapE, he'E]
        exact fvarBoundDeep_mkAppN_le _ _
          (fvarBoundDeep_instantiateList_le _ e.toExpr 0 hfve
            (fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hfvs s hs))
          (fun x hx => by obtain ⟨a, ha0, rfl⟩ := List.mem_map.mp hx; exact hfva a ha0)
      · rwa [hapE, he'E] at hred
    | some p =>
      simp only [hlam] at h
      obtain ⟨heEq, hsubW, hsubC⟩ := hExprAsLam?_eq_some hlam
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW heW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env heC
      by_cases hbb : Nat.beq arg.bvarBound 0 = true
      · simp only [hbb, ↓reduceIte] at h
        have hcl' : hAllBVarClosed (arg :: subsRev) = true := by
          simp only [hAllBVarClosed, hbb, hcl, Bool.and_self]
        have hsubs' : ∀ s ∈ arg :: subsRev, s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hm; exact ha; exact hsubs s hm
        have hfvStep : ∀ {hfve : fvarBoundDeep e.toExpr ≤ d}
            {hfvs : ∀ s ∈ subsRev, fvarBoundDeep s.toExpr ≤ d}
            {hfva : ∀ a ∈ arg :: rest, fvarBoundDeep a.toExpr ≤ d},
            fvarBoundDeep p.body.toExpr ≤ d ∧
            (∀ s ∈ arg :: subsRev, fvarBoundDeep s.toExpr ≤ d) ∧
            (∀ a ∈ rest, fvarBoundDeep a.toExpr ≤ d) := by
          intro hfve hfvs hfva
          have hfvB : fvarBoundDeep p.body.toExpr ≤ d := by
            rw [heEq] at hfve; exact (Nat.max_le.mp hfve).2
          refine ⟨hfvB, fun s hs => ?_, fun a ha0 => hfva a (List.mem_cons_of_mem _ ha0)⟩
          rcases List.mem_cons.mp hs with rfl | hm
          · exact hfva s (List.mem_cons_self ..)
          · exact hfvs s hm
        by_cases hnev : p.bmeta.pw.isNever = true
        · simp only [hnev, ↓reduceIte] at h
          obtain ⟨hoW, hoC, hoFv, hnext, hc'⟩ :=
            ih.whnfBetaSpine cheap d p.body (arg :: subsRev) rest c out c' hpBodyW hpBodyC hsubs' hrest hcl' hc h
          refine ⟨hoW, hoC, fun ⟨hfve, hfvs, hfva⟩ => hoFv (@hfvStep hfve hfvs hfva), ?_, hc'⟩
          simp only [List.map_cons] at hnext ⊢
          rw [Expr.instantiateList_cons] at hnext
          rw [heEq, Expr.instantiateList, Expr.mkAppN]
          exact .trans (red_mkAppN_fn (.betaGate hnev) _) hnext
        · simp only [hnev, ↓reduceIte] at h
          cases hta : inferIOCached fuel ctx d arg c with
          | err => simp only [hta] at h; exact nomatch h
          | ok ta c1 =>
            simp only [hta] at h
            obtain ⟨htaW, htaC, hinf, hc1⟩ := ih.inferIO d arg c ta c1 ha.1 ha.2 hc hta
            by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
            · rw [ite_eq_left heqi] at h
              obtain ⟨hoW, hoC, hoFv, hnext, hc'⟩ :=
                ih.whnfBetaSpine cheap d p.body (arg :: subsRev) rest c1 out c' hpBodyW hpBodyC hsubs' hrest hcl' hc1 h
              refine ⟨hoW, hoC, fun ⟨hfve, hfvs, hfva⟩ => hoFv (@hfvStep hfve hfvs hfva), ?_, hc'⟩
              simp only [List.map_cons] at hnext ⊢
              rw [Expr.instantiateList_cons] at hnext
              have hdeT : DefEq env d ta.toExpr (p.ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) := by
                rw [hEqInstListClosed_sound hcl0 hpTyW heqi]; exact .refl
              rw [heEq, Expr.instantiateList, Expr.mkAppN]
              exact .trans (red_mkAppN_fn (.beta hinf hdeT) _) hnext
            · rw [ite_eq_right heqi] at h
              obtain ⟨hptyW, hptyE, hc1a⟩ := CheckCache.instListClosedC_spec hc1 hpTyW hsubsW hcl0 0
              have hptyC : (c1.instListClosedC p.ty subsRev 0).val.toExpr.constsResolve env = true := by
                rw [hptyE]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hsubsC
              cases hde : defeqCached fuel ctx d true ta (c1.instListClosedC p.ty subsRev 0).val
                  (c1.instListClosedC p.ty subsRev 0).cache with
              | err => simp only [hde] at h; exact nomatch h
              | ok okd c2 =>
                simp only [hde] at h
                obtain ⟨hc2, hdeS⟩ := ih.defeq d true ta _ _ okd c2 htaW hptyW htaC hptyC hc1a hde
                cases okd with
                | false => exact hfallback c2 hc2 h
                | true =>
                  obtain ⟨hoW, hoC, hoFv, hnext, hc'⟩ :=
                    ih.whnfBetaSpine cheap d p.body (arg :: subsRev) rest c2 out c' hpBodyW hpBodyC hsubs' hrest hcl' hc2 h
                  refine ⟨hoW, hoC, fun ⟨hfve, hfvs, hfva⟩ => hoFv (@hfvStep hfve hfvs hfva), ?_, hc'⟩
                  simp only [List.map_cons] at hnext ⊢
                  rw [Expr.instantiateList_cons] at hnext
                  have hdeT := hdeS rfl; rw [hptyE] at hdeT
                  rw [heEq, Expr.instantiateList, Expr.mkAppN]
                  exact .trans (red_mkAppN_fn (.beta hinf hdeT) _) hnext
      · simp only [hbb, ↓reduceIte] at h
        exact hfallback c hc h

private theorem step_inferIOAppSpineCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d f tySpine subsRev args c out c',
      tySpine.Wf → tySpine.toExpr.constsResolve env = true →
      (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
      hAllBVarClosed subsRev = true →
      Infer env .io d f (tySpine.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) →
      c.Ok env → inferIOAppSpineCached (fuel + 1) ctx d tySpine subsRev args c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      Infer env .io d (Expr.mkAppN f (args.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
  intro d f tySpine subsRev args c out c' htyW htyC hsubs hargs hcl hf hc h
  unfold inferIOAppSpineCached at h
  have hsubsW : ∀ s ∈ subsRev, s.Wf := fun s hs => (hsubs s hs).1
  have hcl0 : ∀ s ∈ subsRev, s.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hsubsW).mp hcl
  have hsubsC : ∀ x ∈ subsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hsubs s hs).2
  cases args with
  | nil =>
    obtain ⟨hvW, hvE, hc0⟩ := CheckCache.instListClosedC_spec hc htyW hsubsW hcl0 0
    have hvC : (c.instListClosedC tySpine subsRev 0).val.toExpr.constsResolve env = true := by
      rw [hvE]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC hsubsC
    have hres : out = (c.instListClosedC tySpine subsRev 0).val ∧ c' = (c.instListClosedC tySpine subsRev 0).cache := by
      cases h; exact ⟨rfl, rfl⟩
    rw [hres.1, hres.2]
    exact ⟨hvW, hvC, by simp only [List.map_nil, Expr.mkAppN, List.foldl_nil, hvE]; exact hf, hc0⟩
  | cons arg rest =>
    have ha := hargs arg (List.mem_cons_self ..)
    have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    by_cases hbb : Nat.beq arg.bvarBound 0 = true
    · simp only [hbb, ↓reduceIte] at h
      have hcl' : hAllBVarClosed (arg :: subsRev) = true := by
        simp only [hAllBVarClosed, hbb, hcl, Bool.and_self]
      have hsubs' : ∀ s ∈ arg :: subsRev, s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hm; exact ha; exact hsubs s hm
      cases hp : hExprAsForall? tySpine with
      | some p =>
        simp only [hp] at h
        obtain ⟨htyEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
        obtain ⟨hpTyW, hpBodyW⟩ := hsubW htyW
        obtain ⟨hpTyC, hpBodyC⟩ := hsubC env htyC
        rw [htyEq, Expr.instantiateList] at hf
        by_cases hnev : p.bmeta.pw.isNever = true
        · simp only [hnev, ↓reduceIte] at h
          have hfa : Infer env .io d (.app f arg.toExpr)
              (p.body.toExpr.instantiateList ((arg :: subsRev).map HExpr.toExpr) 0) := by
            simp only [List.map_cons, Expr.instantiateList_cons]; exact .appSkip hf .refl hnev
          exact ih.inferIOAppSpine d (.app f arg.toExpr) p.body (arg :: subsRev) rest c out c'
            hpBodyW hpBodyC hsubs' hrest hcl' hfa hc h
        · simp only [hnev, ↓reduceIte] at h
          cases hta : inferIOCached fuel ctx d arg c with
          | err => simp only [hta] at h; exact nomatch h
          | ok ta c1 =>
            simp only [hta] at h
            obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.inferIO d arg c ta c1 ha.1 ha.2 hc hta
            by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
            · rw [ite_eq_left heqi] at h
              have hdeT : DefEq env d ta.toExpr (p.ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) := by
                rw [hEqInstListClosed_sound hcl0 hpTyW heqi]; exact .refl
              have hfa : Infer env .io d (.app f arg.toExpr)
                  (p.body.toExpr.instantiateList ((arg :: subsRev).map HExpr.toExpr) 0) := by
                simp only [List.map_cons, Expr.instantiateList_cons]; exact .app hf .refl hinfA hdeT
              exact ih.inferIOAppSpine d (.app f arg.toExpr) p.body (arg :: subsRev) rest c1 out c'
                hpBodyW hpBodyC hsubs' hrest hcl' hfa hc1 h
            · rw [ite_eq_right heqi] at h
              obtain ⟨hptyW, hptyE, hc1a⟩ := CheckCache.instListClosedC_spec hc1 hpTyW hsubsW hcl0 0
              have hptyC : (c1.instListClosedC p.ty subsRev 0).val.toExpr.constsResolve env = true := by
                rw [hptyE]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hsubsC
              cases hde : defeqCached fuel ctx d true ta (c1.instListClosedC p.ty subsRev 0).val
                  (c1.instListClosedC p.ty subsRev 0).cache with
              | err => simp only [hde] at h; exact nomatch h
              | ok okd c2 =>
                simp only [hde] at h
                obtain ⟨hc2, hdeS⟩ := ih.defeq d true ta _ _ okd c2 htaW hptyW htaC hptyC hc1a hde
                cases okd with
                | false => exact nomatch h
                | true =>
                  have hdeT := hdeS rfl; rw [hptyE] at hdeT
                  have hfa : Infer env .io d (.app f arg.toExpr)
                      (p.body.toExpr.instantiateList ((arg :: subsRev).map HExpr.toExpr) 0) := by
                    simp only [List.map_cons, Expr.instantiateList_cons]; exact .app hf .refl hinfA hdeT
                  exact ih.inferIOAppSpine d (.app f arg.toExpr) p.body (arg :: subsRev) rest c2 out c'
                    hpBodyW hpBodyC hsubs' hrest hcl' hfa hc2 h
      | none =>
        simp only [hp] at h
        obtain ⟨hsp'W, hsp'E, hc0⟩ := CheckCache.instListClosedC_spec hc htyW hsubsW hcl0 0
        have hsp'C : (c.instListClosedC tySpine subsRev 0).val.toExpr.constsResolve env = true := by
          rw [hsp'E]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC hsubsC
        cases hwf1 : whnfCached fuel ctx d (c.instListClosedC tySpine subsRev 0).val
            (c.instListClosedC tySpine subsRev 0).cache with
        | err => simp only [hwf1] at h; exact nomatch h
        | ok wf c1 =>
          simp only [hwf1] at h
          obtain ⟨hwfW, hwfC, _, hred, hc1⟩ := ih.whnf d _ _ wf c1 hsp'W hsp'C hc0 hwf1
          cases hp2 : hExprAsForall? wf with
          | none => simp only [hp2] at h; exact nomatch h
          | some p =>
            simp only [hp2] at h
            obtain ⟨hwfEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp2
            obtain ⟨hpTyW, hpBodyW⟩ := hsubW hwfW
            obtain ⟨hpTyC, hpBodyC⟩ := hsubC env hwfC
            rw [hsp'E, hwfEq] at hred
            have hcl1 : hAllBVarClosed [arg] = true := by simp only [hAllBVarClosed, hbb, Bool.and_true]
            have hsubs1 : ∀ s ∈ [arg], s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
              simp at hs; subst hs; exact ha
            by_cases hnev : p.bmeta.pw.isNever = true
            · simp only [hnev, ↓reduceIte] at h
              have hfa : Infer env .io d (.app f arg.toExpr) (p.body.toExpr.instantiateList ([arg].map HExpr.toExpr) 0) := by
                simp only [List.map_singleton, Expr.instantiateList_cons, Expr.instantiateList_nil]
                exact .appSkip hf hred hnev
              exact ih.inferIOAppSpine d (.app f arg.toExpr) p.body [arg] rest c1 out c'
                hpBodyW hpBodyC hsubs1 hrest hcl1 hfa hc1 h
            · simp only [hnev, ↓reduceIte] at h
              cases hta : inferIOCached fuel ctx d arg c1 with
              | err => simp only [hta] at h; exact nomatch h
              | ok ta c2 =>
                simp only [hta] at h
                obtain ⟨htaW, htaC, hinfA, hc2⟩ := ih.inferIO d arg c1 ta c2 ha.1 ha.2 hc1 hta
                cases hde : defeqCached fuel ctx d true ta p.ty c2 with
                | err => simp only [hde] at h; exact nomatch h
                | ok okd c3 =>
                  simp only [hde] at h
                  obtain ⟨hc3, hdeS⟩ := ih.defeq d true ta p.ty c2 okd c3 htaW hpTyW htaC hpTyC hc2 hde
                  cases okd with
                  | false => exact nomatch h
                  | true =>
                    have hfa : Infer env .io d (.app f arg.toExpr) (p.body.toExpr.instantiateList ([arg].map HExpr.toExpr) 0) := by
                      simp only [List.map_singleton, Expr.instantiateList_cons, Expr.instantiateList_nil]
                      exact .app hf hred hinfA (hdeS rfl)
                    exact ih.inferIOAppSpine d (.app f arg.toExpr) p.body [arg] rest c3 out c'
                      hpBodyW hpBodyC hsubs1 hrest hcl1 hfa hc3 h
    · simp only [hbb, ↓reduceIte] at h; exact nomatch h

private theorem step_inferIOAppSpineArrCached (ih : CoreCachedSound env ctx fuel) :
    ∀ d f tySpine (argsRev : Array (HExpr md)) rem count c out c',
      tySpine.Wf → tySpine.toExpr.constsResolve env = true →
      rem + count ≤ argsRev.size →
      (∀ a ∈ argsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true ∧ a.toExpr.bvarBound = 0) →
      Infer env .io d f
        (tySpine.toExpr.instantiateList (((argsRev.toList.drop rem).take count).map HExpr.toExpr) 0) →
      c.Ok env → inferIOAppSpineArrCached (fuel + 1) ctx d tySpine argsRev rem count c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      Infer env .io d (Expr.mkAppN f ((argsRev.toList.take rem).reverse.map HExpr.toExpr)) out.toExpr ∧
      c'.Ok env := by
  intro d f tySpine argsRev rem count c out c' htyW htyC hbound hargs hf hc h
  unfold inferIOAppSpineArrCached at h
  have hargsW : ∀ a ∈ argsRev.toList, a.Wf := fun a ha => (hargs a ha).1
  have hargsCl : ∀ a ∈ argsRev.toList, a.toExpr.bvarBound = 0 := fun a ha => (hargs a ha).2.2
  have hsliceC : ∀ b k, ∀ x ∈ ((argsRev.toList.drop b).take k).map HExpr.toExpr,
      x.constsResolve env = true := by
    intro b k x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (hargs a (List.mem_of_mem_drop (List.mem_of_mem_take ha))).2.1
  cases rem with
  | zero =>
    obtain ⟨hvW, hvE, hc0⟩ := CheckCache.instArrRevRangeC_spec hc hbound htyW hargsW hargsCl 0
    have hvC : (c.instArrRevRangeC tySpine argsRev 0 count 0).val.toExpr.constsResolve env = true := by
      rw [hvE]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC (hsliceC 0 count)
    have hres : out = (c.instArrRevRangeC tySpine argsRev 0 count 0).val ∧
        c' = (c.instArrRevRangeC tySpine argsRev 0 count 0).cache := by cases h; exact ⟨rfl, rfl⟩
    rw [hres.1, hres.2]
    exact ⟨hvW, hvC, by simp only [List.take_zero, List.reverse_nil, List.map_nil, Expr.mkAppN,
      List.foldl_nil, hvE]; exact hf, hc0⟩
  | succ r =>
    have hr : r < argsRev.size := by omega
    have ha := hargs (argsRev.getD r HExpr.dummy) (mem_argsRev_getD argsRev hr)
    have hmkStep : Expr.mkAppN f ((argsRev.toList.take (r + 1)).reverse.map HExpr.toExpr) =
        Expr.mkAppN (.app f (argsRev.getD r HExpr.dummy).toExpr)
          ((argsRev.toList.take r).reverse.map HExpr.toExpr) := by
      rw [list_take_succ_reverse argsRev hr]; rfl
    rw [hmkStep]
    cases hp : hExprAsForall? tySpine with
    | some p =>
      simp only [hp] at h
      obtain ⟨htyEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW htyW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env htyC
      rw [htyEq, Expr.instantiateList] at hf
      have hfin : ∀ c0, c0.Ok env →
          Infer env .io d (.app f (argsRev.getD r HExpr.dummy).toExpr)
            (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) →
          (if Nat.beq r 0 then
            let ⟨v, c1⟩ := c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0
            CacheRes.ok v c1
          else inferIOAppSpineArrCached fuel ctx d p.body argsRev r (count + 1) c0) = .ok out c' →
          out.Wf ∧ out.toExpr.constsResolve env = true ∧
          Infer env .io d (Expr.mkAppN (.app f (argsRev.getD r HExpr.dummy).toExpr)
            ((argsRev.toList.take r).reverse.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
        intro c0 hc0 hfa hk
        by_cases hr0 : Nat.beq r 0 = true
        · rw [ite_eq_left hr0] at hk
          have hreq : r = 0 := Nat.eq_of_beq_eq_true hr0
          subst hreq
          obtain ⟨hvW, hvE, hc1⟩ := CheckCache.instArrRevRangeC_spec hc0 (base := 0) (count := count + 1)
            (by omega) hpBodyW hargsW hargsCl 0
          have hvC : (c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0).val.toExpr.constsResolve env = true := by
            rw [hvE]; exact constsResolve_instantiateList _ p.body.toExpr 0 hpBodyC (hsliceC 0 (count + 1))
          have hres : out = (c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0).val ∧
              c' = (c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0).cache := by cases hk; exact ⟨rfl, rfl⟩
          rw [hres.1, hres.2]
          exact ⟨hvW, hvC, by simp only [List.take_zero, List.reverse_nil, List.map_nil,
            Expr.mkAppN, List.foldl_nil, hvE]; exact hfa, hc1⟩
        · rw [ite_eq_right hr0] at hk
          exact ih.inferIOAppSpineArr d _ p.body argsRev r (count + 1) c0 out c'
            hpBodyW hpBodyC (by omega) hargs hfa hc0 hk
      by_cases hnev : p.bmeta.pw.isNever = true
      · simp only [hnev, ↓reduceIte] at h
        have hfa : Infer env .io d (.app f (argsRev.getD r HExpr.dummy).toExpr)
            (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) := by
          rw [list_drop_take_cons argsRev hr, List.map_cons, Expr.instantiateList_cons]
          exact .appSkip hf .refl hnev
        exact hfin c hc hfa h
      · simp only [hnev, ↓reduceIte] at h
        cases hta : inferIOCached fuel ctx d (argsRev.getD r HExpr.dummy) c with
        | err => simp only [hta] at h; exact nomatch h
        | ok ta c1 =>
          simp only [hta] at h
          obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.inferIO d _ c ta c1 ha.1 ha.2.1 hc hta
          by_cases heqi : hEqInstArrRevRange ta p.ty argsRev (r + 1) count 0 = true
          · rw [ite_eq_left heqi] at h
            have hdeT : DefEq env d ta.toExpr
                (p.ty.toExpr.instantiateList (((argsRev.toList.drop (r + 1)).take count).map HExpr.toExpr) 0) := by
              rw [hEqInstArrRevRange_sound hbound hargsCl hpTyW heqi]; exact .refl
            have hfa : Infer env .io d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) := by
              rw [list_drop_take_cons argsRev hr, List.map_cons, Expr.instantiateList_cons]
              exact .app hf .refl hinfA hdeT
            exact hfin c1 hc1 hfa h
          · rw [ite_eq_right heqi] at h
            obtain ⟨hptyW, hptyE, hc1a⟩ := CheckCache.instArrRevRangeC_spec hc1 hbound hpTyW hargsW hargsCl 0
            have hptyC : (c1.instArrRevRangeC p.ty argsRev (r + 1) count 0).val.toExpr.constsResolve env = true := by
              rw [hptyE]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC (hsliceC (r + 1) count)
            cases hde : defeqCached fuel ctx d true ta
                (c1.instArrRevRangeC p.ty argsRev (r + 1) count 0).val
                (c1.instArrRevRangeC p.ty argsRev (r + 1) count 0).cache with
            | err => simp only [hde] at h; exact nomatch h
            | ok okd c2 =>
              simp only [hde] at h
              obtain ⟨hc2, hdeS⟩ := ih.defeq d true ta _ _ okd c2 htaW hptyW htaC hptyC hc1a hde
              cases okd with
              | false => exact nomatch h
              | true =>
                have hdeT := hdeS rfl; rw [hptyE] at hdeT
                have hfa : Infer env .io d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                    (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) := by
                  rw [list_drop_take_cons argsRev hr, List.map_cons, Expr.instantiateList_cons]
                  exact .app hf .refl hinfA hdeT
                exact hfin c2 hc2 hfa h
    | none =>
      simp only [hp] at h
      obtain ⟨hsp'W, hsp'E, hc0⟩ := CheckCache.instArrRevRangeC_spec hc hbound htyW hargsW hargsCl 0
      have hsp'C : (c.instArrRevRangeC tySpine argsRev (r + 1) count 0).val.toExpr.constsResolve env = true := by
        rw [hsp'E]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC (hsliceC (r + 1) count)
      cases hwf1 : whnfCached fuel ctx d (c.instArrRevRangeC tySpine argsRev (r + 1) count 0).val
          (c.instArrRevRangeC tySpine argsRev (r + 1) count 0).cache with
      | err => simp only [hwf1] at h; exact nomatch h
      | ok wf c1 =>
        simp only [hwf1] at h
        obtain ⟨hwfW, hwfC, _, hred, hc1⟩ := ih.whnf d _ _ wf c1 hsp'W hsp'C hc0 hwf1
        cases hp2 : hExprAsForall? wf with
        | none => simp only [hp2] at h; exact nomatch h
        | some p =>
          simp only [hp2] at h
          obtain ⟨hwfEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp2
          obtain ⟨hpTyW, hpBodyW⟩ := hsubW hwfW
          obtain ⟨hpTyC, hpBodyC⟩ := hsubC env hwfC
          rw [hsp'E, hwfEq] at hred
          have hfin1 : ∀ cFin, cFin.Ok env →
              Infer env .io d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                (p.body.toExpr.instantiate1 (argsRev.getD r HExpr.dummy).toExpr 0) →
              (if Nat.beq r 0 then
                let ⟨v, c1⟩ := cFin.inst1C p.body (argsRev.getD r HExpr.dummy) 0
                CacheRes.ok v c1
              else inferIOAppSpineArrCached fuel ctx d p.body argsRev r 1 cFin) = .ok out c' →
              out.Wf ∧ out.toExpr.constsResolve env = true ∧
              Infer env .io d (Expr.mkAppN (.app f (argsRev.getD r HExpr.dummy).toExpr)
                ((argsRev.toList.take r).reverse.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
            intro cFin hcFin hfa hk
            by_cases hr0 : Nat.beq r 0 = true
            · rw [ite_eq_left hr0] at hk
              have hreq : r = 0 := Nat.eq_of_beq_eq_true hr0
              subst hreq
              obtain ⟨hvW, hvE, hcEnd⟩ := CheckCache.inst1C_spec hcFin hpBodyW ha.1 0
              have hvC : (cFin.inst1C p.body (argsRev.getD 0 HExpr.dummy) 0).val.toExpr.constsResolve env = true := by
                rw [hvE]
                have h1 := constsResolve_instantiateList [(argsRev.getD 0 HExpr.dummy).toExpr] p.body.toExpr 0 hpBodyC
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ha.2.1)
                simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
              have hres : out = (cFin.inst1C p.body (argsRev.getD 0 HExpr.dummy) 0).val ∧
                  c' = (cFin.inst1C p.body (argsRev.getD 0 HExpr.dummy) 0).cache := by cases hk; exact ⟨rfl, rfl⟩
              rw [hres.1, hres.2]
              exact ⟨hvW, hvC, by simp only [List.take_zero, List.reverse_nil, List.map_nil,
                Expr.mkAppN, List.foldl_nil, hvE]; exact hfa, hcEnd⟩
            · rw [ite_eq_right hr0] at hk
              have hfa1 : Infer env .io d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                  (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take 1).map HExpr.toExpr) 0) := by
                rw [list_drop_take_one argsRev hr, List.map_singleton, Expr.instantiateList_cons,
                  Expr.instantiateList_nil]
                exact hfa
              exact ih.inferIOAppSpineArr d _ p.body argsRev r 1 cFin out c'
                hpBodyW hpBodyC (by omega) hargs hfa1 hcFin hk
          by_cases hnev : p.bmeta.pw.isNever = true
          · simp only [hnev, ↓reduceIte] at h
            exact hfin1 c1 hc1 (.appSkip hf hred hnev) h
          · simp only [hnev, ↓reduceIte] at h
            cases hta : inferIOCached fuel ctx d (argsRev.getD r HExpr.dummy) c1 with
            | err => simp only [hta] at h; exact nomatch h
            | ok ta c2 =>
              simp only [hta] at h
              obtain ⟨htaW, htaC, hinfA, hc2⟩ := ih.inferIO d _ c1 ta c2 ha.1 ha.2.1 hc1 hta
              by_cases heq : hexprEqFO ta p.ty = true
              · rw [ite_eq_left heq] at h
                have hdeT : DefEq env d ta.toExpr p.ty.toExpr := by rw [hexprEqFO_toExpr heq]; exact .refl
                exact hfin1 c2 hc2 (.app hf hred hinfA hdeT) h
              · rw [ite_eq_right heq] at h
                cases hde : defeqCached fuel ctx d true ta p.ty c2 with
                | err => simp only [hde] at h; exact nomatch h
                | ok okd c3 =>
                  simp only [hde] at h
                  obtain ⟨hc3, hdeS⟩ := ih.defeq d true ta p.ty c2 okd c3 htaW hpTyW htaC hpTyC hc2 hde
                  cases okd with
                  | false => exact nomatch h
                  | true => exact hfin1 c3 hc3 (.app hf hred hinfA (hdeS rfl)) h

private theorem step_inferIOForallTeleCached (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d e fvsRev c u pw c',
      e.Wf → e.toExpr.constsResolve env = true →
      (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      hAllBVarClosed fvsRev = true → c.Ok env →
      inferIOForallTeleCached (fuel + 1) ctx d e fvsRev c = .ok u pw c' →
      c'.Ok env ∧ pw = Level.zeronessOf u ∧
      ∃ sb, Infer env .io d (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) sb ∧
        Red env d sb (.sort u) := by
  intro d e fvsRev c u pw c' heW heC hfvs hcl hc h
  unfold inferIOForallTeleCached at h
  have hSC := StoreClosed.of_envWF hwf
  have hfvsW : ∀ s ∈ fvsRev, s.Wf := fun s hs => (hfvs s hs).1
  have hcl0 : ∀ s ∈ fvsRev, s.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hfvsW).mp hcl
  have hfvsC : ∀ x ∈ fvsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs s hs).2
  have hhitCheck :
      (∀ v, (if !hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 && Nat.ble e.fvarBound d then
          match c.inferIOC.get? e with
          | some (.sort _ _ v) => some v
          | _ => match c.inferC.get? e with | some (.sort _ _ v) => some v | _ => none
        else none) = some v →
        ∃ sb, Infer env .io d (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) sb ∧
          Red env d sb (.sort v)) := by
    intro v hget
    by_cases hcond : (!hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 && Nat.ble e.fvarBound d) = true
    · simp only [hcond, ↓reduceIte] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.2
      have hfvLe : fvarBoundDeep e.toExpr ≤ d := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcond.2
      have hinstEq : e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0 = e.toExpr :=
        instantiateList_of_bvarBound_zero _ 0 hbb0
      have hinfE : Infer env .io (fvarBoundDeep e.toExpr) e.toExpr (.sort v) := by
        cases h1 : c.inferIOC.get? e with
        | some r1 =>
          simp only [h1] at hget
          cases r1 with
          | sort _ _ v1 =>
            obtain rfl := Option.some.inj hget
            exact (ExprCache.get?_sound hc.inferIOOk heW h1).2.1
          | bvar _ _ _ | fvar _ _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
          | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
            cases h2 : c.inferC.get? e with
            | none => simp only [h2] at hget; exact nomatch hget
            | some r2 =>
              simp only [h2] at hget
              cases r2 with
              | sort _ _ v2 =>
                obtain rfl := Option.some.inj hget
                exact (ExprCache.get?_sound hc.inferOk heW h2).2.1.toIO
              | _ => exact nomatch hget
        | none =>
          simp only [h1] at hget
          cases h2 : c.inferC.get? e with
          | none => simp only [h2] at hget; exact nomatch hget
          | some r2 =>
            simp only [h2] at hget
            cases r2 with
            | sort _ _ v2 =>
              obtain rfl := Option.some.inj hget
              exact (ExprCache.get?_sound hc.inferOk heW h2).2.1.toIO
            | _ => exact nomatch hget
      exact ⟨.sort v, by rw [hinstEq]; exact Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) (Nat.zero_le _) hinfE, .refl⟩
    · simp only [hcond, ↓reduceIte] at hget; exact nomatch hget
  rcases match_optLvl_eq h with ⟨v, hch, h⟩ | ⟨_, h⟩
  · cases h
    exact ⟨hc, rfl, hhitCheck u hch⟩
  · cases hp : hExprAsForall? e with
    | some p =>
      simp only [hp] at h
      obtain ⟨heEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW heW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env heC
      obtain ⟨hty'W, hty'E, hc0⟩ := CheckCache.instListClosedC_spec hc hpTyW hfvsW hcl0 0
      have hty'C : (c.instListClosedC p.ty fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [hty'E]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hfvsC
      cases hsty : inferIOCached fuel ctx d (c.instListClosedC p.ty fvsRev 0).val (c.instListClosedC p.ty fvsRev 0).cache with
      | err => simp only [hsty] at h; exact nomatch h
      | ok sty c1 =>
        simp only [hsty] at h
        obtain ⟨hstyW, hstyC, hinfTy, hc1⟩ := ih.inferIO d _ _ sty c1 hty'W hty'C hc0 hsty
        cases hwty : whnfCached fuel ctx d sty c1 with
        | err => simp only [hwty] at h; exact nomatch h
        | ok wty c2 =>
          simp only [hwty] at h
          obtain ⟨_, _, _, hredTy, hc2⟩ := ih.whnf d sty c1 wty c2 hstyW hstyC hc1 hwty
          cases hsu : hExprAsSort? wty with
          | none => simp only [hsu] at h; exact nomatch h
          | some u₀ =>
            simp only [hsu] at h
            have hwtyEq := hExprAsSort?_eq_some hsu
            obtain ⟨hfvEq, hc2a⟩ := CheckCache.internFVarC_spec hc2 d hty'W
            have hfvW : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.Wf := by
              rw [hfvEq]; exact .fvar d hty'W
            have hfvE : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.toExpr =
                .fvar d (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
              rw [hfvEq, HExpr.toExpr_mkFVar, hty'E]
            have hfvC : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.toExpr.constsResolve env = true := by
              rw [hfvE]; exact hty'E ▸ hty'C
            have hfvs' : ∀ s ∈ (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val :: fvsRev,
                s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hm; exact ⟨hfvW, hfvC⟩; exact hfvs s hm
            have hcl' : hAllBVarClosed ((c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val :: fvsRev) = true := by
              have hbb0 : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.bvarBound = 0 := by
                rw [hfvW.bvarBound_eq, hfvE]; rfl
              simp only [hAllBVarClosed, hbb0, Nat.beq_refl, Bool.true_and, hcl]
            cases hrec : inferIOForallTeleCached fuel ctx (d + 1) p.body
                ((c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val :: fvsRev)
                (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).cache with
            | err => simp only [hrec] at h; exact nomatch h
            | ok v pv c3 =>
              simp only [hrec] at h
              obtain ⟨hc3, hpvEq, sb, hinfSb, hredSb⟩ :=
                ih.inferIOForallTele (d + 1) p.body _ _ v pv c3 hpBodyW hpBodyC hfvs' hcl' hc2a hrec
              by_cases hpw : pwEqFO pv p.bmeta.pw = true
              · simp only [hpw, ↓reduceIte] at h; cases h
                have hpvB : Level.zeronessOf v = p.bmeta.pw := by
                  rw [← hpvEq]; exact beq_iff_eq.mp (pwEqFO_eq pw p.bmeta.pw ▸ hpw)
                refine ⟨hc3, ?_, .sort (.imax u₀ v), ?_, .refl⟩
                · rw [hpvEq]; rfl
                · rw [hty'E] at hinfTy; rw [hwtyEq] at hredTy
                  simp only [List.map_cons, hfvE, Expr.instantiateList_cons] at hinfSb
                  rw [heEq, Expr.instantiateList]
                  exact .forallE hinfTy hredTy hinfSb hredSb hpvB
              · simp only [hpw, ↓reduceIte] at h; exact nomatch h
    | none =>
      simp only [hp] at h
      obtain ⟨he'W, he'E, hc0⟩ := CheckCache.instListClosedC_spec hc heW hfvsW hcl0 0
      have he'C : (c.instListClosedC e fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [he'E]; exact constsResolve_instantiateList _ e.toExpr 0 heC hfvsC
      cases hsb : inferIOCached fuel ctx d (c.instListClosedC e fvsRev 0).val (c.instListClosedC e fvsRev 0).cache with
      | err => simp only [hsb] at h; exact nomatch h
      | ok sb c1 =>
        simp only [hsb] at h
        obtain ⟨hsbW, hsbC, hinfSb, hc1⟩ := ih.inferIO d _ _ sb c1 he'W he'C hc0 hsb
        cases hwb : whnfCached fuel ctx d sb c1 with
        | err => simp only [hwb] at h; exact nomatch h
        | ok wb c2 =>
          simp only [hwb] at h
          obtain ⟨_, _, _, hredSb, hc2⟩ := ih.whnf d sb c1 wb c2 hsbW hsbC hc1 hwb
          cases hsv : hExprAsSort? wb with
          | none => simp only [hsv] at h; exact nomatch h
          | some v =>
            simp only [hsv] at h; cases h
            have hwbEq := hExprAsSort?_eq_some hsv
            rw [he'E] at hinfSb; rw [hwbEq] at hredSb
            exact ⟨hc2, rfl, sb.toExpr, hinfSb, hredSb⟩

private theorem step_inferIOLamTeleCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ baseDepth k e fvsRev c res c',
      e.Wf → e.toExpr.constsResolve env = true →
      (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      fvsRev.length = k →
      IsFvarChain baseDepth (fvsRev.map HExpr.toExpr) →
      e.toExpr.fvarRange ≤ baseDepth → e.toExpr.bvarBound ≤ k →
      c.Ok env → inferIOLamTeleCached (fuel + 1) ctx baseDepth k e fvsRev c = .ok res c' →
      res.Wf ∧ res.toExpr.constsResolve env = true ∧ c'.Ok env ∧
      ∃ rawTy, Infer env .io (baseDepth + k)
        (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) rawTy ∧
        res.toExpr = rawTy.abstractRange baseDepth k 0 := by
  intro baseDepth k e fvsRev c res c' heW heC hfvs hlen hchain hfv hbb hc h
  unfold inferIOLamTeleCached at h
  have hSC := StoreClosed.of_envWF hwf
  have hfvsW : ∀ s ∈ fvsRev, s.Wf := fun s hs => (hfvs s hs).1
  have hfvsC : ∀ x ∈ fvsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs s hs).2
  have hcl0 : ∀ s ∈ fvsRev, s.toExpr.bvarBound = 0 := by
    have hall := hchain.allBVarClosed
    have hgo : ∀ (xs : List (HExpr md)), allBVarClosedFO (xs.map HExpr.toExpr) = true →
        ∀ s ∈ xs, s.toExpr.bvarBound = 0 := by
      intro xs hall0; induction xs with
      | nil => intro _ hm; exact nomatch hm
      | cons x xs ihx =>
        simp only [List.map_cons, allBVarClosedFO, Bool.and_eq_true] at hall0
        intro s hs; rcases List.mem_cons.mp hs with rfl | hm
        · rw [← bvarBoundFO_eq]; exact Nat.eq_of_beq_eq_true hall0.1
        · exact ihx hall0.2 s hm
    exact hgo fvsRev hall
  have hhitCheck :
      ∀ hit, (if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 &&
          Nat.ble e.fvarBound baseDepth then
        match c.inferIOC.get? e with
        | some hit => some hit
        | none => c.inferC.get? e
      else none) = some hit →
      hit.Wf ∧ hit.toExpr.constsResolve env = true ∧
      ∃ rawTy, Infer env .io (baseDepth + k)
        (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) rawTy ∧
        hit.toExpr = rawTy.abstractRange baseDepth k 0 := by
    intro hit hget
    by_cases hcond : (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 &&
        Nat.ble e.fvarBound baseDepth) = true
    · simp only [hcond, ↓reduceIte] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.2
      have hfvLe : fvarBoundDeep e.toExpr ≤ baseDepth := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcond.2
      have hinstEq : e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0 = e.toExpr :=
        instantiateList_of_bvarBound_zero _ 0 hbb0
      have hrel : hit.Wf ∧ InferCacheRel env .io e hit := by
        cases h1 : c.inferIOC.get? e with
        | some r1 =>
          simp only [h1] at hget; obtain rfl := Option.some.inj hget
          exact ExprCache.get?_sound hc.inferIOOk heW h1
        | none =>
          simp only [h1] at hget
          obtain ⟨hW, hInf, hFv, hCr⟩ := ExprCache.get?_sound hc.inferOk heW hget
          exact ⟨hW, hInf.toIO, hFv, hCr⟩
      obtain ⟨hitW, hinf0, hhitFv, hitC⟩ := hrel
      have hhitBase : fvarBoundDeep hit.toExpr ≤ baseDepth := Nat.le_trans hhitFv hfvLe
      have hinfLift : Infer env .io (baseDepth + k) e.toExpr hit.toExpr :=
        Infer.lift_fvarBound hSC (Nat.le_trans hfvLe (Nat.le_add_right baseDepth k)) (Nat.le_refl _) hhitFv hinf0
      refine ⟨hitW, hitC, hit.toExpr, by rw [hinstEq]; exact hinfLift,
        (abstractRange_eq_self_of_fvarBoundDeep_le hit.toExpr 0 hhitBase).symm⟩
    · simp only [hcond, ↓reduceIte] at hget; exact nomatch hget
  rcases match_optExpr_eq h with ⟨hit, hch, h⟩ | ⟨_, h⟩
  · cases h
    obtain ⟨hitW, hitC, hraw⟩ := hhitCheck res hch
    exact ⟨hitW, hitC, hc, hraw⟩
  · cases hlam : hExprAsLam? e with
    | none => simp only [hlam] at h; exact nomatch h
    | some p =>
      simp only [hlam] at h
      obtain ⟨heEq, hsubW, hsubC⟩ := hExprAsLam?_eq_some hlam
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW heW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env heC
      rw [heEq] at hfv hbb
      simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
      obtain ⟨hty'W, hty'E, hc00⟩ := CheckCache.instListClosedC_spec hc hpTyW hfvsW hcl0 0
      have hty'C : (c.instListClosedC p.ty fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [hty'E]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hfvsC
      obtain ⟨hfvEq, hc0⟩ := CheckCache.internFVarC_spec hc00 (baseDepth + k) hty'W
      have hfvW : ((c.instListClosedC p.ty fvsRev 0).cache.internFVarC (baseDepth + k)
          (c.instListClosedC p.ty fvsRev 0).val).val.Wf := by
        rw [hfvEq]; exact .fvar (baseDepth + k) hty'W
      have hfvE : ((c.instListClosedC p.ty fvsRev 0).cache.internFVarC (baseDepth + k)
          (c.instListClosedC p.ty fvsRev 0).val).val.toExpr =
          .fvar (baseDepth + k) (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
        rw [hfvEq, HExpr.toExpr_mkFVar, hty'E]
      have hfvC : ((c.instListClosedC p.ty fvsRev 0).cache.internFVarC (baseDepth + k)
          (c.instListClosedC p.ty fvsRev 0).val).val.toExpr.constsResolve env = true := by
        rw [hfvE]; exact hty'E ▸ hty'C
      let fv := ((c.instListClosedC p.ty fvsRev 0).cache.internFVarC (baseDepth + k)
        (c.instListClosedC p.ty fvsRev 0).val).val
      let c0 := ((c.instListClosedC p.ty fvsRev 0).cache.internFVarC (baseDepth + k)
        (c.instListClosedC p.ty fvsRev 0).val).cache
      have hlen' : (fv :: fvsRev).length = k + 1 := by simp [hlen]
      have hchain' : IsFvarChain baseDepth ((fv :: fvsRev).map HExpr.toExpr) := by
        simp only [fv, List.map_cons, hfvE]
        exact ⟨⟨_, by rw [List.length_map, hlen]⟩, hchain⟩
      have hfvs' : ∀ s ∈ fv :: fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hm; exact ⟨hfvW, hfvC⟩; exact hfvs s hm
      have hdom : (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0).abstractRange baseDepth k 0 = p.ty.toExpr := by
        have hlm : (fvsRev.map HExpr.toExpr).length = k := by rw [List.length_map, hlen]
        rw [← hlm]
        exact abstractRange_instantiateList_fvarChain hchain p.ty.toExpr 0 hfv.1 (by omega)
      cases hlpw : hLamPw p.body with
      | some pwI =>
        simp only [hlpw] at h
        rw [hLamPw_eq] at hlpw
        have hlpw' : (p.body.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 1).lamPw = some pwI :=
          (lamPw_instantiateList_fvarChain hchain p.body.toExpr 1).trans hlpw
        by_cases hpw : pwEqFO p.bmeta.pw pwI = true
        · simp only [hpw, ↓reduceIte] at h
          cases hrec : inferIOLamTeleCached fuel ctx baseDepth (k + 1) p.body (fv :: fvsRev) c0 with
          | err => simp only [fv, c0] at hrec; simp only [hrec] at h; exact nomatch h
          | ok resBody c1 =>
            have hrec' := hrec; simp only [fv, c0] at hrec'; simp only [hrec'] at h
            obtain ⟨hrbW, hrbC, hc1, bt, hbt, hrbEq⟩ :=
              ih.inferIOLamTele baseDepth (k + 1) p.body (fv :: fvsRev) c0 resBody c1
                hpBodyW hpBodyC hfvs' hlen' hchain' hfv.2 (by omega) hc0 hrec
            obtain ⟨hresEq, hc2⟩ := CheckCache.internForallEC_spec hc1 p.bmeta hpTyW hrbW
            cases h
            refine ⟨by rw [hresEq]; exact .forallE p.bmeta hpTyW hrbW, ?_, hc2, ?_⟩
            · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hpTyC, hrbC, Bool.and_self]
            · simp only [fv, List.map_cons, hfvE, Expr.instantiateList_cons] at hbt
              rw [← Nat.add_assoc] at hbt
              refine ⟨.forallE (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
                (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
              · rw [heEq, Expr.instantiateList]
                exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
                  (fun h' => nomatch h') (fun h' => nomatch h') hbt
                  (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact beq_iff_eq.mp (pwEqFO_eq p.bmeta.pw pwI ▸ hpw))
                  (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                  (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                  (fun h' => by rw [hlpw'] at h'; exact nomatch h')
              · rw [hresEq, HExpr.toExpr_mkForallE]
                simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0, ← hrbEq]
        · simp only [hpw, ↓reduceIte] at h; exact nomatch h
      | none =>
        simp only [hlpw] at h
        rw [hLamPw_eq] at hlpw
        have hlpw' : (p.body.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 1).lamPw = none :=
          (lamPw_instantiateList_fvarChain hchain p.body.toExpr 1).trans hlpw
        have hcl0' : ∀ s ∈ fv :: fvsRev, s.toExpr.bvarBound = 0 := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hm
          · rw [hfvE]; rfl
          · exact hcl0 s hm
        obtain ⟨hboW, hboE, hc0a⟩ := CheckCache.instListClosedC_spec hc0 hpBodyW (fun s hs => (hfvs' s hs).1) hcl0' 0
        have hboC : (c0.instListClosedC p.body (fv :: fvsRev) 0).val.toExpr.constsResolve env = true := by
          rw [hboE]
          exact constsResolve_instantiateList _ p.body.toExpr 0 hpBodyC (fun x hx => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs' s hs).2)
        cases hbt0 : inferIOCached fuel ctx (baseDepth + k + 1) (c0.instListClosedC p.body (fv :: fvsRev) 0).val
            (c0.instListClosedC p.body (fv :: fvsRev) 0).cache with
        | err => simp only [fv, c0] at hbt0; simp only [hbt0] at h; exact nomatch h
        | ok bt c1 =>
          have hbt0' := hbt0; simp only [fv, c0] at hbt0'; simp only [hbt0'] at h
          obtain ⟨hbtW, hbtC, hinfBt, hc1⟩ := ih.inferIO (baseDepth + k + 1) _ _ bt c1 hboW hboC hc0a hbt0
          simp only [fv, hboE, List.map_cons, hfvE, Expr.instantiateList_cons] at hinfBt
          cases hts : hTypeSortPW ctx bt with
          | some pw =>
            simp only [hts] at h
            have htsE := hTypeSortPW_sound hfa hbtC hts
            by_cases hpw : pwEqFO pw p.bmeta.pw = true
            · simp only [hpw, ↓reduceIte] at h
              have hpwEq : pw = p.bmeta.pw := beq_iff_eq.mp (pwEqFO_eq pw p.bmeta.pw ▸ hpw)
              subst hpwEq
              obtain ⟨habsW, habsE, hc2⟩ := CheckCache.abstractRangeC_spec hc1 hbtW baseDepth (k + 1) 0
              obtain ⟨hresEq, hc3⟩ := CheckCache.internForallEC_spec hc2 p.bmeta hpTyW habsW
              cases h
              have habsC : (c1.abstractRangeC bt baseDepth (k + 1) 0).val.toExpr.constsResolve env = true := by
                rw [habsE]; exact constsResolve_abstractRange baseDepth (k + 1) bt.toExpr 0 hbtC
              refine ⟨by rw [hresEq]; exact .forallE p.bmeta hpTyW habsW, ?_, hc3, ?_⟩
              · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hpTyC, habsC, Bool.and_self]
              · refine ⟨.forallE (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
                  (bt.toExpr.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                · rw [heEq, Expr.instantiateList]
                  exact .lamPW (s := .bvar 0) (u := .zero)
                    (fun h' => nomatch h') (fun h' => nomatch h') hinfBt hlpw' htsE
                · rw [hresEq, HExpr.toExpr_mkForallE, habsE]
                  simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt.toExpr baseDepth k 0]
            · simp only [hpw, ↓reduceIte] at h; exact nomatch h
          | none =>
            simp only [hts] at h
            cases hbtt : inferIOCached fuel ctx (baseDepth + k + 1) bt c1 with
            | err => simp only [hbtt] at h; exact nomatch h
            | ok btt c2 =>
              simp only [hbtt] at h
              obtain ⟨hbttW, hbttC, hinfBtt, hc2⟩ := ih.inferIO (baseDepth + k + 1) bt c1 btt c2 hbtW hbtC hc1 hbtt
              cases hwb : whnfCached fuel ctx (baseDepth + k + 1) btt c2 with
              | err => simp only [hwb] at h; exact nomatch h
              | ok wb c3 =>
                simp only [hwb] at h
                obtain ⟨_, _, _, hredWb, hc3⟩ := ih.whnf (baseDepth + k + 1) btt c2 wb c3 hbttW hbttC hc2 hwb
                cases hsv : hExprAsSort? wb with
                | none => simp only [hsv] at h; exact nomatch h
                | some vb =>
                  simp only [hsv] at h
                  have hwbEq := hExprAsSort?_eq_some hsv
                  by_cases hpw : pwEqFO (Level.zeronessOf vb) p.bmeta.pw = true
                  · simp only [hpw, ↓reduceIte] at h
                    have hpwEq : Level.zeronessOf vb = p.bmeta.pw :=
                      beq_iff_eq.mp (pwEqFO_eq (Level.zeronessOf vb) p.bmeta.pw ▸ hpw)
                    obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstractRangeC_spec hc3 hbtW baseDepth (k + 1) 0
                    obtain ⟨hresEq, hc5⟩ := CheckCache.internForallEC_spec hc4 p.bmeta hpTyW habsW
                    cases h
                    have habsC : (c3.abstractRangeC bt baseDepth (k + 1) 0).val.toExpr.constsResolve env = true := by
                      rw [habsE]; exact constsResolve_abstractRange baseDepth (k + 1) bt.toExpr 0 hbtC
                    refine ⟨by rw [hresEq]; exact .forallE p.bmeta hpTyW habsW, ?_, hc5, ?_⟩
                    · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hpTyC, habsC, Bool.and_self]
                    · refine ⟨.forallE (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
                        (bt.toExpr.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                      · rw [heEq, Expr.instantiateList]; rw [hwbEq] at hredWb
                        exact .lam (s := .bvar 0) (u := .zero)
                          (fun h' => nomatch h') (fun h' => nomatch h') hinfBt
                          (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                          (fun _ => hinfBtt) (fun _ => hredWb) (fun _ => hpwEq)
                      · rw [hresEq, HExpr.toExpr_mkForallE, habsE]
                        simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt.toExpr baseDepth k 0]
                  · simp only [hpw, ↓reduceIte] at h; exact nomatch h

private theorem step_inferIOStepCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      inferIOStepCached (fuel + 1) ctx d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .io d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro d e c out c' heW heC hc h
  unfold inferIOStepCached at h
  cases e with
  | forallE _ _ ty body mb =>
    obtain ⟨htyW, hbdW⟩ := heW.inv_forallE
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases hsty : inferIOCached fuel ctx d ty c with
    | err => simp only [hsty] at h; exact nomatch h
    | ok sty c1 =>
      simp only [hsty] at h
      obtain ⟨hstyW, hstyC, hinfTy, hc1⟩ := ih.inferIO d ty c sty c1 htyW heC.1 hc hsty
      cases hwty : whnfCached fuel ctx d sty c1 with
      | err => simp only [hwty] at h; exact nomatch h
      | ok wty c2 =>
        simp only [hwty] at h
        obtain ⟨_, _, _, hredTy, hc2⟩ := ih.whnf d sty c1 wty c2 hstyW hstyC hc1 hwty
        cases hsu : hExprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hwtyEq := hExprAsSort?_eq_some hsu
          obtain ⟨hfvEq, hc2a⟩ := CheckCache.internFVarC_spec hc2 d htyW
          have hfvW : (c2.internFVarC d ty).val.Wf := by rw [hfvEq]; exact .fvar d htyW
          have hfvE : (c2.internFVarC d ty).val.toExpr = .fvar d ty.toExpr := by
            rw [hfvEq, HExpr.toExpr_mkFVar]
          have hfvC : (c2.internFVarC d ty).val.toExpr.constsResolve env = true := by
            rw [hfvE]; exact heC.1
          have hfvs : ∀ s ∈ [(c2.internFVarC d ty).val], s.Wf ∧ s.toExpr.constsResolve env = true := by
            intro s hs; simp at hs; subst hs; exact ⟨hfvW, hfvC⟩
          have hcl1 : hAllBVarClosed [(c2.internFVarC d ty).val] = true := by
            have hbb0 : (c2.internFVarC d ty).val.bvarBound = 0 := by rw [hfvW.bvarBound_eq, hfvE]; rfl
            simp only [hAllBVarClosed, hbb0, Nat.beq_refl, Bool.and_true]
          cases hft : inferIOForallTeleCached fuel ctx (d + 1) body [(c2.internFVarC d ty).val]
              (c2.internFVarC d ty).cache with
          | err => simp only [hft] at h; exact nomatch h
          | ok v pv c3 =>
            simp only [hft] at h
            obtain ⟨hc3, hpvEq, sb, hinfSb, hredSb⟩ :=
              ih.inferIOForallTele (d + 1) body _ _ v pv c3 hbdW heC.2 hfvs hcl1 hc2a hft
            by_cases hpw : pwEqFO pv mb.pw = true
            · simp only [hpw, ↓reduceIte] at h; cases h
              have hpvB : Level.zeronessOf v = mb.pw := by
                rw [← hpvEq]; exact beq_iff_eq.mp (pwEqFO_eq pv mb.pw ▸ hpw)
              refine ⟨.sort _, ?_, ?_, hc3⟩
              · rw [HExpr.toExpr_mkSort]; rfl
              · rw [HExpr.toExpr_mkSort]; rw [hwtyEq] at hredTy
                simp only [List.map_singleton, hfvE, Expr.instantiateList_cons, Expr.instantiateList_nil] at hinfSb
                exact .forallE hinfTy hredTy hinfSb hredSb hpvB
            · simp only [hpw, ↓reduceIte] at h; exact nomatch h
  | lam hh mm ty body mb =>
    obtain ⟨htyW, hbdW⟩ := heW.inv_lam
    have heC0 := heC
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    by_cases htele : (Nat.beq (HExpr.bvarBound (.lam hh mm ty body mb)) 0 &&
        Nat.ble (HExpr.fvarBound (.lam hh mm ty body mb)) d) = true
    · simp only [htele, ↓reduceIte] at h
      obtain ⟨hbb, hfv⟩ := (Bool.and_eq_true ..).mp htele
      have hbb0 : (HExpr.lam hh mm ty body mb).toExpr.bvarBound ≤ 0 := by
        rw [← heW.bvarBound_eq, Nat.eq_of_beq_eq_true hbb]; exact Nat.le_refl 0
      have hfvLe : (HExpr.lam hh mm ty body mb).toExpr.fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep _) (heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hfv)
      obtain ⟨hoW, hoC, hc', rawTy, hinfR, hresEq⟩ :=
        ih.inferIOLamTele d 0 (.lam hh mm ty body mb) [] c out c' heW heC0
          (fun _ hx => nomatch hx) rfl trivial hfvLe hbb0 hc h
      refine ⟨hoW, hoC, ?_, hc'⟩
      rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero] at hinfR
      rw [abstractRange_zero] at hresEq
      rwa [hresEq]
    · simp only [htele, ↓reduceIte] at h
      obtain ⟨hfvEq, hc00⟩ := CheckCache.internFVarC_spec hc d htyW
      have hfvW : (c.internFVarC d ty).val.Wf := by rw [hfvEq]; exact .fvar d htyW
      have hfvE : (c.internFVarC d ty).val.toExpr = .fvar d ty.toExpr := by rw [hfvEq, HExpr.toExpr_mkFVar]
      obtain ⟨hboW, hboE, hc0⟩ := CheckCache.inst1C_spec hc00 hbdW hfvW 0
      have hboC : ((c.internFVarC d ty).cache.inst1C body (c.internFVarC d ty).val 0).val.toExpr.constsResolve env = true := by
        rw [hboE, hfvE]
        have h1 := constsResolve_instantiateList [.fvar d ty.toExpr] body.toExpr 0 heC.2
          (fun x hx => by simp at hx; subst hx; exact heC.1)
        simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
      cases hbt : inferIOCached fuel ctx (d + 1)
          ((c.internFVarC d ty).cache.inst1C body (c.internFVarC d ty).val 0).val
          ((c.internFVarC d ty).cache.inst1C body (c.internFVarC d ty).val 0).cache with
      | err => simp only [hbt] at h; exact nomatch h
      | ok bt c1 =>
        simp only [hbt] at h
        obtain ⟨hbtW, hbtC, hinfBt, hc1⟩ := ih.inferIO (d + 1) _ _ bt c1 hboW hboC hc0 hbt
        rw [hboE, hfvE] at hinfBt
        cases hlpw : hLamPw body with
        | some pwI =>
          simp only [hlpw] at h; rw [hLamPw_eq] at hlpw
          by_cases hpw : pwEqFO mb.pw pwI = true
          · simp only [hpw, ↓reduceIte] at h
            obtain ⟨habsW, habsE, hc2⟩ := CheckCache.abstract1C_spec hc1 hbtW d 0
            obtain ⟨hresEq, hc3⟩ := CheckCache.internForallEC_spec hc2 mb htyW habsW
            cases h
            have habsC : (c1.abstract1C bt d 0).val.toExpr.constsResolve env = true := by
              rw [habsE]; exact constsResolve_abstract1 d bt.toExpr 0 hbtC
            refine ⟨by rw [hresEq]; exact .forallE mb htyW habsW, ?_, ?_, hc3⟩
            · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, heC.1, habsC, Bool.and_self]
            · rw [hresEq, HExpr.toExpr_mkForallE, habsE]
              exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
                (fun h' => nomatch h') (fun h' => nomatch h') hinfBt
                (fun pw' h' => by rw [hlpw] at h'; obtain rfl := Option.some.inj h'; exact beq_iff_eq.mp (pwEqFO_eq mb.pw pwI ▸ hpw))
                (fun h' => by rw [hlpw] at h'; exact nomatch h')
                (fun h' => by rw [hlpw] at h'; exact nomatch h')
                (fun h' => by rw [hlpw] at h'; exact nomatch h')
          · simp only [hpw, ↓reduceIte] at h; exact nomatch h
        | none =>
          simp only [hlpw] at h; rw [hLamPw_eq] at hlpw
          cases hts : hTypeSortPW ctx bt with
          | some pw =>
            simp only [hts] at h
            have htsE := hTypeSortPW_sound hfa hbtC hts
            by_cases hpw : pwEqFO pw mb.pw = true
            · simp only [hpw, ↓reduceIte] at h
              have hpwEq : pw = mb.pw := beq_iff_eq.mp (pwEqFO_eq pw mb.pw ▸ hpw)
              subst hpwEq
              obtain ⟨habsW, habsE, hc2⟩ := CheckCache.abstract1C_spec hc1 hbtW d 0
              obtain ⟨hresEq, hc3⟩ := CheckCache.internForallEC_spec hc2 mb htyW habsW
              cases h
              have habsC : (c1.abstract1C bt d 0).val.toExpr.constsResolve env = true := by
                rw [habsE]; exact constsResolve_abstract1 d bt.toExpr 0 hbtC
              refine ⟨by rw [hresEq]; exact .forallE mb htyW habsW, ?_, ?_, hc3⟩
              · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, heC.1, habsC, Bool.and_self]
              · rw [hresEq, HExpr.toExpr_mkForallE, habsE]
                exact .lamPW (s := .bvar 0) (u := .zero) (fun h' => nomatch h') (fun h' => nomatch h')
                  hinfBt hlpw htsE
            · simp only [hpw, ↓reduceIte] at h; exact nomatch h
          | none =>
            simp only [hts] at h
            cases hbtt : inferIOCached fuel ctx (d + 1) bt c1 with
            | err => simp only [hbtt] at h; exact nomatch h
            | ok btt c2 =>
              simp only [hbtt] at h
              obtain ⟨hbttW, hbttC, hinfBtt, hc2⟩ := ih.inferIO (d + 1) bt c1 btt c2 hbtW hbtC hc1 hbtt
              cases hwb : whnfCached fuel ctx (d + 1) btt c2 with
              | err => simp only [hwb] at h; exact nomatch h
              | ok wb c3 =>
                simp only [hwb] at h
                obtain ⟨_, _, _, hredWb, hc3⟩ := ih.whnf (d + 1) btt c2 wb c3 hbttW hbttC hc2 hwb
                cases hsv : hExprAsSort? wb with
                | none => simp only [hsv] at h; exact nomatch h
                | some vb =>
                  simp only [hsv] at h
                  have hwbEq := hExprAsSort?_eq_some hsv
                  by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                  · simp only [hpw, ↓reduceIte] at h
                    have hpwEq : Level.zeronessOf vb = mb.pw :=
                      beq_iff_eq.mp (pwEqFO_eq (Level.zeronessOf vb) mb.pw ▸ hpw)
                    obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstract1C_spec hc3 hbtW d 0
                    obtain ⟨hresEq, hc5⟩ := CheckCache.internForallEC_spec hc4 mb htyW habsW
                    cases h
                    have habsC : (c3.abstract1C bt d 0).val.toExpr.constsResolve env = true := by
                      rw [habsE]; exact constsResolve_abstract1 d bt.toExpr 0 hbtC
                    refine ⟨by rw [hresEq]; exact .forallE mb htyW habsW, ?_, ?_, hc5⟩
                    · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, heC.1, habsC, Bool.and_self]
                    · rw [hresEq, HExpr.toExpr_mkForallE, habsE]; rw [hwbEq] at hredWb
                      exact .lam (s := .bvar 0) (u := .zero) (fun h' => nomatch h') (fun h' => nomatch h')
                        hinfBt (fun _ h' => by rw [hlpw] at h'; exact nomatch h')
                        (fun _ => hinfBtt) (fun _ => hredWb) (fun _ => hpwEq)
                  · simp only [hpw, ↓reduceIte] at h; exact nomatch h
  | app hh mm f a =>
    dsimp only at h
    by_cases h1 : (!hExprIsApp f) = true
    · rw [ite_eq_left h1] at h
      obtain ⟨hfW, haW⟩ := heW.inv_app
      have heC' := heC
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC'
      cases htf : inferIOCached fuel ctx d f c with
      | err => simp only [htf] at h; exact nomatch h
      | ok tf c1 =>
        simp only [htf] at h
        obtain ⟨htfW, htfC, hinfFn, hc1⟩ := ih.inferIO d f c tf c1 hfW heC'.1 hc htf
        cases hwfS : (if hExprIsForall tf then CacheRes.ok tf c1 else whnfCached fuel ctx d tf c1) with
        | err => simp only [hwfS] at h; exact nomatch h
        | ok wf c2 =>
          simp only [hwfS] at h
          have ⟨hwfW, hwfC, hred, hc2⟩ : wf.Wf ∧ wf.toExpr.constsResolve env = true ∧
              Red env d tf.toExpr wf.toExpr ∧ c2.Ok env := by
            by_cases hfa' : hExprIsForall tf = true
            · rw [ite_eq_left hfa'] at hwfS; cases hwfS; exact ⟨htfW, htfC, .refl, hc1⟩
            · rw [ite_eq_right hfa'] at hwfS
              obtain ⟨w1, w2, _, w3, w4⟩ := ih.whnf d tf c1 wf c2 htfW htfC hc1 hwfS
              exact ⟨w1, w2, w3, w4⟩
          cases hp : hExprAsForall? wf with
          | none => simp only [hp] at h; exact nomatch h
          | some p =>
            simp only [hp] at h
            obtain ⟨hwfEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
            obtain ⟨hpTyW, hpBodyW⟩ := hsubW hwfW
            obtain ⟨hpTyC, hpBodyC⟩ := hsubC env hwfC
            rw [hwfEq] at hred
            have hdone : ∀ (c0 : CheckCache md), c0.Ok env →
                Infer env .io d (.app f.toExpr a.toExpr) (p.body.toExpr.instantiate1 a.toExpr 0) →
                (let ⟨v, cEnd⟩ := c0.inst1C p.body a 0; CacheRes.ok v cEnd) = .ok out c' →
                out.Wf ∧ out.toExpr.constsResolve env = true ∧
                Infer env .io d (HExpr.app hh mm f a).toExpr out.toExpr ∧ c'.Ok env := by
              intro c0 hc0 hinfApp hk
              obtain ⟨hvW, hvE, hcEnd⟩ := CheckCache.inst1C_spec hc0 hpBodyW haW 0
              have hvC : (c0.inst1C p.body a 0).val.toExpr.constsResolve env = true := by
                rw [hvE]
                have h0 := constsResolve_instantiateList [a.toExpr] p.body.toExpr 0 hpBodyC
                  (fun x hx => by simp at hx; subst hx; exact heC'.2)
                simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h0
              have hres : out = (c0.inst1C p.body a 0).val ∧
                  c' = (c0.inst1C p.body a 0).cache := by cases hk; exact ⟨rfl, rfl⟩
              rw [hres.1, hres.2]
              exact ⟨hvW, hvC, by rw [hvE]; exact hinfApp, hcEnd⟩
            by_cases hnev : p.bmeta.pw.isNever = true
            · simp only [hnev, ↓reduceIte] at h
              exact hdone c2 hc2 (.appSkip hinfFn hred hnev) h
            · simp only [hnev, ↓reduceIte] at h
              cases hta : inferIOCached fuel ctx d a c2 with
              | err => simp only [hta] at h; exact nomatch h
              | ok ta c3 =>
                simp only [hta] at h
                obtain ⟨htaW, htaC, hinfA, hc3⟩ := ih.inferIO d a c2 ta c3 haW heC'.2 hc2 hta
                by_cases heq : hexprEqFO ta p.ty = true
                · rw [ite_eq_left heq] at h
                  have hdeT : DefEq env d ta.toExpr p.ty.toExpr := by rw [hexprEqFO_toExpr heq]; exact .refl
                  exact hdone c3 hc3 (.app hinfFn hred hinfA hdeT) h
                · rw [ite_eq_right heq] at h
                  cases hde : defeqCached fuel ctx d true ta p.ty c3 with
                  | err => simp only [hde] at h; exact nomatch h
                  | ok okd c4 =>
                    simp only [hde] at h
                    obtain ⟨hc4, hdeS⟩ := ih.defeq d true ta p.ty c3 okd c4 htaW hpTyW htaC hpTyC hc3 hde
                    cases okd with
                    | false => exact nomatch h
                    | true => exact hdone c4 hc4 (.app hinfFn hred hinfA (hdeS rfl)) h
    · rw [ite_eq_right h1] at h
      by_cases hbb : Nat.beq (HExpr.app hh mm f a).bvarBound 0 = true
      · rw [ite_eq_left hbb] at h
        obtain ⟨hfnW, hargsW, hfnE, hargsE⟩ := hCollectAppSpineArr_spec heW
        have heBB : (HExpr.app hh mm f a).toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
        have hfnC : (hCollectAppSpineArr (.app hh mm f a)).fn.toExpr.constsResolve env = true := by
          rw [hfnE]; exact constsResolve_getAppFn heC
        have hargsAll : ∀ x ∈ (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList,
            x.Wf ∧ x.toExpr.constsResolve env = true ∧ x.toExpr.bvarBound = 0 := by
          intro x hx
          have hmem : x.toExpr ∈ (HExpr.app hh mm f a).toExpr.getAppArgs :=
            List.mem_reverse.mp (hargsE ▸ List.mem_map_of_mem hx)
          exact ⟨hargsW x hx, constsResolve_getAppArgs heC x.toExpr hmem, bvarBound_getAppArgs heBB x.toExpr hmem⟩
        cases htf : inferIOCached fuel ctx d (hCollectAppSpineArr (.app hh mm f a)).fn c with
        | err => simp only [htf] at h; exact nomatch h
        | ok tf c1 =>
          simp only [htf] at h
          obtain ⟨htfW, htfC, hinfFn, hc1⟩ := ih.inferIO d _ c tf c1 hfnW hfnC hc htf
          have hinfFn' : Infer env .io d (hCollectAppSpineArr (.app hh mm f a)).fn.toExpr
              (tf.toExpr.instantiateList ((((hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.drop
                (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).take 0).map HExpr.toExpr) 0) := by
            simp only [List.take_zero, List.map_nil, Expr.instantiateList_nil]; exact hinfFn
          obtain ⟨hoW, hoC, hinfApp, hc'⟩ :=
            ih.inferIOAppSpineArr d _ tf (hCollectAppSpineArr (.app hh mm f a)).argsRev
              (hCollectAppSpineArr (.app hh mm f a)).argsRev.size 0 c1 out c'
              htfW htfC (Nat.le_refl _) hargsAll hinfFn' hc1 h
          have hmk : Expr.mkAppN (hCollectAppSpineArr (.app hh mm f a)).fn.toExpr
              (((hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.take
                (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).reverse.map HExpr.toExpr) =
              (HExpr.app hh mm f a).toExpr := by
            rw [← Array.length_toList, List.take_length, List.map_reverse, hargsE, List.reverse_reverse, hfnE]
            exact Expr.mkAppN_getApp' _
          rw [hmk] at hinfApp
          exact ⟨hoW, hoC, hinfApp, hc'⟩
      · rw [ite_eq_right hbb] at h
        obtain ⟨hfnW, hargsW, hfnE, hargsE⟩ := hCollectAppSpineAcc_spec heW (acc := []) (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hargsE
        have hfnC : (hCollectAppSpineAcc (.app hh mm f a) []).fn.toExpr.constsResolve env = true := by
          rw [hfnE]; exact constsResolve_getAppFn heC
        have hargsC : ∀ x ∈ (hCollectAppSpineAcc (.app hh mm f a) []).args, x.Wf ∧ x.toExpr.constsResolve env = true := by
          intro x hx
          exact ⟨hargsW x hx, constsResolve_getAppArgs heC x.toExpr (hargsE ▸ List.mem_map_of_mem hx)⟩
        cases htf : inferIOCached fuel ctx d (hCollectAppSpineAcc (.app hh mm f a) []).fn c with
        | err => simp only [htf] at h; exact nomatch h
        | ok tf c1 =>
          simp only [htf] at h
          obtain ⟨htfW, htfC, hinfFn, hc1⟩ := ih.inferIO d _ c tf c1 hfnW hfnC hc htf
          have hinfFn' : Infer env .io d (hCollectAppSpineAcc (.app hh mm f a) []).fn.toExpr
              (tf.toExpr.instantiateList (([] : List (HExpr md)).map HExpr.toExpr) 0) := by
            rw [List.map_nil, Expr.instantiateList_nil]; exact hinfFn
          obtain ⟨hoW, hoC, hinfApp, hc'⟩ :=
            ih.inferIOAppSpine d _ tf [] _ c1 out c' htfW htfC (fun _ hx => nomatch hx) hargsC rfl hinfFn' hc1 h
          have hmk : Expr.mkAppN (hCollectAppSpineAcc (.app hh mm f a) []).fn.toExpr
              ((hCollectAppSpineAcc (.app hh mm f a) []).args.map HExpr.toExpr) = (HExpr.app hh mm f a).toExpr := by
            rw [hfnE, hargsE]; exact Expr.mkAppN_getApp' _
          rw [hmk] at hinfApp
          exact ⟨hoW, hoC, hinfApp, hc'⟩
  | proj _ _ sn i pe =>
    have hpeW := heW.inv_proj
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases htpe : inferIOCached fuel ctx d pe c with
    | err => simp only [htpe] at h; exact nomatch h
    | ok tpe c1 =>
      simp only [htpe] at h
      obtain ⟨htpeW, htpeC, hinfPe, hc1⟩ := ih.inferIO d pe c tpe c1 hpeW heC.2 hc htpe
      cases hte : whnfCached fuel ctx d tpe c1 with
      | err => simp only [hte] at h; exact nomatch h
      | ok te c2 =>
        simp only [hte] at h
        obtain ⟨hteW, hteC, _, hredTe, hc2⟩ := ih.whnf d tpe c1 te c2 htpeW htpeC hc1 hte
        obtain ⟨_, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineRev_spec hteW
        cases hhd : hExprAsConst? (hCollectAppSpineRev te).fn with
        | none => simp only [hhd] at h; exact nomatch h
        | some hd =>
          simp only [hhd] at h
          have hfnEq : te.toExpr.getAppFn = .const hd.name hd.levels := by
            rw [← hspFnE]; exact hExprAsConst?_eq_some hhd
          cases hfp : ctx.findProj? hd.name i with
          | none => simp only [hfp] at h; exact nomatch h
          | some entry =>
            simp only [hfp] at h
            by_cases hcond : (keyEqArr hd.name sn &&
                Nat.beq (hCollectAppSpineRev te).argsRev.length entry.numParams &&
                Nat.beq hd.levels.length entry.levelParams.length &&
                entry.fireOk hd.levels) = true
            · simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨⟨hkey, hplen⟩, hulen⟩, hfire⟩ := hcond
              have hsnEq : hd.name = sn := keyEqArr_sound hkey
              subst hsnEq
              have hspAC : ∀ x ∈ (hCollectAppSpineRev te).argsRev, x.toExpr.constsResolve env = true := by
                intro x hx
                exact constsResolve_getAppArgs hteC x.toExpr (List.mem_reverse.mp (hspAE ▸ List.mem_map_of_mem hx))
              obtain ⟨hoW, hoE, hoC, hc'⟩ :=
                hProjEntryTypeAtClosedRevC_spec hfa hwf heC.1 hfp hspAW hpeW hspAC heC.2 hc2 h
              have hfpE : env.findProj? hd.name i = some entry.toProjEntry := by
                have h0 := hfa.findProj_of_isSome i heC.1; rw [hfp] at h0; exact h0.symm
              have hargEq : (hCollectAppSpineRev te).argsRev.reverse.map HExpr.toExpr = te.toExpr.getAppArgs := by
                rw [List.map_reverse, hspAE, List.reverse_reverse]
              have hargLen : te.toExpr.getAppArgs.length = entry.toProjEntry.numParams := by
                rw [← hargEq, List.length_map, List.length_reverse]
                exact Nat.eq_of_beq_eq_true hplen
              have hfireSem : FireSem entry.toProjEntry hd.levels := HProjEntry.fireOk_sound hfire
              rw [hargEq] at hoE
              refine ⟨hoW, hoC, ?_, hc'⟩
              rw [hoE]
              exact .proj hinfPe hredTe hfnEq hfpE hargLen (Nat.eq_of_beq_eq_true hulen) hfireSem
            · simp only [hcond, ↓reduceIte] at h; exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
    exact ih.inferIO d _ c out c' heW heC hc h

private theorem step_inferIOCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      inferIOCached (fuel + 1) ctx d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .io d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro d e c out c' heW heC hc h
  unfold inferIOCached at h
  have hSC := StoreClosed.of_envWF hwf
  have hcompound : ∀ {e0 : HExpr md}, e0.Wf → e0.toExpr.constsResolve env = true →
      (if Nat.ble e0.fvarBound d = true then
        match c.inferIOC.get? e0 with
        | some hit => .ok hit c
        | none =>
          match c.inferC.get? e0 with
          | some hit => .ok hit c
          | none =>
            match inferIOStepCached fuel ctx e0.fvarBound e0 c with
            | .err => .err
            | .ok out0 c1 =>
              if HExpr.fvarBoundLe e0.fvarBound out0 then .ok out0 (c1.setInferIO e0 out0) else .err
      else inferIOStepCached fuel ctx d e0 c) = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .io d e0.toExpr out.toExpr ∧ c'.Ok env := by
    intro e0 he0W he0C h0
    by_cases hble : Nat.ble e0.fvarBound d = true
    · simp only [hble, ↓reduceIte] at h0
      have hfvLe : fvarBoundDeep e0.toExpr ≤ d := he0W.fvarBound_eq ▸ Nat.le_of_ble_eq_true hble
      cases hget1 : c.inferIOC.get? e0 with
      | some hit =>
        simp only [hget1] at h0; cases h0
        obtain ⟨hitW, hinf0, hhitFv, hitC⟩ := ExprCache.get?_sound hc.inferIOOk he0W hget1
        exact ⟨hitW, hitC, Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) hhitFv hinf0, hc⟩
      | none =>
        simp only [hget1] at h0
        cases hget2 : c.inferC.get? e0 with
        | some hit =>
          simp only [hget2] at h0; cases h0
          obtain ⟨hitW, hinf0, hhitFv, hitC⟩ := ExprCache.get?_sound hc.inferOk he0W hget2
          exact ⟨hitW, hitC, Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) hhitFv hinf0.toIO, hc⟩
        | none =>
          simp only [hget2] at h0
          cases hs : inferIOStepCached fuel ctx e0.fvarBound e0 c with
          | err => simp only [hs] at h0; exact nomatch h0
          | ok out0 c1 =>
            simp only [hs] at h0
            obtain ⟨hoW, hoC, hinf0, hc1⟩ := ih.inferIOStep e0.fvarBound e0 c out0 c1 he0W he0C hc hs
            by_cases hleO : HExpr.fvarBoundLe e0.fvarBound out0 = true
            · simp only [hleO, ↓reduceIte] at h0; cases h0
              have hfvOut : fvarBoundDeep out.toExpr ≤ fvarBoundDeep e0.toExpr := by
                rw [← he0W.fvarBound_eq]; exact (hoW.fvarBoundLe_iff e0.fvarBound).mp hleO
              have hinfK : Infer env .io (fvarBoundDeep e0.toExpr) e0.toExpr out.toExpr := by
                rwa [← he0W.fvarBound_eq]
              exact ⟨hoW, hoC, Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvOut hinfK,
                hc1.setInferIO he0W hoW ⟨hinfK, hfvOut, hoC⟩⟩
            · simp only [hleO, ↓reduceIte] at h0; exact nomatch h0
    · simp only [hble, ↓reduceIte] at h0
      exact ih.inferIOStep d e0 c out c' he0W he0C hc h0
  cases e with
  | sort _ _ u =>
    cases h
    refine ⟨.sort _, ?_, ?_, hc⟩
    · rw [HExpr.toExpr_mkSort]; rfl
    · rw [HExpr.toExpr_mkSort]; exact .sort
  | fvar _ _ idx ty =>
    by_cases hlt : Nat.blt idx d = true
    · simp only [hlt, ↓reduceIte] at h; cases h
      exact ⟨heW.inv_fvar, heC, .fvar (Nat.le_of_ble_eq_true hlt), hc⟩
    · simp only [hlt, ↓reduceIte] at h; exact nomatch h
  | const _ _ n us =>
    cases hf : env.find? n with
    | none => simp [HExpr.toExpr, Expr.constsResolve, hf] at heC
    | some ci =>
      obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
      simp only [hcf] at h
      have htow : hci.isTowerEntry = ci.isTowerEntry := hto ▸ hci.toConstInfo_isTowerEntry
      have hcvEq : hci.toConstantVal.toConstantVal = ci.toConstantVal := hto ▸ hci.toConstInfo_toConstantVal
      have hlps : hci.toConstantVal.levelParams = ci.toConstantVal.levelParams :=
        congrArg ConstantVal.levelParams hcvEq
      rw [htow] at h
      cases hte : ci.isTowerEntry with
      | true => simp only [hte, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [hte, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : Nat.beq us.length hci.toConstantVal.levelParams.length = true
        · simp only [hlen, ↓reduceIte] at h
          have hname : hci.toConstantVal.name = n := by
            have h1 := env_find?_name_eq hf
            have h2 : ci.toConstantVal.name = ci.name := by cases ci <;> rfl
            rw [← h2, ← hcvEq] at h1; exact h1
          have hfN : env.find? hci.toConstantVal.name = some ci := by rw [hname]; exact hf
          obtain ⟨hoW, hoE, hoC, hc1⟩ :=
            constTyAtH_spec hwf hc hfN hte hcvEq hwfci.toConstantVal (us := us)
          cases h
          refine ⟨hoW, hoC, ?_, hc1⟩
          rw [hoE]
          exact .const hf hte (by rw [← hlps]; exact Nat.eq_of_beq_eq_true hlen)
        · simp only [hlen, ↓reduceIte] at h; exact nomatch h
  | lit _ _ l =>
    cases l with
    | natVal n =>
      by_cases hnat : ctx.hasNat = true
      · simp only [hnat, ↓reduceIte] at h; cases h
        have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
        refine ⟨.const _ _, ?_, ?_, hc⟩
        · rw [HExpr.toExpr_mkConst]; exact (constsResolve_natLit_of_supported hns).1
        · rw [HExpr.toExpr_mkConst]; exact .natLit hns
      · simp only [hnat, ↓reduceIte] at h; exact nomatch h
    | strVal s =>
      by_cases hstr : ctx.hasStr = true
      · simp only [hstr, ↓reduceIte] at h; cases h
        have hss : strLitSupported env = true := hfa.caps.2.1 ▸ hstr
        refine ⟨.const _ _, ?_, ?_, hc⟩
        · rw [HExpr.toExpr_mkConst]; exact (constsResolve_strLit_of_supported hss).2.1
        · rw [HExpr.toExpr_mkConst]; exact .strLit hss
      · simp only [hstr, ↓reduceIte] at h; exact nomatch h
  | letE _ _ _ _ _ _ | bvar _ _ _ => exact nomatch h
  | forallE _ _ _ _ _ | lam _ _ _ _ _ | app _ _ _ _ | proj _ _ _ _ _ =>
    exact hcompound heW heC h

/-! ### Batch 2C Helpers -/

private theorem fvarBoundDeep_unfoldDefinition {md : Mode} {env : Env md} (hSC : StoreClosed env)
    {d : Nat} {e e' : Expr md} (hu : unfoldDefinition env e = some e')
    (he : fvarBoundDeep e ≤ d) : fvarBoundDeep e' ≤ d := by
  unfold unfoldDefinition at hu
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at hu; dsimp only at hu
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some ci =>
      rw [hf] at hu
      cases ci with
      | defnInfo cv val hint =>
        dsimp only at hu
        by_cases hlen : us.length = cv.levelParams.length
        · rw [ite_eq_left hlen] at hu
          obtain rfl := Option.some.inj hu
          apply fvarBoundDeep_mkAppN_le
          · rw [fvarBoundDeep_instLevelParams, fvarBoundDeep_of_hasFvar_false val (hSC.defn hf)]
            exact Nat.zero_le d
          · intro a ha; exact fvarBoundDeep_getAppArgs_le he a ha
        · rw [ite_eq_right hlen] at hu; exact nomatch hu
      | _ => exact nomatch hu
  | _ => rw [hfn] at hu; exact nomatch hu

private theorem fvarBoundDeep_hNatAddLit {md : Mode} (b : HExpr md) (k : Nat) :
    fvarBoundDeep (hNatAddLit b k).toExpr ≤ fvarBoundDeep b.toExpr := by
  unfold hNatAddLit
  by_cases h0 : Nat.beq k 0 = true
  · rw [ite_eq_left h0]; exact Nat.le_refl _
  · rw [ite_eq_right h0, HExpr.toExpr_mkApp, HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, HExpr.toExpr_mkLit]
    simp only [fvarBoundDeep, Nat.zero_max, Nat.max_zero]; exact Nat.le_refl _

private theorem fvarBoundDeep_hNatAddSuccStep {md : Mode} {ctx : FinalHEnv md} {d : Nat}
    {e out : HExpr md} (h : hNatAddSuccStep ctx e = some out) (he : fvarBoundDeep e.toExpr ≤ d) :
    fvarBoundDeep out.toExpr ≤ d := by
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
                by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                · rw [ite_eq_left hcond] at h; obtain rfl := Option.some.inj h
                  rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst]
                  simp only [fvarBoundDeep, Nat.zero_max]
                  simp only [HExpr.toExpr, fvarBoundDeep, Nat.max_le] at he
                  exact Nat.le_trans (fvarBoundDeep_hNatAddLit b k) he.1.2
                · rw [ite_eq_right hcond] at h; exact nomatch h
              · rw [ite_eq_right hc] at h; exact nomatch h
          | strVal _ => exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

private theorem fvarBoundDeep_hStrLitWhnfStep {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) (s : String) {c : CheckCache md}
    (hc : c.Ok env) :
    match (hStrLitWhnfStep ctx s c).1 with
    | .cont e' => fvarBoundDeep e'.toExpr ≤ 0
    | .done e' => fvarBoundDeep e'.toExpr ≤ 0 := by
  unfold hStrLitWhnfStep
  by_cases hs : ctx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : strLitSupported env = true := hfa.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := md) s).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := md) s).toExpr = strLitToConstructor s := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, strLitToConstructorFO_eq]
    have heC : (hStrLitToCtor (md := md) s).toExpr.constsResolve env = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup s
    have he0 : fvarBoundDeep (hStrLitToCtor (md := md) s).toExpr ≤ 0 := by
      rw [heE, fvarBoundDeep_strLitToConstructor]; exact Nat.le_refl 0
    obtain ⟨_, hunf⟩ := hUnfoldDefinition_spec hfa hwf heW heC hc
    cases hu : hUnfoldDefinition ctx (hStrLitToCtor s) c with
    | mk uOpt c1 =>
      dsimp only; rw [hu] at hunf ⊢; dsimp only
      cases uOpt with
      | some eStr' =>
        obtain ⟨_, _, _, hfv⟩ := hunf eStr' rfl
        exact Nat.le_trans hfv he0
      | none => exact he0
  · rw [ite_eq_right hs]; dsimp only [HExpr.toExpr_mkLit, fvarBoundDeep]; exact Nat.le_refl 0

private theorem clampDepth_lt_spec {md : Mode} {d : Nat} {e : HExpr md}
    (heW : e.Wf) (hlt : Nat.blt (HExpr.clampDepth d e) d = true) :
    HExpr.clampDepth d e ≤ d ∧ HExpr.clampDepth d e = fvarBoundDeep e.toExpr := by
  refine ⟨Nat.le_of_lt (Nat.le_of_ble_eq_true hlt), ?_⟩
  unfold HExpr.clampDepth at hlt ⊢
  dsimp only at hlt ⊢
  by_cases hd0 : Nat.beq d 0 = true
  · rw [ite_eq_left hd0] at hlt
    have := Nat.eq_of_beq_eq_true hd0; subst this
    exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_ble_eq_true hlt))
  · rw [ite_eq_right hd0] at hlt ⊢
    by_cases hbl : Nat.blt e.fvarBound d = true
    · rw [ite_eq_left hbl, heW.fvarBound_eq]
    · rw [ite_eq_right hbl] at hlt
      exact False.elim (Nat.lt_irrefl d (Nat.le_of_ble_eq_true hlt))

private theorem list_getD_eq_getElem {α : Type _} :
    ∀ (xs : List α) (i : Nat) (d : α) (hi : i < xs.length), xs.getD i d = xs[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, hi => list_getD_eq_getElem xs i d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_reverse_projH {md : Mode} {argsRev : List (HExpr md)} {nP nF i : Nat}
    (hlen : argsRev.length = nP + nF) (hi : i < nF) :
    argsRev.getD (nF - 1 - i) HExpr.dummy ∈ argsRev ∧
    (argsRev.getD (nF - 1 - i) HExpr.dummy).toExpr =
      (argsRev.reverse.map HExpr.toExpr).getD (nP + i) (.bvar 0) := by
  have hlt1 : nF - 1 - i < argsRev.length := by omega
  have hlt2 : nP + i < (argsRev.reverse.map HExpr.toExpr).length := by
    rw [List.length_map, List.length_reverse]; omega
  refine ⟨?_, ?_⟩
  · rw [list_getD_eq_getElem _ _ _ hlt1]; exact List.getElem_mem hlt1
  · rw [list_getD_eq_getElem _ _ _ hlt1, list_getD_eq_getElem _ _ _ hlt2,
      List.getElem_map, List.getElem_reverse]
    congr 1; congr 1; omega

private theorem match_iotaPrep_eq {md : Mode} {x : IotaPrepRes md}
    {fErr : CacheOptRes md} {fNone : CheckCache md → CacheOptRes md}
    {fSome : HIotaMajorHit md → CheckCache md → CacheOptRes md} {y : CacheOptRes md}
    (h : (match x with | .err => fErr | .ok none c => fNone c | .ok (some hit) c => fSome hit c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok none c ∧ fNone c = y) ∨
    (∃ hit c, x = .ok (some hit) c ∧ fSome hit c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok o c => cases o with
    | none => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | some hit => exact Or.inr (Or.inr ⟨hit, c, rfl, h⟩)

private theorem match_boolRes_opt_eq {md : Mode} {x : CacheBoolRes md}
    {fErr : CacheOptRes md} {fF fT : CheckCache md → CacheOptRes md} {y : CacheOptRes md}
    (h : (match x with | .err => fErr | .ok false c => fF c | .ok true c => fT c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok false c ∧ fF c = y) ∨
    (∃ c, x = .ok true c ∧ fT c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok b c => cases b with
    | false => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | true => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem match_cacheRes_res_eq {md : Mode} {x : CacheRes md}
    {fErr : CacheRes md} {fOk : HExpr md → CheckCache md → CacheRes md} {y : CacheRes md}
    (h : (match x with | .err => fErr | .ok e c => fOk e c) = y) :
    (x = .err ∧ fErr = y) ∨ (∃ e c, x = .ok e c ∧ fOk e c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok e c => exact Or.inr ⟨e, c, rfl, h⟩

private theorem match_optRes_res_eq {md : Mode} {x : CacheOptRes md}
    {fErr : CacheRes md} {fS : HExpr md → CheckCache md → CacheRes md}
    {fN : CheckCache md → CacheRes md} {y : CacheRes md}
    (h : (match x with | .err => fErr | .ok (some e) c => fS e c | .ok none c => fN c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ e c, x = .ok (some e) c ∧ fS e c = y) ∨
    (∃ c, x = .ok none c ∧ fN c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok o c => cases o with
    | some e => exact Or.inr (Or.inl ⟨e, c, rfl, h⟩)
    | none => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem match_boolRes_res_eq {md : Mode} {x : CacheBoolRes md}
    {fErr : CacheRes md} {fT fF : CheckCache md → CacheRes md} {y : CacheRes md}
    (h : (match x with | .err => fErr | .ok true c => fT c | .ok false c => fF c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok true c ∧ fT c = y) ∨
    (∃ c, x = .ok false c ∧ fF c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok b c => cases b with
    | true => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | false => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem match_boolRes_res_ft_eq {md : Mode} {x : CacheBoolRes md}
    {fErr : CacheRes md} {fF fT : CheckCache md → CacheRes md} {y : CacheRes md}
    (h : (match x with | .err => fErr | .ok false c => fF c | .ok true c => fT c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok false c ∧ fF c = y) ∨
    (∃ c, x = .ok true c ∧ fT c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok b c => cases b with
    | false => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | true => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem match_rescuePlan_eq {md : Mode} {x : HRescuePlan md}
    {fN : CacheRes md}
    {fK : HRecRule md → HConstantVal md → Nat → Key md → CacheRes md}
    {fE : HRecRule md → HConstantVal md → Key md → HConstantVal md → IndCaps md → CacheRes md}
    {fA : HRecRule md → HConstantVal md → Nat → CacheRes md}
    {y : CacheRes md}
    (h : (match x with
      | .none => fN
      | .k rl cvj cnP T => fK rl cvj cnP T
      | .eta rl cvj T cvT caps => fE rl cvj T cvT caps
      | .andR rl cvj cnP => fA rl cvj cnP) = y) :
    (x = .none ∧ fN = y) ∨
    (∃ rl cvj cnP T, x = .k rl cvj cnP T ∧ fK rl cvj cnP T = y) ∨
    (∃ rl cvj T cvT caps, x = .eta rl cvj T cvT caps ∧ fE rl cvj T cvT caps = y) ∨
    (∃ rl cvj cnP, x = .andR rl cvj cnP ∧ fA rl cvj cnP = y) := by
  cases x with
  | none => exact Or.inl ⟨rfl, h⟩
  | k rl cvj cnP T => exact Or.inr (Or.inl ⟨rl, cvj, cnP, T, rfl, h⟩)
  | eta rl cvj T cvT caps => exact Or.inr (Or.inr (Or.inl ⟨rl, cvj, T, cvT, caps, rfl, h⟩))
  | andR rl cvj cnP => exact Or.inr (Or.inr (Or.inr ⟨rl, cvj, cnP, rfl, h⟩))

private theorem match_optConstHead_eq {md : Mode} {x : Option (HConstHead md)}
    {fN : CacheRes md} {fS : HConstHead md → CacheRes md} {y : CacheRes md}
    (h : (match x with | none => fN | some hd => fS hd) = y) :
    (x = none ∧ fN = y) ∨ (∃ hd, x = some hd ∧ fS hd = y) := by
  cases x with
  | none => exact Or.inl ⟨rfl, h⟩
  | some hd => exact Or.inr ⟨hd, rfl, h⟩

private theorem match_cacheRes_iotaPrep_eq {md : Mode} {x : CacheRes md}
    {fErr : IotaPrepRes md} {fOk : HExpr md → CheckCache md → IotaPrepRes md} {y : IotaPrepRes md}
    (h : (match x with | .err => fErr | .ok e c => fOk e c) = y) :
    (x = .err ∧ fErr = y) ∨ (∃ e c, x = .ok e c ∧ fOk e c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok e c => exact Or.inr ⟨e, c, rfl, h⟩

private theorem match_optMR_iotaPrep_eq {md : Mode} {x : Option (HIotaMajorRule md)}
    {fS : HIotaMajorRule md → IotaPrepRes md} {fN : IotaPrepRes md} {y : IotaPrepRes md}
    (h : (match x with | some mr => fS mr | none => fN) = y) :
    (∃ mr, x = some mr ∧ fS mr = y) ∨ (x = none ∧ fN = y) := by
  cases x with
  | some mr => exact Or.inl ⟨mr, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

private theorem match_optExpr_iotaPrep_eq {md : Mode} {x : Option (HExpr md)}
    {fS : HExpr md → IotaPrepRes md} {fN : IotaPrepRes md} {y : IotaPrepRes md}
    (h : (match x with | some e => fS e | none => fN) = y) :
    (∃ e, x = some e ∧ fS e = y) ∨ (x = none ∧ fN = y) := by
  cases x with
  | some e => exact Or.inl ⟨e, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

private theorem match_boolRes_ft_eq {md : Mode} {x : CacheBoolRes md}
    {fErr : CacheBoolRes md} {fF fT : CheckCache md → CacheBoolRes md} {y : CacheBoolRes md}
    (h : (match x with | .err => fErr | .ok false c => fF c | .ok true c => fT c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok false c ∧ fF c = y) ∨
    (∃ c, x = .ok true c ∧ fT c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok b c => cases b with
    | false => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | true => exact Or.inr (Or.inr ⟨c, rfl, h⟩)

private theorem findRecRuleByCtor_eq_find? {md : Mode} (cj : Key md) :
    ∀ rules : List (RecRule md),
      findRecRuleByCtor cj rules = rules.find? (fun r' => r'.ctor == cj)
  | [] => rfl
  | r :: rest => by
    simp only [findRecRuleByCtor, keyEqFO_eq, List.find?_cons]
    cases r.ctor == cj with
    | true => rfl
    | false => exact findRecRuleByCtor_eq_find? cj rest

private theorem findRecRuleByCtor_ctor_eq {md : Mode} {cj : Key md} :
    ∀ {rs : List (RecRule md)} {rl : RecRule md}, findRecRuleByCtor cj rs = some rl → rl.ctor = cj
  | [], _, h => nomatch h
  | r :: rest, rl, h => by
    unfold findRecRuleByCtor at h
    by_cases heq : keyEqFO r.ctor cj = true
    · rw [ite_eq_left heq] at h; obtain rfl := Option.some.inj h; exact keyEqFO_sound heq
    · rw [ite_eq_right heq] at h; exact findRecRuleByCtor_ctor_eq h

private theorem hRecRule_compareParams_eq {md : Mode} (rl : HRecRule md) :
    rl.toRecRule.compareParams = rl.compareParams := by
  cases rl with | mk _ _ _ fire _ _ _ _ => cases fire <;> rfl

private theorem constsResolve_instSpine {md : Mode} {env : Env md} :
    ∀ (args : List (Expr md)) (k : Nat) (e : Expr md),
      e.constsResolve env = true →
      (∀ a ∈ args, a.constsResolve env = true) →
      (Expr.instSpine args k e).constsResolve env = true
  | [], _, _, he, _ => he
  | a :: rest, k, e, he, hargs =>
    constsResolve_instSpine rest (k - 1) (e.instantiate1 a k)
      (Expr.constsResolve_instantiate1_gen (hargs a (List.mem_cons_self ..)) k he)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem majorToCtorCached_succ {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (depth : Nat) (rules : List (HRecRule md)) (major : HExpr md) (cache : CheckCache md) :
    majorToCtorCached (fuel + 1) ctx depth rules major cache =
    (match hRescuePlan ctx rules major with
    | .none => .ok major cache
    | .k rl cvj cnP T =>
      match inferIOCached fuel ctx depth major cache with
      | .err => .err
      | .ok tm c1 =>
        match whnfCached fuel ctx depth tm c1 with
        | .err => .err
        | .ok tmaj c2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major c2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                Nat.ble cnP sp.args.length then
              let kArgs := sp.args.take cnP
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major c2
              else
                let ⟨wsOk, c2w⟩ := hExprListWscopedC depth kArgs c2
                if !wsOk then .ok major c2w
                else
                  let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major kArgs c2w
                  if !subOk then .ok major c2s
                  else
                    let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                    match iotaCertsSpineCached fuel ctx depth false ctorTy [] kArgs c2a with
                    | .err => .err
                    | .ok false c3 => .ok major c3
                    | .ok true c3 =>
                      match inferIOCached fuel ctx depth fab c3 with
                      | .err => .err
                      | .ok tf c4 =>
                        match defeqCached fuel ctx depth true tmaj tf c4 with
                        | .err => .err
                        | .ok false c5 => .ok major c5
                        | .ok true c5 =>
                          match proofIrrelCached fuel ctx depth fab major c5 with
                          | .err => .err
                          | .ok true c6 => .ok fab c6
                          | .ok false c6 => .ok major c6
            else .ok major c2
    | .eta rl cvj T cvT caps =>
      match inferIOCached fuel ctx depth major cache with
      | .err => .err
      | .ok tm c1 =>
        match whnfCached fuel ctx depth tm c1 with
        | .err => .err
        | .ok tmaj c2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major c2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (hTowerSlotsAll ctx T caps.etaFields || hRecSlotsAll ctx T caps.etaFields) then
              let fabArgs := hEtaFabArgsE ctx T hd.levels sp.args major caps.etaFields
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major c2
              else
                let ⟨majOk, c2m⟩ :=
                  if Nat.beq caps.etaFields 0 then ⟨true, c2⟩ else hWscopedC depth major c2
                if !majOk then .ok major c2m
                else
                  let ⟨wsOk, c2w⟩ := hExprListWscopedC depth sp.args c2m
                  if !wsOk then .ok major c2w
                  else
                    let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major sp.args c2w
                    if !subOk then .ok major c2s
                    else
                      let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                      match iotaCertsSpineCached fuel ctx depth false ctorTy [] fabArgs c2a with
                      | .err => .err
                      | .ok false c3 => .ok major c3
                      | .ok true c3 =>
                        match structEtaCertWithCached fuel ctx depth fab major tmaj c3 with
                        | .err => .err
                        | .ok true c4 => .ok fab c4
                        | .ok false c4 =>
                          if Nat.beq caps.etaFields 0 then
                            match proofIrrelCached fuel ctx depth fab major c4 with
                            | .err => .err
                            | .ok true c5 => .ok fab c5
                            | .ok false c5 => .ok major c5
                          else .ok major c4
            else .ok major c2
    | .andR rl cvj cnP =>
      match inferIOCached fuel ctx depth major cache with
      | .err => .err
      | .ok tm c1 =>
        match whnfCached fuel ctx depth tm c1 with
        | .err => .err
        | .ok tmaj c2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major c2
          | some hd =>
            if keyEqArr hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                hAndRescueSlots ctx rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major c2
              else
                let ⟨majOk, c2m⟩ := hWscopedC depth major c2
                if !majOk then .ok major c2m
                else
                  let ⟨wsOk, c2w⟩ := hExprListWscopedC depth sp.args c2m
                  if !wsOk then .ok major c2w
                  else
                    let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major sp.args c2w
                    if !subOk then .ok major c2s
                    else
                      let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                      match iotaCertsSpineCached fuel ctx depth false ctorTy [] fabArgs c2a with
                      | .err => .err
                      | .ok false c3 => .ok major c3
                      | .ok true c3 =>
                        match inferIOCached fuel ctx depth fab c3 with
                        | .err => .err
                        | .ok tf c4 =>
                          match defeqCached fuel ctx depth true tmaj tf c4 with
                          | .err => .err
                          | .ok false c5 => .ok major c5
                          | .ok true c5 =>
                            match proofIrrelCached fuel ctx depth fab major c5 with
                            | .err => .err
                            | .ok true c6 => .ok fab c6
                            | .ok false c6 => .ok major c6
            else .ok major c2) := rfl

private theorem step_majorToCtorCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (ih : CoreCachedSound env ctx fuel) :
    ∀ d recName cv mI rP rules major c out c',
      env.find? recName = some (.recInfo cv mI rP (rules.map HRecRule.toRecRule)) →
      major.Wf → major.toExpr.constsResolve env = true → c.Ok env →
      majorToCtorCached (fuel + 1) ctx d rules major c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep major.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d major.toExpr out.toExpr ∧ c'.Ok env := by
  intro d recName cv mI rP rules major c out c' hrec hmajW hmajC hc h
  rw [majorToCtorCached_succ] at h
  have hrcL : ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true := fun rl hmem =>
    RecCtorsResolved.of_find hrc hrec rl.toRecRule (List.mem_map_of_mem hmem)
  have hplan := hRescuePlan_sound hfa hwf hrcL (major := major)
  rcases match_rescuePlan_eq h with ⟨_, h1⟩ | ⟨rl, cvj, cnP, T, hpl, h1⟩ |
      ⟨rl, cvj, T, cvT, caps, hpl, h1⟩ | ⟨rl, cvj, cnP, hpl, h1⟩
  · cases h1; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc⟩
  · clear h; have h := h1; clear h1
    obtain ⟨cnF, tus, cvT, caps, rfl, hk, hfc, hcvjW, hpi, hfT⟩ := hplan.1 rl cvj cnP T hpl
    rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tm, c1, htm, h⟩
    · exact nomatch h
    · obtain ⟨htmW, htmC, hinfM, hc1⟩ := ih.inferIO d major c tm c1 hmajW hmajC hc htm
      rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tmaj, c2, hwtm, h⟩
      · exact nomatch h
      · obtain ⟨htmajW, htmajC, _, hredTm, hc2⟩ := ih.whnf d tm c1 tmaj c2 htmW htmC hc1 hwtm
        obtain ⟨_, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineAcc_spec htmajW (acc := []) (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hspAE
        rcases match_optConstHead_eq h with ⟨_, h⟩ | ⟨hd, hhd, h⟩
        · cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
        · have hfn : tmaj.toExpr.getAppFn = .const hd.name hd.levels := by
            rw [← hspFnE]; exact hExprAsConst?_eq_some hhd
          by_cases hc1cond : (keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
              Nat.ble cnP (hCollectAppSpineAcc tmaj []).args.length) = true
          · rw [ite_eq_left hc1cond] at h
            simp only [Bool.and_eq_true] at hc1cond
            obtain ⟨⟨hTT0, hlps0⟩, hleB⟩ := hc1cond
            have hTT : hd.name = T := keyEqArr_sound hTT0
            have hlps : cvj.levelParams.length = hd.levels.length := Nat.eq_of_beq_eq_true hlps0
            have hle : cnP ≤ tmaj.toExpr.getAppArgs.length := by
              rw [← hspAE, List.length_map]; exact Nat.le_of_ble_eq_true hleB
            rw [hTT] at hfn
            let kArgs := (hCollectAppSpineAcc tmaj []).args.take cnP
            let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
            have hkArgsW : ∀ a ∈ kArgs, a.Wf := fun a ha => hspAW a (List.mem_of_mem_take ha)
            have hkArgsC : ∀ a ∈ kArgs, a.toExpr.constsResolve env = true := fun a ha =>
              constsResolve_getAppArgs htmajC a.toExpr (hspAE ▸ List.mem_map_of_mem (List.mem_of_mem_take ha))
            obtain ⟨hfabW, hfabE⟩ := hMkAppN_spec (HExpr.Wf.const rl.ctor hd.levels) hkArgsW
            rw [HExpr.toExpr_mkConst] at hfabE
            have hfabE' : fab.toExpr = Expr.mkAppN (.const rl.ctor hd.levels) (tmaj.toExpr.getAppArgs.take cnP) := by
              rw [hfabE, ← hspAE, List.map_take]
            have hfabC : fab.toExpr.constsResolve env = true := by
              rw [hfabE]
              exact constsResolve_mkAppN _ _ (by simp [Expr.constsResolve, hfc])
                (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hkArgsC a ha)
            by_cases hlbN : (!HExpr.looseBVarsBounded 0 fab) = true
            · rw [ite_eq_left hlbN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
            · rw [ite_eq_right hlbN] at h
              have hlb : fab.toExpr.looseBVarsBounded 0 = true := by
                rw [← hfabW.looseBVarsBounded_eq]
                cases h0 : HExpr.looseBVarsBounded 0 fab with
                | true => rfl
                | false => rw [h0] at hlbN; exact absurd rfl hlbN
              obtain ⟨hwsS, hc2w⟩ := hExprListWscopedC_sound hc2 hkArgsW (d := d)
              split at h; rename_i wsOk c2w hwsR
              rw [hwsR] at hwsS hc2w
              by_cases hwsN : (!wsOk) = true
              · rw [ite_eq_left hwsN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2w⟩
              · rw [ite_eq_right hwsN] at h
                have hwsT : wsOk = true := by cases wsOk; exact absurd rfl hwsN; rfl
                obtain ⟨hsubS, hc2s⟩ := hExprListFvarLeavesSubC_sound hc2w hmajW hkArgsW
                split at h; rename_i subOk c2s hsubR
                rw [hsubR] at hsubS hc2s
                by_cases hsubN : (!subOk) = true
                · rw [ite_eq_left hsubN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2s⟩
                · rw [ite_eq_right hsubN] at h
                  have hsubT : subOk = true := by cases subOk; exact absurd rfl hsubN; rfl
                  have hws : fab.toExpr.wscopedB d = true := by
                    rw [hfabE]
                    exact wscopedB_mkAppN d _ (.const rl.ctor hd.levels) (by simp [Expr.wscopedB])
                      (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hwsS hwsT a ha)
                  have hlv : fab.toExpr.fvarLeaves.all (fun l => major.toExpr.fvarLeaves.contains l) = true := by
                    apply fvarLeaves_all_contains_of_sub
                    intro l hl; rw [hfabE] at hl
                    rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with hconst | ⟨x, hx, hlx⟩
                    · simp [Expr.fvarLeaves] at hconst
                    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                      exact hsubS hsubT a ha l hlx
                  have hcvjName : cvj.name = rl.ctor := env_find?_name_eq hfc
                  have hfcN : env.find? cvj.name = some (.ctorInfo cvj.toConstantVal cnP cnF) := by
                    rw [hcvjName]; exact hfc
                  obtain ⟨hctW, hctE, hctC, hc2a⟩ :=
                    constTyAtH_spec hwf hc2s hfcN rfl rfl hcvjW (us := hd.levels)
                  split at h; rename_i ctorTy c2a hpct
                  rw [hpct] at hctW hctE hctC hc2a; dsimp only at hctW hctE hctC hc2a
                  rcases match_boolRes_res_ft_eq h with ⟨_, h⟩ | ⟨c3, hic, h⟩ | ⟨c3, hic, h⟩
                  · exact nomatch h
                  · obtain ⟨hc3, _⟩ := ih.iotaCertsSpine d false ctorTy [] kArgs c2a false c3
                      hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) (fun a ha => ⟨hkArgsW a ha, hkArgsC a ha⟩) rfl hc2a hic
                    cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc3⟩
                  · obtain ⟨hc3, hcerts0⟩ := ih.iotaCertsSpine d false ctorTy [] kArgs c2a true c3
                      hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) (fun a ha => ⟨hkArgsW a ha, hkArgsC a ha⟩) rfl hc2a hic
                    rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tf, c4, htf, h⟩
                    · exact nomatch h
                    · obtain ⟨htfW, htfC, hinfF, hc4⟩ := ih.inferIO d fab c3 tf c4 hfabW hfabC hc3 htf
                      rcases match_boolRes_res_ft_eq h with ⟨_, h⟩ | ⟨c5, hde, h⟩ | ⟨c5, hde, h⟩
                      · exact nomatch h
                      · obtain ⟨hc5, _⟩ := ih.defeq d true tmaj tf c4 false c5 htmajW htfW htmajC htfC hc4 hde
                        cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc5⟩
                      · obtain ⟨hc5, hdeS⟩ := ih.defeq d true tmaj tf c4 true c5 htmajW htfW htmajC htfC hc4 hde
                        rcases match_boolRes_res_eq h with ⟨_, h⟩ | ⟨c6, hpi', h⟩ | ⟨c6, hpi', h⟩
                        · exact nomatch h
                        · obtain ⟨hc6, hpiS⟩ := ih.proofIrrel d fab major c5 true c6 hfabW hmajW hfabC hmajC hc5 hpi'
                          cases h
                          have hcerts := hcerts0 rfl
                          rw [List.map_nil, Expr.instantiateList_nil, hctE] at hcerts
                          simp only [kArgs, List.map_take, hspAE] at hcerts
                          refine ⟨hfabW, hfabC, fun _ => fvarBoundDeep_le_of_wscopedB _ hws, ?_, hc6⟩
                          exact .rescueK hrec hk hfc hpi hfT hinfM hredTm hfn hlps hle
                            hfabE' hws hlb hlv hcerts hinfF (hdeS rfl) (hpiS rfl)
                        · obtain ⟨hc6, _⟩ := ih.proofIrrel d fab major c5 false c6 hfabW hmajW hfabC hmajC hc5 hpi'
                          cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc6⟩
          · rw [ite_eq_right hc1cond] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
  · clear h; have h := h1; clear h1
    obtain ⟨cnP, cnF, tus, rfl, heta, hfc, hcvjW, hpi, hfT, hcvTW⟩ := hplan.2.1 rl cvj T cvT caps hpl
    rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tm, c1, htm, h⟩
    · exact nomatch h
    · obtain ⟨htmW, htmC, hinfM, hc1⟩ := ih.inferIO d major c tm c1 hmajW hmajC hc htm
      rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tmaj, c2, hwtm, h⟩
      · exact nomatch h
      · obtain ⟨htmajW, htmajC, _, hredTm, hc2⟩ := ih.whnf d tm c1 tmaj c2 htmW htmC hc1 hwtm
        obtain ⟨_, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineAcc_spec htmajW (acc := []) (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hspAE
        rcases match_optConstHead_eq h with ⟨_, h⟩ | ⟨hd, hhd, h⟩
        · cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
        · have hfn : tmaj.toExpr.getAppFn = .const hd.name hd.levels := by
            rw [← hspFnE]; exact hExprAsConst?_eq_some hhd
          by_cases hc2cond : (keyEqArr hd.name T && Nat.beq (hCollectAppSpineAcc tmaj []).args.length caps.etaParams &&
              Nat.beq hd.levels.length cvT.levelParams.length &&
              capsNeverZeroFO cvT.levelParams hd.levels caps &&
              (hTowerSlotsAll ctx T caps.etaFields || hRecSlotsAll ctx T caps.etaFields)) = true
          · rw [ite_eq_left hc2cond] at h
            simp only [Bool.and_eq_true] at hc2cond
            obtain ⟨⟨⟨⟨hTT0, hplen0⟩, husl0⟩, hnz0⟩, hslots0⟩ := hc2cond
            have hTT : hd.name = T := keyEqArr_sound hTT0
            have hplen : tmaj.toExpr.getAppArgs.length = caps.etaParams := by
              rw [← hspAE, List.length_map]; exact Nat.eq_of_beq_eq_true hplen0
            have husl : hd.levels.length = cvT.levelParams.length := Nat.eq_of_beq_eq_true husl0
            have hnz : capsNeverZero cvT.levelParams hd.levels caps = true := capsNeverZeroFO_eq .. ▸ hnz0
            have hTis : (env.find? T).isSome = true := by rw [hfT]; rfl
            have hslots : (towerSlotsAll env T caps.etaFields || recSlotsAll env T caps.etaFields) = true := by
              rw [← hTowerSlotsAll_eq hfa hTis, ← hRecSlotsAll_eq hfa hTis]; exact hslots0
            rw [hTT] at hfn
            have hspAC : ∀ a ∈ (hCollectAppSpineAcc tmaj []).args, a.toExpr.constsResolve env = true := fun a ha =>
              constsResolve_getAppArgs htmajC a.toExpr (hspAE ▸ List.mem_map_of_mem ha)
            let fabArgs := hEtaFabArgsE ctx T hd.levels (hCollectAppSpineAcc tmaj []).args major caps.etaFields
            let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
            obtain ⟨hfabArgsWC, hfabArgsE⟩ := hEtaFabArgsE_spec hfa hTis hspAW hmajW hspAC hmajC hslots (ust := hd.levels)
            rw [hspAE] at hfabArgsE
            obtain ⟨hfabW, hfabE⟩ := hMkAppN_spec (HExpr.Wf.const rl.ctor hd.levels) (fun a ha => (hfabArgsWC a ha).1)
            rw [HExpr.toExpr_mkConst] at hfabE
            have hfabE' : fab.toExpr = Expr.mkAppN (.const rl.ctor hd.levels)
                (etaFabArgsE env T hd.levels tmaj.toExpr.getAppArgs major.toExpr caps.etaFields) := by
              rw [hfabE, hfabArgsE]
            have hfabC : fab.toExpr.constsResolve env = true := by
              rw [hfabE]
              exact constsResolve_mkAppN _ _ (by simp [Expr.constsResolve, hfc])
                (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hfabArgsWC a ha).2)
            by_cases hlbN : (!HExpr.looseBVarsBounded 0 fab) = true
            · rw [ite_eq_left hlbN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
            · rw [ite_eq_right hlbN] at h
              have hlb : fab.toExpr.looseBVarsBounded 0 = true := by
                rw [← hfabW.looseBVarsBounded_eq]
                cases h0 : HExpr.looseBVarsBounded 0 fab with
                | true => rfl
                | false => rw [h0] at hlbN; exact absurd rfl hlbN
              split at h; rename_i majOk c2m hmajR
              have ⟨hmajOkS, hc2m⟩ : (majOk = true → caps.etaFields = 0 ∨ major.toExpr.wscopedB d = true) ∧ c2m.Ok env := by
                by_cases hz : Nat.beq caps.etaFields 0 = true
                · rw [ite_eq_left hz] at hmajR; cases hmajR; exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true hz), hc2⟩
                · rw [ite_eq_right hz] at hmajR
                  obtain ⟨hwS, hc2m⟩ := hWscopedC_sound hc2 hmajW (d := d)
                  rw [hmajR] at hwS hc2m; exact ⟨fun ht => Or.inr (hwS ht), hc2m⟩
              by_cases hmajN : (!majOk) = true
              · rw [ite_eq_left hmajN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2m⟩
              · rw [ite_eq_right hmajN] at h
                have hmajT : majOk = true := by cases majOk; exact absurd rfl hmajN; rfl
                obtain ⟨hwsS, hc2w⟩ := hExprListWscopedC_sound hc2m hspAW (d := d)
                split at h; rename_i wsOk c2w hwsR
                rw [hwsR] at hwsS hc2w
                by_cases hwsN : (!wsOk) = true
                · rw [ite_eq_left hwsN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2w⟩
                · rw [ite_eq_right hwsN] at h
                  have hwsT : wsOk = true := by cases wsOk; exact absurd rfl hwsN; rfl
                  obtain ⟨hsubS, hc2s⟩ := hExprListFvarLeavesSubC_sound hc2w hmajW hspAW
                  split at h; rename_i subOk c2s hsubR
                  rw [hsubR] at hsubS hc2s
                  by_cases hsubN : (!subOk) = true
                  · rw [ite_eq_left hsubN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2s⟩
                  · rw [ite_eq_right hsubN] at h
                    have hsubT : subOk = true := by cases subOk; exact absurd rfl hsubN; rfl
                    have hws : fab.toExpr.wscopedB d = true := by
                      rw [hfabE']
                      exact wscopedB_mkAppN d _ (.const rl.ctor hd.levels) (by simp [Expr.wscopedB])
                        (wscopedB_etaFabArgsE (hmajOkS hmajT) (fun x hx => by
                          rw [← hspAE] at hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hwsS hwsT a ha))
                    have hlv : fab.toExpr.fvarLeaves.all (fun l => major.toExpr.fvarLeaves.contains l) = true := by
                      apply fvarLeaves_all_contains_of_sub
                      intro l hl; rw [hfabE'] at hl
                      rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with hconst | ⟨x, hx, hlx⟩
                      · simp [Expr.fvarLeaves] at hconst
                      · exact fvarLeaves_etaFabArgsE (fun a ha l0 hl0 => by
                          rw [← hspAE] at ha; obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp ha
                          exact hsubS hsubT x0 hx0 l0 hl0) x hx l hlx
                    have hcvjName : cvj.name = rl.ctor := env_find?_name_eq hfc
                    have hfcN : env.find? cvj.name = some (.ctorInfo cvj.toConstantVal cnP cnF) := by
                      rw [hcvjName]; exact hfc
                    obtain ⟨hctW, hctE, hctC, hc2a⟩ :=
                      constTyAtH_spec hwf hc2s hfcN rfl rfl hcvjW (us := hd.levels)
                    split at h; rename_i ctorTy c2a hpct
                    rw [hpct] at hctW hctE hctC hc2a; dsimp only at hctW hctE hctC hc2a
                    rcases match_boolRes_res_ft_eq h with ⟨_, h⟩ | ⟨c3, hic, h⟩ | ⟨c3, hic, h⟩
                    · exact nomatch h
                    · obtain ⟨hc3, _⟩ := ih.iotaCertsSpine d false ctorTy [] fabArgs c2a false c3
                        hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) hfabArgsWC rfl hc2a hic
                      cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc3⟩
                    · obtain ⟨hc3, hcerts0⟩ := ih.iotaCertsSpine d false ctorTy [] fabArgs c2a true c3
                        hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) hfabArgsWC rfl hc2a hic
                      have hcerts := hcerts0 rfl
                      rw [List.map_nil, Expr.instantiateList_nil, hctE, hfabArgsE] at hcerts
                      rcases match_boolRes_res_eq h with ⟨_, h⟩ | ⟨c4, hse, h⟩ | ⟨c4, hse, h⟩
                      · exact nomatch h
                      · obtain ⟨hc4, hdeSE⟩ := ih.structEtaCertWith d fab major tm.toExpr tmaj c3 true c4
                          hfabW hmajW htmajW hfabC hmajC htmajC hinfM hredTm hc3 hse
                        cases h
                        have hproj : towerSlotsAll env T caps.etaFields = false →
                            EtaProjCerts env d T hd.levels tmaj.toExpr.getAppArgs major.toExpr
                              cvT.levelParams (List.range caps.etaFields) := fun hts =>
                          ih.structEtaCertWith_proj d fab major tmaj T hd.levels cvT.toConstantVal caps c3 c'
                            hfabW hmajW htmajW hfabC hmajC htmajC hfn hfT hts hc3 hse
                        refine ⟨hfabW, hfabC, fun _ => fvarBoundDeep_le_of_wscopedB _ hws, ?_, hc4⟩
                        exact .rescueEta hrec heta hfc hpi hfT hinfM hredTm hfn hplen husl hnz
                          hfabE' hws hlb hlv hcerts hproj (hdeSE rfl)
                      · obtain ⟨hc4, _⟩ := ih.structEtaCertWith d fab major tm.toExpr tmaj c3 false c4
                          hfabW hmajW htmajW hfabC hmajC htmajC hinfM hredTm hc3 hse
                        by_cases hz : Nat.beq caps.etaFields 0 = true
                        · rw [ite_eq_left hz] at h
                          have hz0 : caps.etaFields = 0 := Nat.eq_of_beq_eq_true hz
                          rcases match_boolRes_res_eq h with ⟨_, h⟩ | ⟨c5, hpi', h⟩ | ⟨c5, hpi', h⟩
                          · exact nomatch h
                          · obtain ⟨hc5, hpiS⟩ := ih.proofIrrel d fab major c4 true c5 hfabW hmajW hfabC hmajC hc4 hpi'
                            cases h
                            refine ⟨hfabW, hfabC, fun _ => fvarBoundDeep_le_of_wscopedB _ hws, ?_, hc5⟩
                            exact .rescueEta hrec heta hfc hpi hfT hinfM hredTm hfn hplen husl hnz
                              hfabE' hws hlb hlv hcerts (fun _ => by rw [hz0]; exact .nil) (hpiS rfl)
                          · obtain ⟨hc5, _⟩ := ih.proofIrrel d fab major c4 false c5 hfabW hmajW hfabC hmajC hc4 hpi'
                            cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc5⟩
                        · rw [ite_eq_right hz] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc4⟩
          · rw [ite_eq_right hc2cond] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
  · clear h; have h := h1; clear h1
    obtain ⟨cnF, tus, cvT, caps, rfl, hfc, hcvjW, hpi, hfT⟩ := hplan.2.2 rl cvj cnP hpl
    rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tm, c1, htm, h⟩
    · exact nomatch h
    · obtain ⟨htmW, htmC, hinfM, hc1⟩ := ih.inferIO d major c tm c1 hmajW hmajC hc htm
      rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tmaj, c2, hwtm, h⟩
      · exact nomatch h
      · obtain ⟨htmajW, htmajC, _, hredTm, hc2⟩ := ih.whnf d tm c1 tmaj c2 htmW htmC hc1 hwtm
        obtain ⟨_, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineAcc_spec htmajW (acc := []) (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hspAE
        rcases match_optConstHead_eq h with ⟨_, h⟩ | ⟨hd, hhd, h⟩
        · cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
        · have hfn : tmaj.toExpr.getAppFn = .const hd.name hd.levels := by
            rw [← hspFnE]; exact hExprAsConst?_eq_some hhd
          by_cases hc3cond : (keyEqArr hd.name andName && Nat.beq (hCollectAppSpineAcc tmaj []).args.length cnP &&
              Nat.beq cvj.levelParams.length hd.levels.length &&
              hAndRescueSlots ctx rl.ctor cnP hd.levels) = true
          · rw [ite_eq_left hc3cond] at h
            simp only [Bool.and_eq_true] at hc3cond
            obtain ⟨⟨⟨hTT0, hplen0⟩, hlps0⟩, hslots0⟩ := hc3cond
            have hTT : hd.name = andName := keyEqArr_sound hTT0
            have hplen : tmaj.toExpr.getAppArgs.length = cnP := by
              rw [← hspAE, List.length_map]; exact Nat.eq_of_beq_eq_true hplen0
            have hlps : cvj.levelParams.length = hd.levels.length := Nat.eq_of_beq_eq_true hlps0
            have handIs : (env.find? andName).isSome = true := by rw [hfT]; rfl
            have hslots : AndRescueSlotsSem env rl.ctor cnP hd.levels := hAndRescueSlots_sound hfa handIs hslots0
            rw [hTT] at hfn
            let fabArgs := (hCollectAppSpineAcc tmaj []).args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
            let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
            have hfabArgsWC : ∀ a ∈ fabArgs, a.Wf ∧ a.toExpr.constsResolve env = true := fun a ha => by
              rcases List.mem_append.mp ha with h1 | h2
              · exact ⟨hspAW a h1, constsResolve_getAppArgs htmajC a.toExpr (hspAE ▸ List.mem_map_of_mem h1)⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl <;>
                  exact ⟨.proj andName _ hmajW, by rw [HExpr.toExpr_mkProj]; simp [Expr.constsResolve, handIs, hmajC]⟩
            obtain ⟨hfabW, hfabE⟩ := hMkAppN_spec (HExpr.Wf.const rl.ctor hd.levels) (fun a ha => (hfabArgsWC a ha).1)
            rw [HExpr.toExpr_mkConst] at hfabE
            have hfabArgsE : fabArgs.map HExpr.toExpr =
                tmaj.toExpr.getAppArgs ++ [.proj andName 0 major.toExpr, .proj andName 1 major.toExpr] := by
              simp only [fabArgs, List.map_append, List.map_cons, List.map_nil, hspAE, HExpr.toExpr_mkProj]
            have hfabE' : fab.toExpr = Expr.mkAppN (.const rl.ctor hd.levels)
                (tmaj.toExpr.getAppArgs ++ [.proj andName 0 major.toExpr, .proj andName 1 major.toExpr]) := by
              rw [hfabE, hfabArgsE]
            have hfabC : fab.toExpr.constsResolve env = true := by
              rw [hfabE]
              exact constsResolve_mkAppN _ _ (by simp [Expr.constsResolve, hfc])
                (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hfabArgsWC a ha).2)
            by_cases hlbN : (!HExpr.looseBVarsBounded 0 fab) = true
            · rw [ite_eq_left hlbN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩
            · rw [ite_eq_right hlbN] at h
              have hlb : fab.toExpr.looseBVarsBounded 0 = true := by
                rw [← hfabW.looseBVarsBounded_eq]
                cases h0 : HExpr.looseBVarsBounded 0 fab with
                | true => rfl
                | false => rw [h0] at hlbN; exact absurd rfl hlbN
              obtain ⟨hmajS, hc2m⟩ := hWscopedC_sound hc2 hmajW (d := d)
              split at h; rename_i majOk c2m hmajR
              rw [hmajR] at hmajS hc2m
              by_cases hmajN : (!majOk) = true
              · rw [ite_eq_left hmajN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2m⟩
              · rw [ite_eq_right hmajN] at h
                have hmajT : majOk = true := by cases majOk; exact absurd rfl hmajN; rfl
                obtain ⟨hwsS, hc2w⟩ := hExprListWscopedC_sound hc2m hspAW (d := d)
                split at h; rename_i wsOk c2w hwsR
                rw [hwsR] at hwsS hc2w
                by_cases hwsN : (!wsOk) = true
                · rw [ite_eq_left hwsN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2w⟩
                · rw [ite_eq_right hwsN] at h
                  have hwsT : wsOk = true := by cases wsOk; exact absurd rfl hwsN; rfl
                  obtain ⟨hsubS, hc2s⟩ := hExprListFvarLeavesSubC_sound hc2w hmajW hspAW
                  split at h; rename_i subOk c2s hsubR
                  rw [hsubR] at hsubS hc2s
                  by_cases hsubN : (!subOk) = true
                  · rw [ite_eq_left hsubN] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2s⟩
                  · rw [ite_eq_right hsubN] at h
                    have hsubT : subOk = true := by cases subOk; exact absurd rfl hsubN; rfl
                    have hws : fab.toExpr.wscopedB d = true := by
                      rw [hfabE']
                      apply wscopedB_mkAppN d _ (.const rl.ctor hd.levels) (by simp [Expr.wscopedB])
                      intro x hx
                      rcases List.mem_append.mp hx with h1 | h2
                      · rw [← hspAE] at h1; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1; exact hwsS hwsT a ha
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                        rcases h2 with rfl | rfl <;> simpa [Expr.wscopedB] using hmajS hmajT
                    have hlv : fab.toExpr.fvarLeaves.all (fun l => major.toExpr.fvarLeaves.contains l) = true := by
                      apply fvarLeaves_all_contains_of_sub
                      intro l hl; rw [hfabE'] at hl
                      rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with hconst | ⟨x, hx, hlx⟩
                      · simp [Expr.fvarLeaves] at hconst
                      · rcases List.mem_append.mp hx with h1 | h2
                        · rw [← hspAE] at h1; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
                          exact hsubS hsubT a ha l hlx
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                          rcases h2 with rfl | rfl <;> simpa [Expr.fvarLeaves] using hlx
                    have hcvjName : cvj.name = rl.ctor := env_find?_name_eq hfc
                    have hfcN : env.find? cvj.name = some (.ctorInfo cvj.toConstantVal cnP cnF) := by
                      rw [hcvjName]; exact hfc
                    obtain ⟨hctW, hctE, hctC, hc2a⟩ :=
                      constTyAtH_spec hwf hc2s hfcN rfl rfl hcvjW (us := hd.levels)
                    split at h; rename_i ctorTy c2a hpct
                    rw [hpct] at hctW hctE hctC hc2a; dsimp only at hctW hctE hctC hc2a
                    rcases match_boolRes_res_ft_eq h with ⟨_, h⟩ | ⟨c3, hic, h⟩ | ⟨c3, hic, h⟩
                    · exact nomatch h
                    · obtain ⟨hc3, _⟩ := ih.iotaCertsSpine d false ctorTy [] fabArgs c2a false c3
                        hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) hfabArgsWC rfl hc2a hic
                      cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc3⟩
                    · obtain ⟨hc3, hcerts0⟩ := ih.iotaCertsSpine d false ctorTy [] fabArgs c2a true c3
                        hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) hfabArgsWC rfl hc2a hic
                      rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨tf, c4, htf, h⟩
                      · exact nomatch h
                      · obtain ⟨htfW, htfC, hinfF, hc4⟩ := ih.inferIO d fab c3 tf c4 hfabW hfabC hc3 htf
                        rcases match_boolRes_res_ft_eq h with ⟨_, h⟩ | ⟨c5, hde, h⟩ | ⟨c5, hde, h⟩
                        · exact nomatch h
                        · obtain ⟨hc5, _⟩ := ih.defeq d true tmaj tf c4 false c5 htmajW htfW htmajC htfC hc4 hde
                          cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc5⟩
                        · obtain ⟨hc5, hdeS⟩ := ih.defeq d true tmaj tf c4 true c5 htmajW htfW htmajC htfC hc4 hde
                          rcases match_boolRes_res_eq h with ⟨_, h⟩ | ⟨c6, hpi', h⟩ | ⟨c6, hpi', h⟩
                          · exact nomatch h
                          · obtain ⟨hc6, hpiS⟩ := ih.proofIrrel d fab major c5 true c6 hfabW hmajW hfabC hmajC hc5 hpi'
                            cases h
                            have hcerts := hcerts0 rfl
                            rw [List.map_nil, Expr.instantiateList_nil, hctE, hfabArgsE] at hcerts
                            refine ⟨hfabW, hfabC, fun _ => fvarBoundDeep_le_of_wscopedB _ hws, ?_, hc6⟩
                            exact .rescueAnd hrec hfc hpi hfT hinfM hredTm hfn hplen hlps hslots
                              hfabE' hws hlb hlv hcerts hinfF (hdeS rfl) (hpiS rfl)
                          · obtain ⟨hc6, _⟩ := ih.proofIrrel d fab major c5 false c6 hfabW hmajW hfabC hmajC hc5 hpi'
                            cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc6⟩
          · rw [ite_eq_right hc3cond] at h; cases h; exact ⟨hmajW, hmajC, fun hfv => hfv, .refl, hc2⟩

private theorem iotaRecCached_succ {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (depth : Nat) (h : HIotaRecHead md) (cache : CheckCache md) :
    iotaRecCached (fuel + 1) ctx depth h cache =
    (let rawMajor := h.args.getD h.majorIdx HExpr.dummy
    let prepHit : IotaPrepRes md :=
      if hRecRuleK h.rules then
        match hIotaMajorRule ctx h.rules rawMajor with
        | some mr => .ok (some ⟨rawMajor, mr⟩) cache
        | none =>
          match majorToCtorCached fuel ctx depth h.rules rawMajor cache with
          | .err => .err
          | .ok majorK c1 =>
            if hexprEqFO majorK rawMajor then .ok none c1
            else
              match hIotaMajorRule ctx h.rules majorK with
              | some mr => .ok (some ⟨majorK, mr⟩) c1
              | none => .ok none c1
      else
        match hNatAddSuccStep ctx rawMajor with
        | some majorS =>
          match hIotaMajorRule ctx h.rules majorS with
          | some mr => .ok (some ⟨majorS, mr⟩) cache
          | none => .ok none cache
        | none =>
          match whnfCached fuel ctx depth rawMajor cache with
          | .err => .err
          | .ok major₀ c1 =>
            match hNatAddSuccStep ctx major₀ with
            | some majorS =>
              match hIotaMajorRule ctx h.rules majorS with
              | some mr => .ok (some ⟨majorS, mr⟩) c1
              | none => .ok none c1
            | none =>
              let litRes : CacheRes md :=
                match hClassifyLit major₀ with
                | .strExpand s =>
                  let (step, c2) := hStrLitWhnfStep ctx s c1
                  match step with
                  | .cont eStr' => whnfCached fuel ctx depth eStr' c2
                  | .done eStr => .ok eStr c2
                | .natCtor n => .ok (hLitToCtorIfNat ctx (HExpr.mkLit (.natVal n))) c1
                | .keep => .ok major₀ c1
              match litRes with
              | .err => .err
              | .ok major₁ c2 =>
                match hIotaMajorRule ctx h.rules major₁ with
                | some mr => .ok (some ⟨major₁, mr⟩) c2
                | none =>
                  match majorToCtorCached fuel ctx depth h.rules major₁ c2 with
                  | .err => .err
                  | .ok major c3 =>
                    if hexprEqFO major major₁ then .ok none c3
                    else
                      match hIotaMajorRule ctx h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩) c3
                      | none => .ok none c3
    match prepHit with
    | .err => .err
    | .ok none c1 => .ok none c1
    | .ok (some hit) c1 =>
      let major := hit.major
      let mr := hit.mr
      if hRecRuleFireIsInert mr.rule.fire then .err
      else
        let comps := hRecFireComparands mr.rule h.cv.levelParams h.us
          mr.cvj.levelParams h.args h.ruleParams
        match isEquivLvlListCached fuel mr.usj comps.1 c1 with
        | .err => .err
        | .ok false c2 => .ok none c2
        | .ok true c2 =>
          let paramStep : CacheBoolRes md :=
            if mr.rule.compareParams then
              defEqListCached fuel ctx depth (mr.margs.take mr.rule.ctorParams) comps.2 c2
            else .ok true c2
          match paramStep with
          | .err => .err
          | .ok false c3 => .ok none c3
          | .ok true c3 =>
            let recArity := h.majorIdx + 1
            let ok1Step : CacheBoolRes md :=
              if hSlotsNever h.cv.type recArity then .ok true c3
              else
                let (recTyInst, c3a) := constTyAtH h.cv h.us c3
                if hSlotsNever recTyInst recArity then .ok true c3a
                else iotaCertsSpineCached fuel ctx depth true recTyInst []
                  (h.args.take h.majorIdx ++ [major]) c3a
            match ok1Step with
            | .err => .err
            | .ok false c4 => .ok none c4
            | .ok true c4 =>
              let ctorArity := mr.rule.ctorParams + mr.rule.nfields
              let needIdx := !Nat.beq h.majorIdx h.ruleParams
              let ok2Step : CacheBoolRes md :=
                if hSlotsNever mr.cvj.type ctorArity && !needIdx then .ok true c4
                else
                  let (ctorTyInst, c4a) := constTyAtH mr.cvj mr.usj c4
                  let step2 : CacheBoolRes md :=
                    if hSlotsNever mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                      .ok true c4a
                    else iotaCertsSpineCached fuel ctx depth true ctorTyInst [] mr.margs c4a
                  match step2 with
                  | .err => .err
                  | .ok false c5 => .ok false c5
                  | .ok true c5 =>
                    if !needIdx then .ok true c5
                    else
                      match hPiResidual ctorTyInst mr.margs with
                      | some residual =>
                        defEqListCached fuel ctx depth
                          ((hGetAppArgs residual).drop mr.rule.ctorParams)
                          ((h.args.take h.majorIdx).drop h.ruleParams) c5
                      | none => .ok false c5
              match ok2Step with
              | .err => .err
              | .ok false c5 => .ok none c5
              | .ok true c5 =>
                let (rhsInst, c6) := ruleBodyAtH h.recName mr.ctorName h.cv.levelParams h.us mr.rule.rhs c5
                let rhsArgs := h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams
                if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                  let bp := hPeelBetaNever rhsInst [] rhsArgs
                  let ⟨body', c7⟩ := c6.instListClosedC bp.expr bp.subsRev 0
                  match bp.rest with
                  | [] => .ok (some body') c7
                  | _ :: _ =>
                    let ⟨appR, c8⟩ := c7.mkAppNC body' bp.rest
                    .ok (some appR) c8
                else
                  let ⟨appR, c7⟩ := c6.mkAppNC rhsInst rhsArgs
                  .ok (some appR) c7) := rfl

private theorem expr_getAppFn_mkAppN {md : Mode} : ∀ (args : List (Expr md)) (f : Expr md),
    (Expr.mkAppN f args).getAppFn = f.getAppFn
  | [], _ => rfl
  | a :: as, f => by
    simp only [Expr.mkAppN, List.foldl_cons, expr_getAppFn_mkAppN as (.app f a), Expr.getAppFn]

private theorem expr_getAppArgs_mkAppN {md : Mode} : ∀ (args : List (Expr md)) (f : Expr md),
    (Expr.mkAppN f args).getAppArgs = f.getAppArgs ++ args
  | [], f => by simp only [Expr.mkAppN, List.foldl_nil, List.append_nil]
  | a :: as, f => by
    simp only [Expr.mkAppN, List.foldl_cons, expr_getAppArgs_mkAppN as (.app f a),
      Expr.getAppArgs, List.append_assoc, List.singleton_append]

private theorem step_iotaRecCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d (hd : HIotaRecHead md) c opt c',
      HIotaRecHeadOk env hd → c.Ok env →
      iotaRecCached (fuel + 1) ctx d hd c = .ok opt c' →
      c'.Ok env ∧ ∀ out, opt = some out →
        out.Wf ∧ out.toExpr.constsResolve env = true ∧
        ((∀ a ∈ hd.args, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep out.toExpr ≤ d) ∧
        Red env d (Expr.mkAppN (.const hd.recName hd.us) (hd.args.map HExpr.toExpr)) out.toExpr := by
  intro d hd c opt c' hok hc h
  obtain ⟨hokFind, hokCvWf, hokRulesWf, hokArgsLen, hokUsLen, hokArgsOk⟩ := hok
  rw [iotaRecCached_succ] at h
  have hSC := StoreClosed.of_envWF hwf
  let e : Expr md := Expr.mkAppN (.const hd.recName hd.us) (hd.args.map HExpr.toExpr)
  have hfn : e.getAppFn = .const hd.recName hd.us := by
    simp only [e, expr_getAppFn_mkAppN, Expr.getAppFn]
  have hargsE : e.getAppArgs = hd.args.map HExpr.toExpr := by
    simp only [e, expr_getAppArgs_mkAppN, Expr.getAppArgs, List.nil_append]
  have halenE : e.getAppArgs.length = hd.majorIdx + 1 := by rw [hargsE, List.length_map]; exact hokArgsLen
  have hltMaj : hd.majorIdx < hd.args.length := by omega
  let rawMajor := hd.args.getD hd.majorIdx HExpr.dummy
  have hrawMem : rawMajor ∈ hd.args := by
    simp only [rawMajor, list_getD_eq_getElem _ _ _ hltMaj]; exact List.getElem_mem hltMaj
  have hrawWC : rawMajor.Wf ∧ rawMajor.toExpr.constsResolve env = true := hokArgsOk rawMajor hrawMem
  have hrawToE : rawMajor.toExpr = e.getAppArgs.getD hd.majorIdx (.bvar 0) := by
    rw [hargsE]
    have hlt2 : hd.majorIdx < (hd.args.map HExpr.toExpr).length := by rw [List.length_map]; exact hltMaj
    simp only [rawMajor, list_getD_eq_getElem _ _ _ hltMaj, list_getD_eq_getElem _ _ _ hlt2, List.getElem_map]
  rcases match_iotaPrep_eq h with ⟨_, h⟩ | ⟨c1, hph, h⟩ | ⟨hit, c1, hph, h⟩
  · exact nomatch h
  · cases h
    have hc' : c'.Ok env := by
      by_cases hk : hRecRuleK hd.rules = true
      · rw [ite_eq_left hk] at hph
        rcases match_optMR_iotaPrep_eq hph with ⟨_, _, hph⟩ | ⟨_, hph⟩
        · exact nomatch hph
        · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨majorK, c1', hm1, hph⟩
          · exact nomatch hph
          · obtain ⟨_, _, _, _, hc1'⟩ := ih.majorToCtor d hd.recName hd.cv.toConstantVal hd.majorIdx hd.ruleParams
              hd.rules rawMajor c majorK c1' hokFind hrawWC.1 hrawWC.2 hc hm1
            by_cases heq : hexprEqFO majorK (hd.args.getD hd.majorIdx HExpr.dummy) = true
            · rw [ite_eq_left heq] at hph; cases hph; exact hc1'
            · rw [ite_eq_right heq] at hph
              rcases match_optMR_iotaPrep_eq hph with ⟨_, _, hph⟩ | ⟨_, hph⟩
              · exact nomatch hph
              · cases hph; exact hc1'
      · rw [ite_eq_right hk] at hph
        rcases match_optExpr_iotaPrep_eq hph with ⟨majorS, _, hph⟩ | ⟨_, hph⟩
        · rcases match_optMR_iotaPrep_eq hph with ⟨_, _, hph⟩ | ⟨_, hph⟩
          · exact nomatch hph
          · cases hph; exact hc
        · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨major₀, c1', hw0, hph⟩
          · exact nomatch hph
          · obtain ⟨hm0W, hm0C, _, _, hc1'⟩ := ih.whnf d rawMajor c major₀ c1' hrawWC.1 hrawWC.2 hc hw0
            rcases match_optExpr_iotaPrep_eq hph with ⟨majorS, _, hph⟩ | ⟨_, hph⟩
            · rcases match_optMR_iotaPrep_eq hph with ⟨_, _, hph⟩ | ⟨_, hph⟩
              · exact nomatch hph
              · cases hph; exact hc1'
            · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨major₁, c2, hlit, hph⟩
              · exact nomatch hph
              · have ⟨hm1W, hm1C, hc2⟩ : major₁.Wf ∧ major₁.toExpr.constsResolve env = true ∧ c2.Ok env := by
                  cases hcl : hClassifyLit major₀ with
                  | keep => rw [hcl] at hlit; cases hlit; exact ⟨hm0W, hm0C, hc1'⟩
                  | natCtor n =>
                    rw [hcl] at hlit; dsimp only at hlit; cases hlit
                    have hm0E : major₀.toExpr = .lit (.natVal n) := by
                      cases major₀ with | lit _ _ l => cases l <;> simp [hClassifyLit] at hcl; subst hcl; rfl | _ => simp [hClassifyLit] at hcl
                    obtain ⟨hw, hcr, _⟩ := hLitToCtorIfNat_spec hfa (d := d) (HExpr.Wf.lit (.natVal n))
                      (by rw [HExpr.toExpr_mkLit, ← hm0E]; exact hm0C)
                    exact ⟨hw, hcr, hc1'⟩
                  | strExpand s =>
                    rw [hcl] at hlit; dsimp only at hlit
                    have hm0E : major₀.toExpr = .lit (.strVal s) := by
                      cases major₀ with | lit _ _ l => cases l <;> simp [hClassifyLit] at hcl; subst hcl; rfl | _ => simp [hClassifyLit] at hcl
                    obtain ⟨hc2a, hstS⟩ := hStrLitWhnfStep_spec hfa hwf (d := d) s hc1' (hm0E ▸ hm0C)
                    cases hst : hStrLitWhnfStep ctx s c1' with
                    | mk step c2a =>
                      rw [hst] at hc2a hstS hlit; dsimp only at hlit
                      cases step with
                      | done eStr => cases hlit; exact ⟨hstS.1, hstS.2.1, hc2a⟩
                      | cont eStr' =>
                        obtain ⟨hw, hcr, _, _, hc2b⟩ := ih.whnf d eStr' c2a major₁ c2 hstS.1 hstS.2.1 hc2a hlit
                        exact ⟨hw, hcr, hc2b⟩
                rcases match_optMR_iotaPrep_eq hph with ⟨_, _, hph⟩ | ⟨_, hph⟩
                · exact nomatch hph
                · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨major, c3, hm2, hph⟩
                  · exact nomatch hph
                  · obtain ⟨_, _, _, _, hc3⟩ := ih.majorToCtor d hd.recName hd.cv.toConstantVal hd.majorIdx hd.ruleParams
                      hd.rules major₁ c2 major c3 hokFind hm1W hm1C hc2 hm2
                    by_cases heq : hexprEqFO major major₁ = true
                    · rw [ite_eq_left heq] at hph; cases hph; exact hc3
                    · rw [ite_eq_right heq] at hph
                      rcases match_optMR_iotaPrep_eq hph with ⟨_, _, hph⟩ | ⟨_, hph⟩
                      · exact nomatch hph
                      · cases hph; exact hc3
    exact ⟨hc', fun _ ho => nomatch ho⟩
  · have hprep : c1.Ok env ∧ hit.major.Wf ∧ hit.major.toExpr.constsResolve env = true ∧
        (fvarBoundDeep rawMajor.toExpr ≤ d → fvarBoundDeep hit.major.toExpr ≤ d) ∧
        Red env d rawMajor.toExpr hit.major.toExpr ∧
        hIotaMajorRule ctx hd.rules hit.major = some hit.mr := by
      by_cases hk : hRecRuleK hd.rules = true
      · rw [ite_eq_left hk] at hph
        rcases match_optMR_iotaPrep_eq hph with ⟨mr, hmr0, hph⟩ | ⟨_, hph⟩
        · cases hph; exact ⟨hc, hrawWC.1, hrawWC.2, fun hfv => hfv, .refl, hmr0⟩
        · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨majorK, c1', hm1, hph⟩
          · exact nomatch hph
          · obtain ⟨hmKW, hmKC, hmKFv, hredK, hc1'⟩ := ih.majorToCtor d hd.recName hd.cv.toConstantVal hd.majorIdx hd.ruleParams
              hd.rules rawMajor c majorK c1' hokFind hrawWC.1 hrawWC.2 hc hm1
            by_cases heq : hexprEqFO majorK (hd.args.getD hd.majorIdx HExpr.dummy) = true
            · rw [ite_eq_left heq] at hph; exact nomatch hph
            · rw [ite_eq_right heq] at hph
              rcases match_optMR_iotaPrep_eq hph with ⟨mr, hmr1, hph⟩ | ⟨_, hph⟩
              · cases hph; exact ⟨hc1', hmKW, hmKC, hmKFv, hredK, hmr1⟩
              · exact nomatch hph
      · rw [ite_eq_right hk] at hph
        rcases match_optExpr_iotaPrep_eq hph with ⟨majorS, hns0, hph⟩ | ⟨_, hph⟩
        · obtain ⟨hmSW, hmSC, hredS⟩ := hNatAddSuccStep_sound hfa (d := d) hrawWC.1 hrawWC.2 hns0
          rcases match_optMR_iotaPrep_eq hph with ⟨mr, hmr0, hph⟩ | ⟨_, hph⟩
          · cases hph; exact ⟨hc, hmSW, hmSC, fun hfv => fvarBoundDeep_hNatAddSuccStep hns0 hfv, hredS, hmr0⟩
          · exact nomatch hph
        · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨major₀, c1', hw0, hph⟩
          · exact nomatch hph
          · obtain ⟨hm0W, hm0C, hm0Fv, hred0, hc1'⟩ := ih.whnf d rawMajor c major₀ c1' hrawWC.1 hrawWC.2 hc hw0
            rcases match_optExpr_iotaPrep_eq hph with ⟨majorS, hns1, hph⟩ | ⟨_, hph⟩
            · obtain ⟨hmSW, hmSC, hredS⟩ := hNatAddSuccStep_sound hfa (d := d) hm0W hm0C hns1
              rcases match_optMR_iotaPrep_eq hph with ⟨mr, hmr1, hph⟩ | ⟨_, hph⟩
              · cases hph
                exact ⟨hc1', hmSW, hmSC, fun hfv => fvarBoundDeep_hNatAddSuccStep hns1 (hm0Fv hfv),
                  .trans hred0 hredS, hmr1⟩
              · exact nomatch hph
            · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨major₁, c2, hlit, hph⟩
              · exact nomatch hph
              · have ⟨hm1W, hm1C, hm1Fv, hred1, hc2⟩ : major₁.Wf ∧ major₁.toExpr.constsResolve env = true ∧
                    (fvarBoundDeep major₀.toExpr ≤ d → fvarBoundDeep major₁.toExpr ≤ d) ∧
                    Red env d major₀.toExpr major₁.toExpr ∧ c2.Ok env := by
                  cases hcl : hClassifyLit major₀ with
                  | keep => rw [hcl] at hlit; cases hlit; exact ⟨hm0W, hm0C, fun hfv => hfv, .refl, hc1'⟩
                  | natCtor n =>
                    rw [hcl] at hlit; dsimp only at hlit; cases hlit
                    have hm0E : major₀.toExpr = .lit (.natVal n) := by
                      cases major₀ with | lit _ _ l => cases l <;> simp [hClassifyLit] at hcl; subst hcl; rfl | _ => simp [hClassifyLit] at hcl
                    obtain ⟨hw, hcr, hredN⟩ := hLitToCtorIfNat_spec hfa (d := d) (HExpr.Wf.lit (.natVal n))
                      (by rw [HExpr.toExpr_mkLit, ← hm0E]; exact hm0C)
                    have hfv1 : fvarBoundDeep (hLitToCtorIfNat ctx (HExpr.mkLit (.natVal n))).toExpr ≤ d := by
                      unfold hLitToCtorIfNat HExpr.mkLit; dsimp only
                      by_cases hn : ctx.hasNat = true
                      · rw [ite_eq_left hn]; cases n <;>
                          simp only [hNatLitToCtor, HExpr.toExpr_mkConst, HExpr.toExpr_mkApp, HExpr.toExpr_mkLit,
                            fvarBoundDeep, Nat.zero_max, Nat.zero_le]
                      · rw [ite_eq_right hn]; exact Nat.zero_le d
                    rw [HExpr.toExpr_mkLit, ← hm0E] at hredN
                    exact ⟨hw, hcr, fun _ => hfv1, hredN, hc1'⟩
                  | strExpand s =>
                    rw [hcl] at hlit; dsimp only at hlit
                    have hm0E : major₀.toExpr = .lit (.strVal s) := by
                      cases major₀ with | lit _ _ l => cases l <;> simp [hClassifyLit] at hcl; subst hcl; rfl | _ => simp [hClassifyLit] at hcl
                    obtain ⟨hc2a, hstS⟩ := hStrLitWhnfStep_spec hfa hwf (d := d) s hc1' (hm0E ▸ hm0C)
                    have hstFv := fvarBoundDeep_hStrLitWhnfStep hfa hwf s hc1'
                    cases hst : hStrLitWhnfStep ctx s c1' with
                    | mk step c2a =>
                      rw [hst] at hc2a hstS hstFv hlit; dsimp only at hlit
                      cases step with
                      | done eStr =>
                        cases hlit
                        exact ⟨hstS.1, hstS.2.1, fun _ => Nat.le_trans hstFv (Nat.zero_le d), hm0E ▸ hstS.2.2, hc2a⟩
                      | cont eStr' =>
                        obtain ⟨hw, hcr, hfvW, hredW, hc2b⟩ := ih.whnf d eStr' c2a major₁ c2 hstS.1 hstS.2.1 hc2a hlit
                        exact ⟨hw, hcr, fun _ => hfvW (Nat.le_trans hstFv (Nat.zero_le d)),
                          .trans (hm0E ▸ hstS.2.2) hredW, hc2b⟩
                rcases match_optMR_iotaPrep_eq hph with ⟨mr, hmr1, hph⟩ | ⟨_, hph⟩
                · cases hph
                  exact ⟨hc2, hm1W, hm1C, fun hfv => hm1Fv (hm0Fv hfv), .trans hred0 hred1, hmr1⟩
                · rcases match_cacheRes_iotaPrep_eq hph with ⟨_, hph⟩ | ⟨major, c3, hm2, hph⟩
                  · exact nomatch hph
                  · obtain ⟨hm2W, hm2C, hm2Fv, hred2, hc3⟩ := ih.majorToCtor d hd.recName hd.cv.toConstantVal hd.majorIdx
                      hd.ruleParams hd.rules major₁ c2 major c3 hokFind hm1W hm1C hc2 hm2
                    by_cases heq : hexprEqFO major major₁ = true
                    · rw [ite_eq_left heq] at hph; exact nomatch hph
                    · rw [ite_eq_right heq] at hph
                      rcases match_optMR_iotaPrep_eq hph with ⟨mr, hmr2, hph⟩ | ⟨_, hph⟩
                      · cases hph
                        exact ⟨hc3, hm2W, hm2C, fun hfv => hm2Fv (hm1Fv (hm0Fv hfv)),
                          .trans hred0 (.trans hred1 hred2), hmr2⟩
                      · exact nomatch hph
    obtain ⟨hc1, hmajW, hmajC, hmajFv, hredMaj, hmr⟩ := hprep
    obtain ⟨cnP, cnF, hmfn, hmargsE, hfcj, hcvjW, hrlFind, hrlMem, hmlen, hmargsWC⟩ :=
      hIotaMajorRule_sound hfa hmajW hmajC hmr
    have hrlW : hit.mr.rule.Wf := hokRulesWf hit.mr.rule hrlMem
    by_cases hinert : hRecRuleFireIsInert hit.mr.rule.fire = true
    · rw [ite_eq_left hinert] at h; exact nomatch h
    · rw [ite_eq_right hinert] at h
      have hneInertH : hit.mr.rule.fire ≠ .inert := by
        cases hfr : hit.mr.rule.fire <;> simp [hfr, hRecRuleFireIsInert] at hinert ⊢
      have hneInert : hit.mr.rule.toRecRule.fire ≠ .inert := by
        cases hfr : hit.mr.rule.fire <;> simp [hfr, hRecRuleFireIsInert, HRecRule.toRecRule, HRecRuleFire.toRecRuleFire] at hinert ⊢
      have hcompSpec := hRecFireComparands_eq hrlW hneInertH hd.cv.levelParams hd.us
        hit.mr.cvj.levelParams (fun a ha => (hokArgsOk a ha).1) hd.ruleParams
      have hcompC : ∀ x ∈ (hRecFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams hd.args hd.ruleParams).2,
          x.toExpr.constsResolve env = true := by
        intro x hx
        have hxE : x.toExpr ∈ (recFireComparands hit.mr.rule.toRecRule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
            (hd.args.map HExpr.toExpr) hd.ruleParams).2 := by
          rw [← hcompSpec.2.2]; exact List.mem_map_of_mem hx
        unfold recFireComparands at hxE
        cases hfr : hit.mr.rule.fire with
        | inert => rw [hfr] at hinert; exact nomatch hinert
        | plain =>
          simp only [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire] at hxE
          obtain ⟨a, ha, hae⟩ := List.mem_map.mp (List.mem_of_mem_take hxE)
          rw [← hae]; exact (hokArgsOk a ha).2
        | nested lvls pins =>
          simp only [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire] at hxE
          have hrlC0 := ((hwf _ (List.mem_of_find?_eq_some hokFind)).2.2.2.2.2.1 _ _ _ _ rfl
            hit.mr.rule.toRecRule (List.mem_map_of_mem hrlMem)).2.2.2.2
          have hpinsC : ∀ p ∈ pins.map HExpr.toExpr, p.constsResolve env = true := fun p hp =>
            ((hrlC0 lvls (pins.map HExpr.toExpr) (by simp [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire])).2.2.1 p hp).2.2.1
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hxE
          rw [← hpe]
          exact constsResolve_instSpine _ _ _
            (by rw [Expr.constsResolve_instantiateLevelParams]; exact hpinsC p hp)
            (fun a ha => by obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); exact (hokArgsOk x0 hx0).2)
      rcases match_boolRes_opt_eq h with ⟨_, h⟩ | ⟨c2, hlvl, h⟩ | ⟨c2, hlvl, h⟩
      · exact nomatch h
      · obtain ⟨_, hc2⟩ := isEquivLvlListCached_sound hc1 hlvl
        cases h; exact ⟨hc2, fun _ ho => nomatch ho⟩
      · obtain ⟨hlvlS, hc2⟩ := isEquivLvlListCached_sound hc1 hlvl
        rcases match_boolRes_opt_eq h with ⟨_, h⟩ | ⟨c3, hpk, h⟩ | ⟨c3, hpk, h⟩
        · exact nomatch h
        · cases h
          have hc' : c'.Ok env := by
            by_cases hcp : hit.mr.rule.compareParams = true
            · rw [ite_eq_left hcp] at hpk
              exact (ih.defEqList d _ _ c2 false c'
                (fun a ha => hmargsWC a (List.mem_of_mem_take ha))
                (fun a ha => ⟨hcompSpec.1 a ha, hcompC a ha⟩) hc2 hpk).1
            · rw [ite_eq_right hcp] at hpk; exact nomatch hpk
          exact ⟨hc', fun _ ho => nomatch ho⟩
        · have ⟨hc3, hparamOk⟩ : c3.Ok env ∧
              (hit.mr.rule.compareParams = true →
                DefEqList env d (hit.major.toExpr.getAppArgs.take hit.mr.rule.ctorParams)
                  (recFireComparands hit.mr.rule.toRecRule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
                    e.getAppArgs hd.ruleParams).2) := by
            by_cases hcp : hit.mr.rule.compareParams = true
            · rw [ite_eq_left hcp] at hpk
              obtain ⟨hc3, hdl⟩ := ih.defEqList d _ _ c2 true c3
                (fun a ha => hmargsWC a (List.mem_of_mem_take ha))
                (fun a ha => ⟨hcompSpec.1 a ha, hcompC a ha⟩) hc2 hpk
              refine ⟨hc3, fun _ => ?_⟩
              have hdl' := hdl rfl
              rw [List.map_take, ← hmargsE, hcompSpec.2.2, ← hargsE] at hdl'
              exact hdl'
            · rw [ite_eq_right hcp] at hpk; cases hpk; exact ⟨hc2, fun ht => absurd ht hcp⟩
          rcases match_boolRes_opt_eq h with ⟨_, h⟩ | ⟨c4, hok1, h⟩ | ⟨c4, hok1, h⟩
          · exact nomatch h
          · cases h
            have hc' : c'.Ok env := by
              by_cases hs1 : hSlotsNever hd.cv.type (hd.majorIdx + 1) = true
              · rw [ite_eq_left hs1] at hok1; exact nomatch hok1
              · rw [ite_eq_right hs1] at hok1
                have hrecName : hd.cv.name = hd.recName := env_find?_name_eq hokFind
                have hfcN : env.find? hd.cv.name = some (.recInfo hd.cv.toConstantVal hd.majorIdx hd.ruleParams (hd.rules.map HRecRule.toRecRule)) := by
                  rw [hrecName]; exact hokFind
                obtain ⟨hrtW, _, hrtC, hc3a⟩ := constTyAtH_spec hwf hc3 hfcN rfl rfl hokCvWf (us := hd.us)
                cases hprt : constTyAtH hd.cv hd.us c3 with
                | mk recTyInst c3a =>
                  rw [hprt] at hrtW hrtC hc3a; simp only [hprt] at hok1
                  by_cases hs2 : hSlotsNever recTyInst (hd.majorIdx + 1) = true
                  · rw [ite_eq_left hs2] at hok1; exact nomatch hok1
                  · rw [ite_eq_right hs2] at hok1
                    have hargs1 : ∀ a ∈ hd.args.take hd.majorIdx ++ [hit.major], a.Wf ∧ a.toExpr.constsResolve env = true := fun a ha => by
                      rcases List.mem_append.mp ha with h1 | h2
                      · exact hokArgsOk a (List.mem_of_mem_take h1)
                      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hmajW, hmajC⟩
                    exact (ih.iotaCertsSpine d true recTyInst [] _ c3a false c' hrtW hrtC
                      (fun _ hx => nomatch hx) hargs1 rfl hc3a hok1).1
            exact ⟨hc', fun _ ho => nomatch ho⟩
          · have hlen1 : (e.getAppArgs.take hd.majorIdx ++ [hit.major.toExpr]).length = hd.majorIdx + 1 := by
              simp only [List.length_append, List.length_take, List.length_singleton, halenE]; omega
            have ⟨hc4, hcerts1⟩ : c4.Ok env ∧
                Certs env d true (hd.cv.toConstantVal.type.instantiateLevelParams hd.cv.levelParams hd.us)
                  (e.getAppArgs.take hd.majorIdx ++ [hit.major.toExpr]) := by
              by_cases hs1 : hSlotsNever hd.cv.type (hd.majorIdx + 1) = true
              · rw [ite_eq_left hs1] at hok1; cases hok1
                exact ⟨hc3, certs_of_hSlotsNever_instLevelParams (by rw [hlen1]; exact hs1)⟩
              · rw [ite_eq_right hs1] at hok1
                have hrecName : hd.cv.name = hd.recName := env_find?_name_eq hokFind
                have hfcN : env.find? hd.cv.name = some (.recInfo hd.cv.toConstantVal hd.majorIdx hd.ruleParams (hd.rules.map HRecRule.toRecRule)) := by
                  rw [hrecName]; exact hokFind
                obtain ⟨hrtW, hrtE, hrtC, hc3a⟩ := constTyAtH_spec hwf hc3 hfcN rfl rfl hokCvWf (us := hd.us)
                cases hprt : constTyAtH hd.cv hd.us c3 with
                | mk recTyInst c3a =>
                  rw [hprt] at hrtW hrtE hrtC hc3a; simp only [hprt] at hok1
                  by_cases hs2 : hSlotsNever recTyInst (hd.majorIdx + 1) = true
                  · rw [ite_eq_left hs2] at hok1; cases hok1
                    have hc0 := certs_of_hSlotsNever (env := env) (d := d) (T := recTyInst)
                      (args := e.getAppArgs.take hd.majorIdx ++ [hit.major.toExpr]) (by rw [hlen1]; exact hs2)
                    rw [hrtE] at hc0; exact ⟨hc3a, hc0⟩
                  · rw [ite_eq_right hs2] at hok1
                    have hargs1 : ∀ a ∈ hd.args.take hd.majorIdx ++ [hit.major], a.Wf ∧ a.toExpr.constsResolve env = true := fun a ha => by
                      rcases List.mem_append.mp ha with h1 | h2
                      · exact hokArgsOk a (List.mem_of_mem_take h1)
                      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hmajW, hmajC⟩
                    obtain ⟨hc4, hcs⟩ := ih.iotaCertsSpine d true recTyInst [] _ c3a true c4 hrtW hrtC
                      (fun _ hx => nomatch hx) hargs1 rfl hc3a hok1
                    have hcs' := hcs rfl
                    rw [List.map_nil, Expr.instantiateList_nil, hrtE, List.map_append, List.map_take,
                      List.map_singleton, ← hargsE] at hcs'
                    exact ⟨hc4, hcs'⟩
            rcases match_boolRes_opt_eq h with ⟨_, h⟩ | ⟨c5, hok2i, h⟩ | ⟨c5, hok2i, h⟩
            · exact nomatch h
            · cases h
              have hc' : c'.Ok env := by
                by_cases hfast2 : (hSlotsNever hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) &&
                    !(!Nat.beq hd.majorIdx hd.ruleParams)) = true
                · rw [ite_eq_left hfast2] at hok2i; exact nomatch hok2i
                · rw [ite_eq_right hfast2] at hok2i
                  have hcvjName : hit.mr.cvj.name = hit.mr.ctorName := env_find?_name_eq hfcj
                  have hfcjN : env.find? hit.mr.cvj.name = some (.ctorInfo hit.mr.cvj.toConstantVal cnP cnF) := by
                    rw [hcvjName]; exact hfcj
                  obtain ⟨hctW, hctE, hctC, hc4a⟩ := constTyAtH_spec hwf hc4 hfcjN rfl rfl hcvjW (us := hit.mr.usj)
                  cases hpct : constTyAtH hit.mr.cvj hit.mr.usj c4 with
                  | mk ctorTyInst c4a =>
                    rw [hpct] at hctW hctE hctC hc4a; dsimp only at hctW hctE hctC hc4a; simp only [hpct] at hok2i
                    rcases match_boolRes_ft_eq hok2i with ⟨_, hok2i⟩ | ⟨c5a, hst2, hok2i⟩ | ⟨c5a, hst2, hok2i⟩
                    · exact nomatch hok2i
                    · cases hok2i
                      by_cases hsc : (hSlotsNever hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) ||
                          hSlotsNever ctorTyInst (hit.mr.rule.ctorParams + hit.mr.rule.nfields)) = true
                      · rw [ite_eq_left hsc] at hst2; exact nomatch hst2
                      · rw [ite_eq_right hsc] at hst2
                        exact (ih.iotaCertsSpine d true ctorTyInst [] hit.mr.margs c4a false c' hctW hctC
                          (fun _ hx => nomatch hx) hmargsWC rfl hc4a hst2).1
                    · have hc5a : c5a.Ok env := by
                        by_cases hsc : (hSlotsNever hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) ||
                            hSlotsNever ctorTyInst (hit.mr.rule.ctorParams + hit.mr.rule.nfields)) = true
                        · rw [ite_eq_left hsc] at hst2; cases hst2; exact hc4a
                        · rw [ite_eq_right hsc] at hst2
                          exact (ih.iotaCertsSpine d true ctorTyInst [] hit.mr.margs c4a true c5a hctW hctC
                            (fun _ hx => nomatch hx) hmargsWC rfl hc4a hst2).1
                      by_cases hni : (!(!Nat.beq hd.majorIdx hd.ruleParams)) = true
                      · rw [ite_eq_left hni] at hok2i; exact nomatch hok2i
                      · rw [ite_eq_right hni] at hok2i
                        cases hres : hPiResidual ctorTyInst hit.mr.margs with
                        | none => simp only [hres] at hok2i; cases hok2i; exact hc5a
                        | some residual =>
                          simp only [hres] at hok2i
                          obtain ⟨hresW, hresE⟩ := hPiResidual_spec hctW (fun a ha => (hmargsWC a ha).1) hres
                          have hresC : residual.toExpr.constsResolve env = true :=
                            constsResolve_piResidual _ _ _ hctC
                              (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hmargsWC a ha).2) hresE
                          obtain ⟨hgaW, hgaE⟩ := hGetAppArgs_spec hresW
                          exact (ih.defEqList d _ _ c5a false c'
                            (fun a ha => ⟨hgaW a (List.mem_of_mem_drop ha),
                              constsResolve_getAppArgs hresC a.toExpr (hgaE ▸ List.mem_map_of_mem (List.mem_of_mem_drop ha))⟩)
                            (fun a ha => hokArgsOk a (List.mem_of_mem_take (List.mem_of_mem_drop ha))) hc5a hok2i).1
              exact ⟨hc', fun _ ho => nomatch ho⟩
            · have hcerts2AndIdx : c5.Ok env ∧
                  Certs env d true (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                    hit.major.toExpr.getAppArgs ∧
                  ∃ residual : Expr md,
                    (hd.majorIdx ≠ hd.ruleParams →
                      piResidual (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                        hit.major.toExpr.getAppArgs = some residual) ∧
                    (hd.majorIdx ≠ hd.ruleParams →
                      DefEqList env d (residual.getAppArgs.drop hit.mr.rule.ctorParams)
                        ((e.getAppArgs.take hd.majorIdx).drop hd.ruleParams)) := by
                have hmlenE : hit.major.toExpr.getAppArgs.length = hit.mr.rule.ctorParams + hit.mr.rule.nfields := by
                  rw [hmargsE, List.length_map]; exact hmlen
                by_cases hfast2 : (hSlotsNever hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) &&
                    !(!Nat.beq hd.majorIdx hd.ruleParams)) = true
                · rw [ite_eq_left hfast2] at hok2i; cases hok2i
                  simp only [Bool.and_eq_true, Bool.not_not] at hfast2
                  have heqmr : hd.majorIdx = hd.ruleParams := Nat.eq_of_beq_eq_true hfast2.2
                  exact ⟨hc4, certs_of_hSlotsNever_instLevelParams (by rw [hmlenE]; exact hfast2.1),
                    .bvar 0, fun hne => absurd heqmr hne, fun hne => absurd heqmr hne⟩
                · rw [ite_eq_right hfast2] at hok2i
                  have hcvjName : hit.mr.cvj.name = hit.mr.ctorName := env_find?_name_eq hfcj
                  have hfcjN : env.find? hit.mr.cvj.name = some (.ctorInfo hit.mr.cvj.toConstantVal cnP cnF) := by
                    rw [hcvjName]; exact hfcj
                  obtain ⟨hctW, hctE, hctC, hc4a⟩ := constTyAtH_spec hwf hc4 hfcjN rfl rfl hcvjW (us := hit.mr.usj)
                  cases hpct : constTyAtH hit.mr.cvj hit.mr.usj c4 with
                  | mk ctorTyInst c4a =>
                    rw [hpct] at hctW hctE hctC hc4a; dsimp only at hctW hctE hctC hc4a; simp only [hpct] at hok2i
                    rcases match_boolRes_ft_eq hok2i with ⟨_, hok2i⟩ | ⟨_, _, hok2i⟩ | ⟨c5a, hst2, hok2i⟩
                    · exact nomatch hok2i
                    · exact nomatch hok2i
                    · have ⟨hc5a, hcerts2⟩ : c5a.Ok env ∧
                          Certs env d true (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                            hit.major.toExpr.getAppArgs := by
                        by_cases hsc : (hSlotsNever hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) ||
                            hSlotsNever ctorTyInst (hit.mr.rule.ctorParams + hit.mr.rule.nfields)) = true
                        · rw [ite_eq_left hsc] at hst2; cases hst2
                          rcases (Bool.or_eq_true ..).mp hsc with hsC1 | hsC2
                          · exact ⟨hc4a, certs_of_hSlotsNever_instLevelParams (by rw [hmlenE]; exact hsC1)⟩
                          · have hc0 := certs_of_hSlotsNever (env := env) (d := d) (T := ctorTyInst)
                              (args := hit.major.toExpr.getAppArgs) (by rw [hmlenE]; exact hsC2)
                            rw [hctE] at hc0; exact ⟨hc4a, hc0⟩
                        · rw [ite_eq_right hsc] at hst2
                          obtain ⟨hc5a, hcs⟩ := ih.iotaCertsSpine d true ctorTyInst [] hit.mr.margs c4a true c5a hctW hctC
                            (fun _ hx => nomatch hx) hmargsWC rfl hc4a hst2
                          have hcs' := hcs rfl
                          rw [List.map_nil, Expr.instantiateList_nil, hctE, ← hmargsE] at hcs'
                          exact ⟨hc5a, hcs'⟩
                      by_cases hni : (!(!Nat.beq hd.majorIdx hd.ruleParams)) = true
                      · rw [ite_eq_left hni] at hok2i; cases hok2i
                        simp only [Bool.not_not] at hni
                        have heqmr : hd.majorIdx = hd.ruleParams := Nat.eq_of_beq_eq_true hni
                        exact ⟨hc5a, hcerts2, .bvar 0, fun hne => absurd heqmr hne, fun hne => absurd heqmr hne⟩
                      · rw [ite_eq_right hni] at hok2i
                        cases hres : hPiResidual ctorTyInst hit.mr.margs with
                        | none => simp only [hres] at hok2i; exact nomatch hok2i
                        | some residual =>
                          simp only [hres] at hok2i
                          obtain ⟨hresW, hresE⟩ := hPiResidual_spec hctW (fun a ha => (hmargsWC a ha).1) hres
                          have hresC : residual.toExpr.constsResolve env = true :=
                            constsResolve_piResidual _ _ _ hctC
                              (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hmargsWC a ha).2) hresE
                          obtain ⟨hgaW, hgaE⟩ := hGetAppArgs_spec hresW
                          obtain ⟨hc5, hdl⟩ := ih.defEqList d _ _ c5a true c5
                            (fun a ha => ⟨hgaW a (List.mem_of_mem_drop ha),
                              constsResolve_getAppArgs hresC a.toExpr (hgaE ▸ List.mem_map_of_mem (List.mem_of_mem_drop ha))⟩)
                            (fun a ha => hokArgsOk a (List.mem_of_mem_take (List.mem_of_mem_drop ha))) hc5a hok2i
                          refine ⟨hc5, hcerts2, residual.toExpr, fun _ => ?_, fun _ => ?_⟩
                          · dsimp only [ConstantInfo.toConstantVal, HConstantVal.toConstantVal] at hctE ⊢
                            rw [← hctE, hmargsE]; exact hresE
                          · have hdl' := hdl rfl
                            rw [List.map_drop, hgaE, List.map_drop, List.map_take, ← hargsE] at hdl'
                            exact hdl'
              obtain ⟨hc5, hcerts2, residual, hresP, hidxP⟩ := hcerts2AndIdx
              have hredMajE : Red env d (e.getAppArgs.getD hd.majorIdx (.bvar 0)) hit.major.toExpr := by
                rw [← hrawToE]; exact hredMaj
              have hlevE : ∀ φ, Level.EvalEqList φ hit.mr.usj
                  (recFireComparands hit.mr.rule.toRecRule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
                    e.getAppArgs hd.ruleParams).1 := by
                rw [hargsE, ← hcompSpec.2.1]; exact hlvlS rfl
              have hrlFind' : (hd.rules.map HRecRule.toRecRule).find? (fun r' => r'.ctor == hit.mr.ctorName) =
                  some hit.mr.rule.toRecRule := findRecRuleByCtor_eq_find? .. ▸ hrlFind
              have hrlCtor : hit.mr.rule.toRecRule.ctor = hit.mr.ctorName := findRecRuleByCtor_ctor_eq hrlFind
              have hparamOk' : hit.mr.rule.toRecRule.compareParams = true →
                  DefEqList env d (hit.major.toExpr.getAppArgs.take hit.mr.rule.toRecRule.ctorParams)
                    (recFireComparands hit.mr.rule.toRecRule hd.cv.toConstantVal.levelParams hd.us
                      hit.mr.cvj.toConstantVal.levelParams e.getAppArgs hd.ruleParams).2 := fun hcp =>
                hparamOk (hRecRule_compareParams_eq hit.mr.rule ▸ hcp)
              have hiota : Red env d e
                  (Expr.mkAppN (hit.mr.rule.rhs.toExpr.instantiateLevelParams hd.cv.levelParams hd.us)
                    (e.getAppArgs.take hd.ruleParams ++ hit.major.toExpr.getAppArgs.drop hit.mr.rule.ctorParams)) :=
                Red.iota hfn hokFind halenE hokUsLen hredMajE hmfn hfcj hrlFind'
                  (by rw [hmargsE, List.length_map]; exact hmlen) hneInert hlevE hparamOk' hcerts1 hcerts2 hresP hidxP
              obtain ⟨hrhsW, hrhsE, hrhsC, hc6⟩ :=
                ruleBodyAtH_spec hwf hc5 hokFind (hrlCtor.symm ▸ hrlFind) hrlW.2 rfl (us := hd.us)
              rw [hrlCtor] at hrhsW hrhsE hrhsC hc6
              dsimp only [HConstantVal.toConstantVal, HRecRule.toRecRule] at hrhsW hrhsE hrhsC hc6
              have hrhsFv : fvarBoundDeep (ruleBodyAtH hd.recName hit.mr.ctorName hd.cv.levelParams hd.us hit.mr.rule.rhs c5).1.toExpr ≤ d := by
                have hscRhs : hit.mr.rule.rhs.toExpr.hasFvar = false :=
                  (hSC.rhs hokFind _ (List.mem_map_of_mem hrlMem)).1
                rw [hrhsE, fvarBoundDeep_instLevelParams, fvarBoundDeep_of_hasFvar_false _ hscRhs]
                exact Nat.zero_le d
              let rhsArgs := hd.args.take hd.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams
              have hrhsArgsWC : ∀ a ∈ rhsArgs, a.Wf ∧ a.toExpr.constsResolve env = true := fun a ha => by
                rcases List.mem_append.mp ha with h1 | h2
                · exact hokArgsOk a (List.mem_of_mem_take h1)
                · exact hmargsWC a (List.mem_of_mem_drop h2)
              have hrhsArgsE : rhsArgs.map HExpr.toExpr =
                  e.getAppArgs.take hd.ruleParams ++ hit.major.toExpr.getAppArgs.drop hit.mr.rule.ctorParams := by
                simp only [rhsArgs, List.map_append, List.map_take, List.map_drop, hargsE, hmargsE]
              have hrhsArgsFv : (∀ a ∈ hd.args, fvarBoundDeep a.toExpr ≤ d) →
                  ∀ a ∈ rhsArgs, fvarBoundDeep a.toExpr ≤ d := fun hfv a ha => by
                rcases List.mem_append.mp ha with h1 | h2
                · exact hfv a (List.mem_of_mem_take h1)
                · have hmemM : a.toExpr ∈ hit.major.toExpr.getAppArgs := by
                    rw [hmargsE]; exact List.mem_map_of_mem (List.mem_of_mem_drop h2)
                  exact fvarBoundDeep_getAppArgs_le (hmajFv (hfv rawMajor hrawMem)) _ hmemM
              cases hprb : ruleBodyAtH hd.recName hit.mr.ctorName hd.cv.levelParams hd.us hit.mr.rule.rhs c5 with
              | mk rhsInst c6 =>
                rw [hprb] at hrhsW hrhsE hrhsC hc6 hrhsFv
                dsimp only at hrhsW hrhsE hrhsC hc6 hrhsFv
                simp only [hprb] at h
                by_cases hbeta : (hExprIsLam rhsInst && hAllBVarClosed rhsArgs) = true
                · rw [ite_eq_left hbeta] at h
                  have hclA : hAllBVarClosed rhsArgs = true := (Bool.and_eq_true .. |>.mp hbeta).2
                  have hcl0 : ∀ a ∈ rhsArgs, a.Wf ∧ a.toExpr.bvarBound = 0 := fun a ha =>
                    ⟨(hrhsArgsWC a ha).1, (hAllBVarClosed_iff (fun x hx => (hrhsArgsWC x hx).1)).mp hclA a ha⟩
                  obtain ⟨hbpW, hbpSubW, hbpRestW, hbpRed⟩ :=
                    hPeelBetaNever_spec (env := env) (d := d) hrhsW (fun _ hx => False.elim (List.not_mem_nil hx)) hcl0
                  obtain ⟨hbpC, hbpSubC, hbpRestC, hbpFv⟩ :=
                    hPeelBetaNever_consts_fvar (env := env) (d := d) hrhsC (fun _ hx => False.elim (List.not_mem_nil hx))
                      (fun a ha => (hrhsArgsWC a ha).2)
                  rw [List.map_nil, Expr.instantiateList_nil, hrhsE, hrhsArgsE] at hbpRed
                  obtain ⟨hbdW, hbdE, hc7⟩ := CheckCache.instListClosedC_spec hc6 hbpW
                    (fun s hs => (hbpSubW s hs).1) (fun s hs => (hbpSubW s hs).2) 0
                  have hbdC : (c6.instListClosedC (hPeelBetaNever rhsInst [] rhsArgs).expr
                      (hPeelBetaNever rhsInst [] rhsArgs).subsRev 0).val.toExpr.constsResolve env = true := by
                    rw [hbdE]
                    exact constsResolve_instantiateList _ _ 0 hbpC (fun x hx => by
                      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hbpSubC s hs)
                  split at h
                  · rename_i hrest'
                    have hrest : (hPeelBetaNever rhsInst [] rhsArgs).rest = [] := hrest'
                    rw [hrest] at hbpRed
                    cases h
                    refine ⟨hc7, fun out ho => ?_⟩; obtain rfl := Option.some.inj ho
                    refine ⟨hbdW, hbdC, fun hfv => ?_, ?_⟩
                    · obtain ⟨h1, h2, _⟩ := hbpFv ⟨hrhsFv, (fun _ hx => False.elim (List.not_mem_nil hx)), hrhsArgsFv hfv⟩
                      rw [hbdE]
                      exact fvarBoundDeep_instantiateList_le _ _ 0 h1 (fun x hx => by
                        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h2 s hs)
                    · rw [hbdE]; simp only [List.map_nil, Expr.mkAppN, List.foldl_nil] at hbpRed
                      exact .trans hiota hbpRed
                  · rename_i r0 rs0 hrest'
                    have hrest : (hPeelBetaNever rhsInst [] rhsArgs).rest = r0 :: rs0 := hrest'
                    obtain ⟨happW, happE, hc8⟩ := CheckCache.mkAppNC_spec hc7 hbdW
                      (args := (hPeelBetaNever rhsInst [] rhsArgs).rest) (fun a ha => (hbpRestW a ha).1)
                    cases h
                    refine ⟨hc8, fun out ho => ?_⟩; obtain rfl := Option.some.inj ho
                    refine ⟨happW, ?_, fun hfv => ?_, ?_⟩
                    · rw [happE]
                      exact constsResolve_mkAppN _ _ hbdC (fun x hx => by
                        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hbpRestC a ha)
                    · obtain ⟨h1, h2, h3⟩ := hbpFv ⟨hrhsFv, (fun _ hx => False.elim (List.not_mem_nil hx)), hrhsArgsFv hfv⟩
                      rw [happE, hbdE]
                      exact fvarBoundDeep_mkAppN_le _ _
                        (fvarBoundDeep_instantiateList_le _ _ 0 h1 (fun x hx => by
                          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h2 s hs))
                        (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h3 a ha)
                    · rw [happE, hbdE]; exact .trans hiota hbpRed
                · rw [ite_eq_right hbeta] at h
                  obtain ⟨happW, happE, hc7⟩ := CheckCache.mkAppNC_spec hc6 hrhsW (args := rhsArgs)
                    (fun a ha => (hrhsArgsWC a ha).1)
                  cases h
                  refine ⟨hc7, fun out ho => ?_⟩; obtain rfl := Option.some.inj ho
                  have happC : (c6.mkAppNC rhsInst rhsArgs).val.toExpr.constsResolve env = true := by
                    rw [happE]
                    exact constsResolve_mkAppN _ _ hrhsC (fun x hx => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hrhsArgsWC a ha).2)
                  refine ⟨happW, happC, fun hfv => ?_, ?_⟩
                  · rw [happE]
                    exact fvarBoundDeep_mkAppN_le _ _ hrhsFv (fun x hx => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hrhsArgsFv hfv a ha)
                  · rw [happE, hrhsE, hrhsArgsE]; exact hiota

private theorem mkAppN_append_eq' {md : Mode} : ∀ (xs ys : List (Expr md)) (f : Expr md),
    Expr.mkAppN (Expr.mkAppN f xs) ys = Expr.mkAppN f (xs ++ ys)
  | [], _, _ => rfl
  | a :: as, ys, f => mkAppN_append_eq' as ys (.app f a)

private theorem hClassifyProjHead_extra {md : Mode} {fn' : HExpr md} {argsRev : List (HExpr md)} :
    (∀ lamFn bArgs, hClassifyProjHead fn' argsRev = .beta lamFn bArgs →
      lamFn = fn' ∧ bArgs = argsRev.reverse) ∧
    (∀ n us cArgsRev, hClassifyProjHead fn' argsRev = .constSpine n us cArgsRev →
      ∀ {d : Nat}, fn'.Wf → fvarBoundDeep fn'.toExpr ≤ d →
        (∀ a ∈ argsRev, fvarBoundDeep a.toExpr ≤ d) →
        ∀ a ∈ cArgsRev, fvarBoundDeep a.toExpr ≤ d) := by
  constructor
  · intro lamFn bArgs h
    cases fn' with
    | lam _ _ _ _ _ =>
      simp only [hClassifyProjHead, HProjHeadAction.beta.injEq] at h
      exact ⟨h.1.symm, by rw [← h.2, hListRevFast_eq]⟩
    | app _ _ _ _ =>
      unfold hClassifyProjHead at h; dsimp only at h
      cases hhd : hExprAsConst? (hCollectAppSpineRev _).fn with
      | none => rw [hhd] at h; exact nomatch h
      | some _ => rw [hhd] at h; exact nomatch h
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h
  · intro n us cArgsRev h d hfnW hfnFv hargsFv a ha
    cases fn' with
    | const _ _ _ _ =>
      simp only [hClassifyProjHead, HProjHeadAction.constSpine.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact hargsFv a ha
    | app h0 m0 f0 a0 =>
      unfold hClassifyProjHead at h; dsimp only at h
      cases hhd : hExprAsConst? (hCollectAppSpineRev _).fn with
      | none => rw [hhd] at h; exact nomatch h
      | some hd =>
        rw [hhd] at h; simp only [HProjHeadAction.constSpine.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        rcases List.mem_append.mp ha with h1 | h2
        · exact hargsFv a h1
        · obtain ⟨_, _, _, hspAE⟩ := hCollectAppSpineRev_spec hfnW
          have hmem : a.toExpr ∈ (HExpr.app h0 m0 f0 a0).toExpr.getAppArgs := by
            rw [← List.reverse_reverse (HExpr.app h0 m0 f0 a0).toExpr.getAppArgs, ← hspAE]
            exact List.mem_reverse.mpr (List.mem_map_of_mem h2)
          exact fvarBoundDeep_getAppArgs_le hfnFv a.toExpr hmem
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem match_list_res_eq {md : Mode} {x : List (HExpr md)}
    {fNil : CacheRes md} {fCons : HExpr md → List (HExpr md) → CacheRes md} {y : CacheRes md}
    (h : (match x with | [] => fNil | a :: as => fCons a as) = y) :
    (x = [] ∧ fNil = y) ∨ (∃ a as, x = a :: as ∧ fCons a as = y) := by
  cases x with
  | nil => exact Or.inl ⟨rfl, h⟩
  | cons a as => exact Or.inr ⟨a, as, rfl, h⟩

private theorem match_cacheRes_ok_err_eq {md : Mode} {x : CacheRes md}
    {fOk : HExpr md → CheckCache md → CacheRes md} {fErr : CacheRes md} {y : CacheRes md}
    (h : (match x with | .ok e c => fOk e c | .err => fErr) = y) :
    (∃ e c, x = .ok e c ∧ fOk e c = y) ∨ (x = .err ∧ fErr = y) := by
  cases x with
  | ok e c => exact Or.inl ⟨e, c, rfl, h⟩
  | err => exact Or.inr ⟨rfl, h⟩

private theorem match_hexpr_head_res_eq {md : Mode} {x : HExpr md}
    {fLam : CacheRes md}
    {fConst : Key md → List Level → CacheRes md}
    {fProj fVal fErr y : CacheRes md}
    (h : (match x with
      | .lam _ _ _ _ _ => fLam
      | .const _ _ n us => fConst n us
      | .proj _ _ _ _ _ => fProj
      | .fvar _ _ _ _ | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ | .app _ _ _ _ => fVal
      | .letE _ _ _ _ _ _ | .bvar _ _ _ => fErr) = y) :
    ((∃ h m ty b mb, x = .lam h m ty b mb) ∧ fLam = y) ∨
    (∃ h m n us, x = .const h m n us ∧ fConst n us = y) ∨
    ((∃ h m sn i pe, x = .proj h m sn i pe) ∧ fProj = y) ∨
    fVal = y ∨ fErr = y := by
  cases x with
  | lam h0 m0 ty b mb => exact Or.inl ⟨⟨h0, m0, ty, b, mb, rfl⟩, h⟩
  | const h0 m0 n us => exact Or.inr (Or.inl ⟨h0, m0, n, us, rfl, h⟩)
  | proj h0 m0 sn i pe => exact Or.inr (Or.inr (Or.inl ⟨⟨h0, m0, sn, i, pe, rfl⟩, h⟩))
  | fvar _ _ _ _ | sort _ _ _ | forallE _ _ _ _ _ | lit _ _ _ | app _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | letE _ _ _ _ _ _ | bvar _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem match_projHead_res_eq {md : Mode} {x : HProjHeadAction md}
    {fBeta : HExpr md → List (HExpr md) → CacheRes md}
    {fConst : Key md → List Level → List (HExpr md) → CacheRes md}
    {fStuck : CacheRes md} {y : CacheRes md}
    (h : (match x with
      | .beta lamFn bArgs => fBeta lamFn bArgs
      | .constSpine n us cArgsRev => fConst n us cArgsRev
      | .stuck => fStuck) = y) :
    (∃ lamFn bArgs, x = .beta lamFn bArgs ∧ fBeta lamFn bArgs = y) ∨
    (∃ n us cArgsRev, x = .constSpine n us cArgsRev ∧ fConst n us cArgsRev = y) ∨
    (x = .stuck ∧ fStuck = y) := by
  cases x with
  | beta lamFn bArgs => exact Or.inl ⟨lamFn, bArgs, rfl, h⟩
  | constSpine n us cArgsRev => exact Or.inr (Or.inl ⟨n, us, cArgsRev, rfl, h⟩)
  | stuck => exact Or.inr (Or.inr ⟨rfl, h⟩)

private theorem match_optRecHead_res_eq {md : Mode} {x : Option (HIotaRecHead md)}
    {fN : CacheRes md} {fS : HIotaRecHead md → CacheRes md} {y : CacheRes md}
    (h : (match x with | none => fN | some hd => fS hd) = y) :
    (x = none ∧ fN = y) ∨ (∃ hd, x = some hd ∧ fS hd = y) := by
  cases x with
  | none => exact Or.inl ⟨rfl, h⟩
  | some hd => exact Or.inr ⟨hd, rfl, h⟩

private theorem match_optProj_res_eq {md : Mode} {x : Option (HProjEntry md)}
    {fN : CacheRes md} {fS : HProjEntry md → CacheRes md} {y : CacheRes md}
    (h : (match x with | none => fN | some e => fS e) = y) :
    (x = none ∧ fN = y) ∨ (∃ e, x = some e ∧ fS e = y) := by
  cases x with
  | none => exact Or.inl ⟨rfl, h⟩
  | some e => exact Or.inr ⟨e, rfl, h⟩

private theorem match_whnfKind_res_eq {md : Mode} {x : WhnfKind}
    {fVal fErr fConst fRedex y : CacheRes md}
    (h : (match x with | .val => fVal | .err => fErr | .constHead => fConst | .redex => fRedex) = y) :
    (x = .val ∧ fVal = y) ∨ (x = .err ∧ fErr = y) ∨
    (x = .constHead ∧ fConst = y) ∨ (x = .redex ∧ fRedex = y) := by
  cases x with
  | val => exact Or.inl ⟨rfl, h⟩
  | err => exact Or.inr (Or.inl ⟨rfl, h⟩)
  | constHead => exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  | redex => exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

private theorem match_optExpr_res_eq {md : Mode} {x : Option (HExpr md)}
    {fS : HExpr md → CacheRes md} {fN : CacheRes md} {y : CacheRes md}
    (h : (match x with | some e => fS e | none => fN) = y) :
    (∃ e, x = some e ∧ fS e = y) ∨ (x = none ∧ fN = y) := by
  cases x with
  | some e => exact Or.inl ⟨e, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

private theorem match_optExpr_nf_res_eq {md : Mode} {x : Option (HExpr md)}
    {fN : CacheRes md} {fS : HExpr md → CacheRes md} {y : CacheRes md}
    (h : (match x with | none => fN | some e => fS e) = y) :
    (x = none ∧ fN = y) ∨ (∃ e, x = some e ∧ fS e = y) := by
  cases x with
  | none => exact Or.inl ⟨rfl, h⟩
  | some e => exact Or.inr ⟨e, rfl, h⟩

private theorem match_optRes_ns_res_eq {md : Mode} {x : CacheOptRes md}
    {fErr : CacheRes md} {fNone : CheckCache md → CacheRes md}
    {fSome : HExpr md → CheckCache md → CacheRes md} {y : CacheRes md}
    (h : (match x with | .err => fErr | .ok none c => fNone c | .ok (some e) c => fSome e c) = y) :
    (x = .err ∧ fErr = y) ∨
    (∃ c, x = .ok none c ∧ fNone c = y) ∨
    (∃ e c, x = .ok (some e) c ∧ fSome e c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok oe c =>
    cases oe with
    | none => exact Or.inr (Or.inl ⟨c, rfl, h⟩)
    | some e => exact Or.inr (Or.inr ⟨e, c, rfl, h⟩)

private theorem step_whnfCore_beta (ih : CoreCachedSound env ctx fuel)
    {cheap : Bool} {d : Nat} {e lamFn : HExpr md} {bArgs : List (HExpr md)} {c0 : CheckCache md}
    {out : HExpr md} {c' : CheckCache md}
    (hlamW : lamFn.Wf) (hlamC : lamFn.toExpr.constsResolve env = true)
    (hargsWC : ∀ a ∈ bArgs, a.Wf ∧ a.toExpr.constsResolve env = true)
    (hc0 : c0.Ok env)
    (hbv : Nat.beq (HExpr.bvarBound e) 0 = true → ∀ a ∈ bArgs, a.toExpr.bvarBound = 0)
    (h : (if Nat.beq (HExpr.bvarBound e) 0 then
            let bp := hPeelBetaNever lamFn [] bArgs
            match bp.rest with
            | [] =>
              let ⟨e', c1⟩ := c0.instListClosedC bp.expr bp.subsRev 0
              if hExprIsLam e' then .ok e' c1
              else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap d e' c1
              else .ok e' c1
            | _ :: _ =>
              if hExprIsLam bp.expr then
                whnfBetaSpineCached fuel ctx cheap d bp.expr bp.subsRev bp.rest c0
              else
                let ⟨h', c1⟩ := c0.instListClosedC bp.expr bp.subsRev 0
                let ⟨e', c2⟩ := c1.mkAppNC h' bp.rest
                if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap d e' c2
                else .ok e' c2
          else whnfBetaSpineCached fuel ctx cheap d lamFn [] bArgs c0) = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    ((fvarBoundDeep lamFn.toExpr ≤ d ∧ ∀ a ∈ bArgs, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d (Expr.mkAppN lamFn.toExpr (bArgs.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
  by_cases hbb : Nat.beq (HExpr.bvarBound e) 0 = true
  · rw [ite_eq_left hbb] at h
    have hcl0 : ∀ a ∈ bArgs, a.Wf ∧ a.toExpr.bvarBound = 0 := fun a ha =>
      ⟨(hargsWC a ha).1, hbv hbb a ha⟩
    obtain ⟨hbpW, hbpSubW, hbpRestW, hbpRed⟩ :=
      hPeelBetaNever_spec (env := env) (d := d) hlamW (fun _ hx => False.elim (List.not_mem_nil hx)) hcl0
    obtain ⟨hbpC, hbpSubC, hbpRestC, hbpFv⟩ :=
      hPeelBetaNever_consts_fvar (env := env) (d := d) hlamC (fun _ hx => False.elim (List.not_mem_nil hx))
        (fun a ha => (hargsWC a ha).2)
    rw [List.map_nil, Expr.instantiateList_nil] at hbpRed
    rcases match_list_res_eq h with ⟨hrest, h⟩ | ⟨r0, rs0, hrest, h⟩
    · rw [hrest] at hbpRed
      simp only [List.map_nil, Expr.mkAppN, List.foldl_nil] at hbpRed
      obtain ⟨he'W, he'E, hc1⟩ := CheckCache.instListClosedC_spec hc0 hbpW
        (fun s hs => (hbpSubW s hs).1) (fun s hs => (hbpSubW s hs).2) 0
      split at h; rename_i e' c1 he'R
      rw [he'R] at he'W he'E hc1
      have he'C : e'.toExpr.constsResolve env = true := by
        rw [he'E]
        exact constsResolve_instantiateList _ _ 0 hbpC (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hbpSubC s hs)
      have he'Fv : (fvarBoundDeep lamFn.toExpr ≤ d ∧ ∀ a ∈ bArgs, fvarBoundDeep a.toExpr ≤ d) →
          fvarBoundDeep e'.toExpr ≤ d := fun ⟨hfvl, hfva⟩ => by
        obtain ⟨h1, h2, _⟩ := hbpFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)), hfva⟩
        rw [he'E]
        exact fvarBoundDeep_instantiateList_le _ _ 0 h1 (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h2 s hs)
      have hred1 : Red env d (Expr.mkAppN lamFn.toExpr (bArgs.map HExpr.toExpr)) e'.toExpr := by
        rw [he'E]; exact hbpRed
      by_cases hlam : hExprIsLam e' = true
      · rw [ite_eq_left hlam] at h; cases h; exact ⟨he'W, he'C, he'Fv, hred1, hc1⟩
      · rw [ite_eq_right hlam] at h
        by_cases hnw : hExprNeedsWhnfCore e' = true
        · rw [ite_eq_left hnw] at h
          obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCoreStep cheap d e' c1 out c' he'W he'C hc1 h
          exact ⟨hoW, hoC, fun hf => hoFv (he'Fv hf), .trans hred1 hred2, hc'⟩
        · rw [ite_eq_right hnw] at h; cases h; exact ⟨he'W, he'C, he'Fv, hred1, hc1⟩
    · by_cases hlam : hExprIsLam (hPeelBetaNever lamFn [] bArgs).expr = true
      · rw [ite_eq_left hlam] at h
        have hsubsCl : hAllBVarClosed (hPeelBetaNever lamFn [] bArgs).subsRev = true :=
          (hAllBVarClosed_iff (fun s hs => (hbpSubW s hs).1)).mpr (fun s hs => (hbpSubW s hs).2)
        obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfBetaSpine cheap d _ _ _ c0 out c' hbpW hbpC
          (fun s hs => ⟨(hbpSubW s hs).1, hbpSubC s hs⟩)
          (fun a ha => ⟨(hbpRestW a ha).1, hbpRestC a ha⟩) hsubsCl hc0 h
        refine ⟨hoW, hoC, fun ⟨hfvl, hfva⟩ => ?_, .trans hbpRed hred2, hc'⟩
        exact hoFv (hbpFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)), hfva⟩)
      · rw [ite_eq_right hlam] at h
        obtain ⟨hh'W, hh'E, hc1⟩ := CheckCache.instListClosedC_spec hc0 hbpW
          (fun s hs => (hbpSubW s hs).1) (fun s hs => (hbpSubW s hs).2) 0
        split at h; rename_i h' c1 hh'R
        rw [hh'R] at hh'W hh'E hc1
        obtain ⟨he'W, he'E, hc2⟩ := CheckCache.mkAppNC_spec hc1 hh'W
          (args := (hPeelBetaNever lamFn [] bArgs).rest) (fun a ha => (hbpRestW a ha).1)
        split at h; rename_i e' c2 he'R
        rw [he'R] at he'W he'E hc2
        have hh'C : h'.toExpr.constsResolve env = true := by
          rw [hh'E]
          exact constsResolve_instantiateList _ _ 0 hbpC (fun x hx => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hbpSubC s hs)
        have he'C : e'.toExpr.constsResolve env = true := by
          rw [he'E]
          exact constsResolve_mkAppN _ _ hh'C (fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hbpRestC a ha)
        have he'Fv : (fvarBoundDeep lamFn.toExpr ≤ d ∧ ∀ a ∈ bArgs, fvarBoundDeep a.toExpr ≤ d) →
            fvarBoundDeep e'.toExpr ≤ d := fun ⟨hfvl, hfva⟩ => by
          obtain ⟨h1, h2, h3⟩ := hbpFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)), hfva⟩
          rw [he'E, hh'E]
          exact fvarBoundDeep_mkAppN_le _ _
            (fvarBoundDeep_instantiateList_le _ _ 0 h1 (fun x hx => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h2 s hs))
            (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h3 a ha)
        have hred1 : Red env d (Expr.mkAppN lamFn.toExpr (bArgs.map HExpr.toExpr)) e'.toExpr := by
          rw [he'E, hh'E]; exact hbpRed
        by_cases hnw : hExprNeedsWhnfCore e' = true
        · rw [ite_eq_left hnw] at h
          obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCoreStep cheap d e' c2 out c' he'W he'C hc2 h
          exact ⟨hoW, hoC, fun hf => hoFv (he'Fv hf), .trans hred1 hred2, hc'⟩
        · rw [ite_eq_right hnw] at h; cases h; exact ⟨he'W, he'C, he'Fv, hred1, hc2⟩
  · rw [ite_eq_right hbb] at h
    obtain ⟨hoW, hoC, hoFv, hred, hc'⟩ := ih.whnfBetaSpine cheap d lamFn [] bArgs c0 out c'
      hlamW hlamC (fun _ hx => False.elim (List.not_mem_nil hx)) hargsWC rfl hc0 h
    rw [List.map_nil, Expr.instantiateList_nil] at hred
    exact ⟨hoW, hoC, fun ⟨hfvl, hfva⟩ => hoFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)), hfva⟩, hred, hc'⟩

private theorem step_whnfCore_beta_arr (ih : CoreCachedSound env ctx fuel)
    {cheap : Bool} {d : Nat} {e lamFn : HExpr md} {argsRev : Array (HExpr md)} {c0 : CheckCache md}
    {out : HExpr md} {c' : CheckCache md}
    (hlamW : lamFn.Wf) (hlamC : lamFn.toExpr.constsResolve env = true)
    (hargsWC : ∀ a ∈ argsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true)
    (hc0 : c0.Ok env)
    (hbv : Nat.beq (HExpr.bvarBound e) 0 = true → ∀ a ∈ argsRev.toList, a.toExpr.bvarBound = 0)
    (h : (if Nat.beq (HExpr.bvarBound e) 0 then
            let bp := hPeelBetaNeverArr lamFn argsRev.size
            let rem := argsRev.size - bp.consumed
            if Nat.beq rem 0 then
              let ⟨e', c1⟩ := c0.instArrRevRangeC bp.expr argsRev 0 bp.consumed 0
              if hExprIsLam e' then .ok e' c1
              else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap d e' c1
              else .ok e' c1
            else if hExprIsLam bp.expr then
              let subsRev := hArrSliceToList argsRev rem bp.consumed
              let rest := hArrRevDropFwdToList argsRev bp.consumed
              whnfBetaSpineCached fuel ctx cheap d bp.expr subsRev rest c0
            else
              let ⟨h', c1⟩ := c0.instArrRevRangeC bp.expr argsRev rem bp.consumed 0
              let ⟨e', c2⟩ := c1.mkAppNArrRevDropC h' argsRev bp.consumed
              if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap d e' c2
              else .ok e' c2
          else whnfBetaSpineCached fuel ctx cheap d lamFn [] (hArrRevToList argsRev) c0) = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    ((fvarBoundDeep lamFn.toExpr ≤ d ∧ ∀ a ∈ argsRev.toList, fvarBoundDeep a.toExpr ≤ d) →
      fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d (Expr.mkAppN lamFn.toExpr (argsRev.toList.reverse.map HExpr.toExpr)) out.toExpr ∧
    c'.Ok env := by
  by_cases hbb : Nat.beq (HExpr.bvarBound e) 0 = true
  · rw [ite_eq_left hbb] at h
    have hcl0 : ∀ a ∈ argsRev.toList.reverse, a.Wf ∧ a.toExpr.bvarBound = 0 := fun a ha =>
      let ha' := List.mem_reverse.mp ha
      ⟨(hargsWC a ha').1, hbv hbb a ha'⟩
    obtain ⟨hbpW, hbpSubW, hbpRestW, hbpRed⟩ :=
      hPeelBetaNever_spec (env := env) (d := d) hlamW (fun _ hx => False.elim (List.not_mem_nil hx)) hcl0
    obtain ⟨hbpC, hbpSubC, hbpRestC, hbpFv⟩ :=
      hPeelBetaNever_consts_fvar (env := env) (d := d) hlamC (fun _ hx => False.elim (List.not_mem_nil hx))
        (fun a ha => (hargsWC a (List.mem_reverse.mp ha)).2)
    rw [List.map_nil, Expr.instantiateList_nil] at hbpRed
    obtain ⟨hbaExpr, hbaCons, hbaLe, hbpSubsEq, hbpRestEq⟩ := hPeelBetaNeverArr_eq lamFn argsRev
    by_cases hrem : Nat.beq (argsRev.size - (hPeelBetaNeverArr lamFn argsRev.size).consumed) 0 = true
    · rw [ite_eq_left hrem] at h
      have hrem0 : argsRev.size - (hPeelBetaNeverArr lamFn argsRev.size).consumed = 0 :=
        Nat.eq_of_beq_eq_true hrem
      have hrestNil : (hPeelBetaNever lamFn [] argsRev.toList.reverse).rest = [] := by
        rw [hbpRestEq]
        exact List.drop_eq_nil_of_le (by rw [List.length_reverse, Array.length_toList]; omega)
      rw [hrestNil] at hbpRed
      simp only [List.map_nil, Expr.mkAppN, List.foldl_nil] at hbpRed
      have hbound0 : 0 + (hPeelBetaNeverArr lamFn argsRev.size).consumed ≤ argsRev.size := by omega
      obtain ⟨he'W, he'E, hc1⟩ := CheckCache.instArrRevRangeC_spec hc0 hbound0
        (hbaExpr.symm ▸ hbpW) (fun a ha => (hargsWC a ha).1) (fun a ha => hbv hbb a ha) 0
      split at h; rename_i e' c1 he'R
      rw [he'R] at he'W he'E hc1
      have he'E' : e'.toExpr =
          (hPeelBetaNever lamFn [] argsRev.toList.reverse).expr.toExpr.instantiateList
            ((hPeelBetaNever lamFn [] argsRev.toList.reverse).subsRev.map HExpr.toExpr) 0 := by
        rw [he'E, hbaExpr, hbpSubsEq, hrem0]
      have he'C : e'.toExpr.constsResolve env = true := by
        rw [he'E']
        exact constsResolve_instantiateList _ _ 0 hbpC (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hbpSubC s hs)
      have he'Fv : (fvarBoundDeep lamFn.toExpr ≤ d ∧ ∀ a ∈ argsRev.toList, fvarBoundDeep a.toExpr ≤ d) →
          fvarBoundDeep e'.toExpr ≤ d := fun ⟨hfvl, hfva⟩ => by
        obtain ⟨h1, h2, _⟩ := hbpFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)),
          fun a ha => hfva a (List.mem_reverse.mp ha)⟩
        rw [he'E']
        exact fvarBoundDeep_instantiateList_le _ _ 0 h1 (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h2 s hs)
      have hred1 : Red env d (Expr.mkAppN lamFn.toExpr (argsRev.toList.reverse.map HExpr.toExpr)) e'.toExpr := by
        rw [he'E']; exact hbpRed
      by_cases hlam : hExprIsLam e' = true
      · rw [ite_eq_left hlam] at h; cases h; exact ⟨he'W, he'C, he'Fv, hred1, hc1⟩
      · rw [ite_eq_right hlam] at h
        by_cases hnw : hExprNeedsWhnfCore e' = true
        · rw [ite_eq_left hnw] at h
          obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCoreStep cheap d e' c1 out c' he'W he'C hc1 h
          exact ⟨hoW, hoC, fun hf => hoFv (he'Fv hf), .trans hred1 hred2, hc'⟩
        · rw [ite_eq_right hnw] at h; cases h; exact ⟨he'W, he'C, he'Fv, hred1, hc1⟩
    · rw [ite_eq_right hrem] at h
      have hboundR : (argsRev.size - (hPeelBetaNeverArr lamFn argsRev.size).consumed) +
          (hPeelBetaNeverArr lamFn argsRev.size).consumed ≤ argsRev.size := by omega
      by_cases hlam : hExprIsLam (hPeelBetaNeverArr lamFn argsRev.size).expr = true
      · rw [ite_eq_left hlam] at h
        have hsubsEq : hArrSliceToList argsRev (argsRev.size - (hPeelBetaNeverArr lamFn argsRev.size).consumed)
            (hPeelBetaNeverArr lamFn argsRev.size).consumed =
            (hPeelBetaNever lamFn [] argsRev.toList.reverse).subsRev := by
          rw [hArrSliceToList_eq argsRev _ _ hboundR, ← hbpSubsEq]
        have hrestEq : hArrRevDropFwdToList argsRev (hPeelBetaNeverArr lamFn argsRev.size).consumed =
            (hPeelBetaNever lamFn [] argsRev.toList.reverse).rest := by
          rw [hArrRevDropFwdToList_eq, ← hbpRestEq]
        rw [hbaExpr, hsubsEq, hrestEq] at h
        have hsubsCl : hAllBVarClosed (hPeelBetaNever lamFn [] argsRev.toList.reverse).subsRev = true :=
          (hAllBVarClosed_iff (fun s hs => (hbpSubW s hs).1)).mpr (fun s hs => (hbpSubW s hs).2)
        obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfBetaSpine cheap d _ _ _ c0 out c' hbpW hbpC
          (fun s hs => ⟨(hbpSubW s hs).1, hbpSubC s hs⟩)
          (fun a ha => ⟨(hbpRestW a ha).1, hbpRestC a ha⟩) hsubsCl hc0 h
        refine ⟨hoW, hoC, fun ⟨hfvl, hfva⟩ => ?_, .trans hbpRed hred2, hc'⟩
        exact hoFv (hbpFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)),
          fun a ha => hfva a (List.mem_reverse.mp ha)⟩)
      · rw [ite_eq_right hlam] at h
        obtain ⟨hh'W, hh'E, hc1⟩ := CheckCache.instArrRevRangeC_spec hc0 hboundR
          (hbaExpr.symm ▸ hbpW) (fun a ha => (hargsWC a ha).1) (fun a ha => hbv hbb a ha) 0
        split at h; rename_i h' c1 hh'R
        rw [hh'R] at hh'W hh'E hc1
        obtain ⟨he'W, he'E, hc2⟩ := CheckCache.mkAppNArrRevDropC_spec hc1
          (hPeelBetaNeverArr lamFn argsRev.size).consumed hh'W (fun a ha => (hargsWC a ha).1)
        split at h; rename_i e' c2 he'R
        rw [he'R] at he'W he'E hc2
        have hh'E' : h'.toExpr =
            (hPeelBetaNever lamFn [] argsRev.toList.reverse).expr.toExpr.instantiateList
              ((hPeelBetaNever lamFn [] argsRev.toList.reverse).subsRev.map HExpr.toExpr) 0 := by
          rw [hh'E, hbaExpr, ← hbpSubsEq]
        have he'E' : e'.toExpr =
            Expr.mkAppN h'.toExpr ((hPeelBetaNever lamFn [] argsRev.toList.reverse).rest.map HExpr.toExpr) := by
          rw [he'E, ← hbpRestEq]
        have hh'C : h'.toExpr.constsResolve env = true := by
          rw [hh'E']
          exact constsResolve_instantiateList _ _ 0 hbpC (fun x hx => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hbpSubC s hs)
        have he'C : e'.toExpr.constsResolve env = true := by
          rw [he'E']
          exact constsResolve_mkAppN _ _ hh'C (fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hbpRestC a ha)
        have he'Fv : (fvarBoundDeep lamFn.toExpr ≤ d ∧ ∀ a ∈ argsRev.toList, fvarBoundDeep a.toExpr ≤ d) →
            fvarBoundDeep e'.toExpr ≤ d := fun ⟨hfvl, hfva⟩ => by
          obtain ⟨h1, h2, h3⟩ := hbpFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)),
            fun a ha => hfva a (List.mem_reverse.mp ha)⟩
          rw [he'E', hh'E']
          exact fvarBoundDeep_mkAppN_le _ _
            (fvarBoundDeep_instantiateList_le _ _ 0 h1 (fun x hx => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h2 s hs))
            (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h3 a ha)
        have hred1 : Red env d (Expr.mkAppN lamFn.toExpr (argsRev.toList.reverse.map HExpr.toExpr)) e'.toExpr := by
          rw [he'E', hh'E']; exact hbpRed
        by_cases hnw : hExprNeedsWhnfCore e' = true
        · rw [ite_eq_left hnw] at h
          obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCoreStep cheap d e' c2 out c' he'W he'C hc2 h
          exact ⟨hoW, hoC, fun hf => hoFv (he'Fv hf), .trans hred1 hred2, hc'⟩
        · rw [ite_eq_right hnw] at h; cases h; exact ⟨he'W, he'C, he'Fv, hred1, hc2⟩
  · rw [ite_eq_right hbb] at h
    have hargsL : ∀ a ∈ hArrRevToList argsRev, a.Wf ∧ a.toExpr.constsResolve env = true := fun a ha => by
      rw [hArrRevToList_eq] at ha; exact hargsWC a (List.mem_reverse.mp ha)
    obtain ⟨hoW, hoC, hoFv, hred, hc'⟩ := ih.whnfBetaSpine cheap d lamFn [] (hArrRevToList argsRev) c0 out c'
      hlamW hlamC (fun _ hx => False.elim (List.not_mem_nil hx)) hargsL rfl hc0 h
    rw [List.map_nil, Expr.instantiateList_nil, hArrRevToList_eq] at hred
    exact ⟨hoW, hoC, fun ⟨hfvl, hfva⟩ => hoFv ⟨hfvl, (fun _ hx => False.elim (List.not_mem_nil hx)),
      fun a ha => by rw [hArrRevToList_eq] at ha; exact hfva a (List.mem_reverse.mp ha)⟩, hred, hc'⟩

private theorem step_whnfCore_iota (hfa : FinalHEnvAgree env ctx) (ih : CoreCachedSound env ctx fuel)
    {cheap : Bool} {d : Nat} {n : Key md} {us : List Level} {cArgsRev : List (HExpr md)} {c0 : CheckCache md}
    {r out : HExpr md} {c1 c' : CheckCache md} {hd : HIotaRecHead md}
    (hn : (env.find? n).isSome = true)
    (hargsWC : ∀ a ∈ cArgsRev, a.Wf ∧ a.toExpr.constsResolve env = true)
    (hrh : hRecHead ctx n us cArgsRev = some hd)
    (hc0 : c0.Ok env)
    (hiota : iotaRecCached fuel ctx d hd c0 = .ok (some r) c1)
    (h : (let need := hd.majorIdx + 1
          if Nat.beq cArgsRev.length need then
            if hExprNeedsWhnfCore r then whnfCoreStepCached fuel ctx cheap d r c1 else .ok r c1
          else
            let ⟨e', c2⟩ := c1.mkAppNC r ((hListRevFast cArgsRev).drop need)
            whnfCoreStepCached fuel ctx cheap d e' c2) = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    ((∀ a ∈ cArgsRev, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d (Expr.mkAppN (.const n us) (cArgsRev.reverse.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
  obtain ⟨hok, hrn, hus, htake, hle⟩ := hRecHead_sound hfa hn hargsWC hrh
  obtain ⟨hc1, hiS⟩ := ih.iotaRec d hd c0 (some r) c1 hok hc0 hiota
  obtain ⟨hrW, hrC, hrFv0, hred0⟩ := hiS r rfl
  rw [hrn, hus, htake] at hred0
  have hrFv : (∀ a ∈ cArgsRev, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep r.toExpr ≤ d := fun hfv =>
    hrFv0 (fun a ha => by
      rw [htake] at ha; exact hfv a (List.mem_reverse.mp (List.mem_of_mem_take ha)))
  by_cases hlen : Nat.beq cArgsRev.length (hd.majorIdx + 1) = true
  · rw [ite_eq_left hlen] at h
    have heqLen : cArgsRev.reverse.length = hd.majorIdx + 1 := by
      rw [List.length_reverse]; exact Nat.eq_of_beq_eq_true hlen
    rw [List.take_of_length_le (Nat.le_of_eq heqLen)] at hred0
    by_cases hnw : hExprNeedsWhnfCore r = true
    · rw [ite_eq_left hnw] at h
      obtain ⟨hoW, hoC, hoFv, hred1, hc'⟩ := ih.whnfCoreStep cheap d r c1 out c' hrW hrC hc1 h
      exact ⟨hoW, hoC, fun hf => hoFv (hrFv hf), .trans hred0 hred1, hc'⟩
    · rw [ite_eq_right hnw] at h; cases h; exact ⟨hrW, hrC, hrFv, hred0, hc1⟩
  · rw [ite_eq_right hlen] at h
    have hdropW : ∀ a ∈ (hListRevFast cArgsRev).drop (hd.majorIdx + 1), a.Wf := fun a ha => by
      have hm := List.mem_of_mem_drop ha; rw [hListRevFast_eq] at hm
      exact (hargsWC a (List.mem_reverse.mp hm)).1
    have hdropC : ∀ a ∈ (hListRevFast cArgsRev).drop (hd.majorIdx + 1), a.toExpr.constsResolve env = true := fun a ha => by
      have hm := List.mem_of_mem_drop ha; rw [hListRevFast_eq] at hm
      exact (hargsWC a (List.mem_reverse.mp hm)).2
    obtain ⟨he'W, he'E, hc2⟩ := CheckCache.mkAppNC_spec hc1 hrW hdropW
    split at h; rename_i e' c2 he'R
    rw [he'R] at he'W he'E hc2
    have he'C : e'.toExpr.constsResolve env = true := by
      rw [he'E]
      exact constsResolve_mkAppN _ _ hrC (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hdropC a ha)
    have he'Fv : (∀ a ∈ cArgsRev, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep e'.toExpr ≤ d := fun hf => by
      rw [he'E]
      exact fvarBoundDeep_mkAppN_le _ _ (hrFv hf) (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        have hm := List.mem_of_mem_drop ha; rw [hListRevFast_eq] at hm
        exact hf a (List.mem_reverse.mp hm))
    have hred1 : Red env d (Expr.mkAppN (.const n us) (cArgsRev.reverse.map HExpr.toExpr)) e'.toExpr := by
      have hr1 := red_mkAppN_fn hred0 ((cArgsRev.reverse.drop (hd.majorIdx + 1)).map HExpr.toExpr)
      rw [mkAppN_append_eq', ← List.map_append, List.take_append_drop] at hr1
      rw [he'E, hListRevFast_eq]; exact hr1
    obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCoreStep cheap d e' c2 out c' he'W he'C hc2 h
    exact ⟨hoW, hoC, fun hf => hoFv (he'Fv hf), .trans hred1 hred2, hc'⟩

private theorem step_whnfCore_iota_arr (hfa : FinalHEnvAgree env ctx) (ih : CoreCachedSound env ctx fuel)
    {cheap : Bool} {d : Nat} {n : Key md} {us : List Level} {cArgsRev : Array (HExpr md)} {c0 : CheckCache md}
    {r out : HExpr md} {c1 c' : CheckCache md} {hd : HIotaRecHead md}
    (hn : (env.find? n).isSome = true)
    (hargsWC : ∀ a ∈ cArgsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true)
    (hrh : hRecHeadArr ctx n us cArgsRev = some hd)
    (hc0 : c0.Ok env)
    (hiota : iotaRecCached fuel ctx d hd c0 = .ok (some r) c1)
    (h : (let need := hd.majorIdx + 1
          if Nat.beq cArgsRev.size need then
            if hExprNeedsWhnfCore r then whnfCoreCached fuel ctx cheap d r c1 else .ok r c1
          else
            let ⟨e', c2⟩ := c1.mkAppNArrRevDropC r cArgsRev need
            whnfCoreCached fuel ctx cheap d e' c2) = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    ((∀ a ∈ cArgsRev.toList, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep out.toExpr ≤ d) ∧
    Red env d (Expr.mkAppN (.const n us) (cArgsRev.toList.reverse.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
  obtain ⟨hok, hrn, hus, htake, hle⟩ := hRecHeadArr_sound hfa hn hargsWC hrh
  obtain ⟨hc1, hiS⟩ := ih.iotaRec d hd c0 (some r) c1 hok hc0 hiota
  obtain ⟨hrW, hrC, hrFv0, hred0⟩ := hiS r rfl
  rw [hrn, hus, htake] at hred0
  have hrFv : (∀ a ∈ cArgsRev.toList, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep r.toExpr ≤ d := fun hfv =>
    hrFv0 (fun a ha => by
      rw [htake] at ha; exact hfv a (List.mem_reverse.mp (List.mem_of_mem_take ha)))
  by_cases hlen : Nat.beq cArgsRev.size (hd.majorIdx + 1) = true
  · rw [ite_eq_left hlen] at h
    have heqLen : cArgsRev.toList.reverse.length = hd.majorIdx + 1 := by
      rw [List.length_reverse, Array.length_toList]; exact Nat.eq_of_beq_eq_true hlen
    rw [List.take_of_length_le (Nat.le_of_eq heqLen)] at hred0
    by_cases hnw : hExprNeedsWhnfCore r = true
    · rw [ite_eq_left hnw] at h
      obtain ⟨hoW, hoC, hoFv, hred1, hc'⟩ := ih.whnfCore cheap d r c1 out c' hrW hrC hc1 h
      exact ⟨hoW, hoC, fun hf => hoFv (hrFv hf), .trans hred0 hred1, hc'⟩
    · rw [ite_eq_right hnw] at h; cases h; exact ⟨hrW, hrC, hrFv, hred0, hc1⟩
  · rw [ite_eq_right hlen] at h
    obtain ⟨he'W, he'E, hc2⟩ := CheckCache.mkAppNArrRevDropC_spec hc1 (hd.majorIdx + 1) hrW (fun a ha => (hargsWC a ha).1)
    split at h; rename_i e' c2 he'R
    rw [he'R] at he'W he'E hc2
    have he'C : e'.toExpr.constsResolve env = true := by
      rw [he'E]
      exact constsResolve_mkAppN _ _ hrC (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact (hargsWC a (List.mem_reverse.mp (List.mem_of_mem_drop ha))).2)
    have he'Fv : (∀ a ∈ cArgsRev.toList, fvarBoundDeep a.toExpr ≤ d) → fvarBoundDeep e'.toExpr ≤ d := fun hf => by
      rw [he'E]
      exact fvarBoundDeep_mkAppN_le _ _ (hrFv hf) (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hf a (List.mem_reverse.mp (List.mem_of_mem_drop ha)))
    have hred1 : Red env d (Expr.mkAppN (.const n us) (cArgsRev.toList.reverse.map HExpr.toExpr)) e'.toExpr := by
      have hr1 := red_mkAppN_fn hred0 ((cArgsRev.toList.reverse.drop (hd.majorIdx + 1)).map HExpr.toExpr)
      rw [mkAppN_append_eq', ← List.map_append, List.take_append_drop] at hr1
      rw [he'E]; exact hr1
    obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCore cheap d e' c2 out c' he'W he'C hc2 h
    exact ⟨hoW, hoC, fun hf => hoFv (he'Fv hf), .trans hred1 hred2, hc'⟩

private theorem whnfCoreStepCached_succ_app {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (cheap : Bool) (depth : Nat) (hh mm : UInt64) (f a : HExpr md) (cache : CheckCache md) :
    whnfCoreStepCached (fuel + 1) ctx cheap depth (.app hh mm f a) cache =
    (let e : HExpr md := .app hh mm f a
    let k := HExpr.clampDepth depth e
    if Nat.blt k depth then
      match whnfCoreStepCached fuel ctx cheap k e cache with
      | .ok out c1 => if HExpr.fvarBoundLe k out then .ok out c1 else .err
      | .err => .err
    else
      let sp := hCollectAppSpineArr e
      match sp.fn with
      | .lam _ _ _ _ _ =>
        if Nat.beq (HExpr.bvarBound e) 0 then
          let bp := hPeelBetaNeverArr sp.fn sp.argsRev.size
          let rem := sp.argsRev.size - bp.consumed
          if Nat.beq rem 0 then
            let ⟨e', c1⟩ := cache.instArrRevRangeC bp.expr sp.argsRev 0 bp.consumed 0
            if hExprIsLam e' then .ok e' c1
            else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c1
            else .ok e' c1
          else if hExprIsLam bp.expr then
            let subsRev := hArrSliceToList sp.argsRev rem bp.consumed
            let rest := hArrRevDropFwdToList sp.argsRev bp.consumed
            whnfBetaSpineCached fuel ctx cheap depth bp.expr subsRev rest cache
          else
            let ⟨h', c1⟩ := cache.instArrRevRangeC bp.expr sp.argsRev rem bp.consumed 0
            let ⟨e', c2⟩ := c1.mkAppNArrRevDropC h' sp.argsRev bp.consumed
            if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c2
            else .ok e' c2
        else whnfBetaSpineCached fuel ctx cheap depth sp.fn [] (hArrRevToList sp.argsRev) cache
      | .const _ _ n us =>
        match hRecHeadArr ctx n us sp.argsRev with
        | none => .ok e cache
        | some h =>
          match iotaRecCached fuel ctx depth h cache with
          | .err => .err
          | .ok none c1 => .ok e c1
          | .ok (some r) c1 =>
            let need := h.majorIdx + 1
            if Nat.beq sp.argsRev.size need then
              if hExprNeedsWhnfCore r then whnfCoreCached fuel ctx cheap depth r c1 else .ok r c1
            else
              let ⟨e', c2⟩ := c1.mkAppNArrRevDropC r sp.argsRev need
              whnfCoreCached fuel ctx cheap depth e' c2
      | .proj _ _ _ _ _ =>
        match whnfCoreCached fuel ctx cheap depth sp.fn cache with
        | .err => .err
        | .ok fn' c1 =>
          if hexprEqFO fn' sp.fn then .ok e c1
          else match hClassifyProjHead fn' sp.argsRev.toList with
          | .beta lamFn bArgs =>
            if Nat.beq (HExpr.bvarBound e) 0 then
              let bp := hPeelBetaNever lamFn [] bArgs
              match bp.rest with
              | [] =>
                let ⟨e', c2⟩ := c1.instListClosedC bp.expr bp.subsRev 0
                if hExprIsLam e' then .ok e' c2
                else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c2
                else .ok e' c2
              | _ :: _ =>
                if hExprIsLam bp.expr then
                  whnfBetaSpineCached fuel ctx cheap depth bp.expr bp.subsRev bp.rest c1
                else
                  let ⟨h', c2⟩ := c1.instListClosedC bp.expr bp.subsRev 0
                  let ⟨e', c3⟩ := c2.mkAppNC h' bp.rest
                  if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c3
                  else .ok e' c3
            else whnfBetaSpineCached fuel ctx cheap depth lamFn [] bArgs c1
          | .constSpine n us cArgsRev =>
            match hRecHead ctx n us cArgsRev with
            | none =>
              let ⟨e', c2⟩ := c1.mkAppNArrRevC fn' sp.argsRev
              .ok e' c2
            | some h =>
              match iotaRecCached fuel ctx depth h c1 with
              | .err => .err
              | .ok none c2 =>
                let ⟨e', c3⟩ := c2.mkAppNArrRevC fn' sp.argsRev
                .ok e' c3
              | .ok (some r) c2 =>
                let need := h.majorIdx + 1
                if Nat.beq cArgsRev.length need then
                  if hExprNeedsWhnfCore r then whnfCoreStepCached fuel ctx cheap depth r c2 else .ok r c2
                else
                  let ⟨e', c3⟩ := c2.mkAppNC r ((hListRevFast cArgsRev).drop need)
                  whnfCoreStepCached fuel ctx cheap depth e' c3
          | .stuck =>
            let ⟨e', c2⟩ := c1.mkAppNArrRevC fn' sp.argsRev
            .ok e' c2
      | .fvar _ _ _ _ | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ | .app _ _ _ _ =>
        .ok e cache
      | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err) := rfl

private theorem whnfCoreStepCached_succ_proj {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (cheap : Bool) (depth : Nat) (hh mm : UInt64) (sn : Key md) (i : Nat) (pe : HExpr md) (cache : CheckCache md) :
    whnfCoreStepCached (fuel + 1) ctx cheap depth (.proj hh mm sn i pe) cache =
    (let e : HExpr md := .proj hh mm sn i pe
    let k := HExpr.clampDepth depth e
    if Nat.blt k depth then
      match whnfCoreStepCached fuel ctx cheap k e cache with
      | .ok out c1 => if HExpr.fvarBoundLe k out then .ok out c1 else .err
      | .err => .err
    else
      let scrutStep : CacheRes md :=
        if cheap then whnfCoreCached fuel ctx true depth pe cache
        else whnfCached fuel ctx depth pe cache
      match scrutStep with
      | .err => .err
      | .ok e₀ c1 =>
        let litStep : CacheRes md :=
          if cheap then .ok e₀ c1
          else
            match hExprAsStrLit? e₀ with
            | some s =>
              let (st, c1a) := hStrLitWhnfStep ctx s c1
              match st with
              | .cont eStr' => whnfCached fuel ctx depth eStr' c1a
              | .done eStr => .ok eStr c1a
            | none => .ok e₀ c1
        match litStep with
        | .err => .err
        | .ok e' c2 =>
          match ctx.findProj? sn i with
          | none => .ok e c2
          | some entry =>
            let sp := hCollectAppSpineArr e'
            match hExprAsConst? sp.fn with
            | none => .ok e c2
            | some hd =>
              if keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                  Nat.beq sp.argsRev.size (entry.numParams + entry.numFields) &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels then
                match ctx.find? hd.name with
                | some (.ctorInfo cvC nP nF _ sn) =>
                  let ctorArity := entry.numParams + entry.numFields
                  let okicStep : CacheBoolRes md :=
                    if sn && Nat.beq (nP + nF) ctorArity then .ok true c2
                    else
                      let (ctorTyInst, c2a) := constTyAtH cvC hd.levels c2
                      if hSlotsNever ctorTyInst ctorArity then .ok true c2a
                      else iotaCertsSpineCached fuel ctx depth true ctorTyInst []
                        (hArrRevToList sp.argsRev) c2a
                  match okicStep with
                  | .err => .err
                  | .ok true c3 =>
                    let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                    if hExprNeedsWhnfCore projOut then whnfCoreCached fuel ctx cheap depth projOut c3
                    else .ok projOut c3
                  | .ok false c3 => .ok e c3
                | _ => .ok e c2
              else .ok e c2) := rfl

private theorem step_whnfCoreStepCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ cheap d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      whnfCoreStepCached (fuel + 1) ctx cheap d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro cheap d e c out c' heW heC hc h
  have hSC := StoreClosed.of_envWF hwf
  cases e with
  | sort _ _ _ | fvar _ _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | const _ _ _ _ | lit _ _ _ =>
    cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ => exact nomatch h
  | app hh mm f a =>
    rw [whnfCoreStepCached_succ_app] at h
    let e0 : HExpr md := .app hh mm f a
    by_cases hlt : Nat.blt (HExpr.clampDepth d e0) d = true
    · rw [ite_eq_left hlt] at h
      obtain ⟨hkLe, hkEq⟩ := clampDepth_lt_spec heW hlt
      rcases match_cacheRes_ok_err_eq h with ⟨out0, c1, hrec, h⟩ | ⟨_, h⟩
      · obtain ⟨hoW, hoC, _, hredK, hc1⟩ := ih.whnfCoreStep cheap _ e0 c out0 c1 heW heC hc hrec
        by_cases hfv : HExpr.fvarBoundLe (HExpr.clampDepth d e0) out0 = true
        · rw [ite_eq_left hfv] at h; cases h
          have hfvOutK : fvarBoundDeep out.toExpr ≤ HExpr.clampDepth d e0 := (hoW.fvarBoundLe_iff _).mp hfv
          exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOutK hkLe,
            Red.lift_fvarBound hSC hkLe (by rw [hkEq]; exact Nat.le_refl _) hfvOutK hredK, hc1⟩
        · rw [ite_eq_right hfv] at h; exact nomatch h
      · exact nomatch h
    · rw [ite_eq_right hlt] at h
      obtain ⟨hspFnW, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineArr_spec heW
      have hspFnC : (hCollectAppSpineArr e0).fn.toExpr.constsResolve env = true :=
        hspFnE ▸ constsResolve_getAppFn heC
      have hspAC : ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList, x.Wf ∧ x.toExpr.constsResolve env = true := fun x hx =>
        ⟨hspAW x hx, constsResolve_getAppArgs heC x.toExpr (by
          rw [← List.reverse_reverse e0.toExpr.getAppArgs, ← hspAE]
          exact List.mem_reverse.mpr (List.mem_map_of_mem hx))⟩
      have hspArgsE : ((hCollectAppSpineArr e0).argsRev.toList.reverse.map HExpr.toExpr) = e0.toExpr.getAppArgs := by
        rw [List.map_reverse, hspAE, List.reverse_reverse]
      have hspEq : Expr.mkAppN (hCollectAppSpineArr e0).fn.toExpr
          ((hCollectAppSpineArr e0).argsRev.toList.reverse.map HExpr.toExpr) = e0.toExpr := by
        rw [hspFnE, hspArgsE]; exact Expr.mkAppN_getApp' e0.toExpr
      have hspFv : fvarBoundDeep e0.toExpr ≤ d →
          fvarBoundDeep (hCollectAppSpineArr e0).fn.toExpr ≤ d ∧
          ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList, fvarBoundDeep x.toExpr ≤ d := fun hfv =>
        ⟨hspFnE ▸ fvarBoundDeep_getAppFn_le hfv, fun x hx =>
          fvarBoundDeep_getAppArgs_le hfv x.toExpr (by
            rw [← hspArgsE]; exact List.mem_map_of_mem (List.mem_reverse.mpr hx))⟩
      rcases match_hexpr_head_res_eq h with ⟨⟨hl, ml, tyL, bodyL, mbL, hfn⟩, h⟩ |
          ⟨hc0, mc0, n, us, hfn, h⟩ | ⟨⟨hp, mp, snP, iP, peP, hfn⟩, h⟩ | h | h
      · have hlamW : (HExpr.lam hl ml tyL bodyL mbL).Wf := hfn ▸ hspFnW
        have hlamC : (HExpr.lam hl ml tyL bodyL mbL).toExpr.constsResolve env = true := hfn ▸ hspFnC
        have hbv : Nat.beq (HExpr.bvarBound e0) 0 = true →
            ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList, x.toExpr.bvarBound = 0 := fun hbb x hx => by
          have he0B : e0.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
          exact bvarBound_getAppArgs_zero e0.toExpr he0B x.toExpr
            (by rw [← hspArgsE]; exact List.mem_map_of_mem (List.mem_reverse.mpr hx))
        rw [hfn] at h
        obtain ⟨hoW, hoC, hoFv, hred, hc'⟩ := step_whnfCore_beta_arr ih hlamW hlamC hspAC hc hbv h
        rw [← hfn, hspEq] at hred
        refine ⟨hoW, hoC, fun hfv => ?_, hred, hc'⟩
        obtain ⟨h1, h2⟩ := hspFv hfv
        rw [hfn] at h1
        exact hoFv ⟨h1, h2⟩
      · rcases match_optRecHead_res_eq h with ⟨_, h⟩ | ⟨hd, hrh, h⟩
        · cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc⟩
        · rcases match_optRes_ns_res_eq h with ⟨_, h⟩ | ⟨c1, hiota, h⟩ | ⟨r, c1, hiota, h⟩
          · exact nomatch h
          · have hn : (env.find? n).isSome = true := by
              rw [hfn] at hspFnC; simp [HExpr.toExpr, Expr.constsResolve] at hspFnC; exact hspFnC
            obtain ⟨hok, _, _, _, _⟩ := hRecHeadArr_sound hfa hn hspAC hrh
            obtain ⟨hc1, _⟩ := ih.iotaRec d hd c none c1 hok hc hiota
            cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc1⟩
          · have hn : (env.find? n).isSome = true := by
              rw [hfn] at hspFnC; simp [HExpr.toExpr, Expr.constsResolve] at hspFnC; exact hspFnC
            obtain ⟨hoW, hoC, hoFv, hred, hc'⟩ := step_whnfCore_iota_arr hfa ih hn hspAC hrh hc hiota h
            have hconstEq : Expr.mkAppN (.const n us) ((hCollectAppSpineArr e0).argsRev.toList.reverse.map HExpr.toExpr) = e0.toExpr := by
              rw [← hspEq, hfn]; rfl
            rw [hconstEq] at hred
            exact ⟨hoW, hoC, fun hfv => hoFv (hspFv hfv).2, hred, hc'⟩
      · rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨fn', c1, hwc, h⟩
        · exact nomatch h
        · have hfnW0 : (HExpr.proj hp mp snP iP peP).Wf := hfn ▸ hspFnW
          have hfnC0 : (HExpr.proj hp mp snP iP peP).toExpr.constsResolve env = true := hfn ▸ hspFnC
          rw [hfn] at hwc
          obtain ⟨hfn'W, hfn'C, hfn'Fv, hredFn0, hc1⟩ := ih.whnfCore cheap d _ c fn' c1 hfnW0 hfnC0 hc hwc
          have hredFn : Red env d e0.toExpr
              (Expr.mkAppN fn'.toExpr ((hCollectAppSpineArr e0).argsRev.toList.reverse.map HExpr.toExpr)) := by
            have hr := red_mkAppN_fn hredFn0 ((hCollectAppSpineArr e0).argsRev.toList.reverse.map HExpr.toExpr)
            have heq0 : Expr.mkAppN (HExpr.proj hp mp snP iP peP).toExpr
                ((hCollectAppSpineArr e0).argsRev.toList.reverse.map HExpr.toExpr) = e0.toExpr := by
              rw [← hspEq, hfn]
            rw [heq0] at hr; exact hr
          by_cases hsame : hexprEqFO fn' (hCollectAppSpineArr e0).fn = true
          · rw [ite_eq_left hsame] at h; cases h
            exact ⟨heW, heC, id, .refl, hc1⟩
          rw [ite_eq_right hsame] at h
          have hclSpec := hClassifyProjHead_spec hfn'W hfn'C (argsRev := (hCollectAppSpineArr e0).argsRev.toList) hspAC
          rcases match_projHead_res_eq h with ⟨lamFn, bArgs, hcl, h⟩ | ⟨n, us, cArgsRev, hcl, h⟩ | ⟨hcl, h⟩
          · rw [hcl] at hclSpec
            obtain ⟨hlamW, hlamC, hargsWC, hmkEq⟩ := hclSpec
            obtain ⟨hfnEq, hbArgsEq⟩ := hClassifyProjHead_extra.1 lamFn bArgs hcl
            have hbv : Nat.beq (HExpr.bvarBound e0) 0 = true → ∀ x ∈ bArgs, x.toExpr.bvarBound = 0 := fun hbb x hx => by
              rw [hbArgsEq] at hx
              have he0B : e0.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
              exact bvarBound_getAppArgs_zero e0.toExpr he0B x.toExpr
                (by rw [← hspArgsE]; exact List.mem_map_of_mem hx)
            obtain ⟨hoW, hoC, hoFv, hredB, hc'⟩ := step_whnfCore_beta ih hlamW hlamC hargsWC hc1 hbv h
            refine ⟨hoW, hoC, fun hfv => ?_, .trans hredFn (hmkEq ▸ hredB), hc'⟩
            obtain ⟨h1, h2⟩ := hspFv hfv; rw [hfn] at h1
            exact hoFv ⟨hfnEq ▸ hfn'Fv h1, fun x hx => by rw [hbArgsEq] at hx; exact h2 x (List.mem_reverse.mp hx)⟩
          · rw [hcl] at hclSpec
            obtain ⟨hn, hcArgsWC, hmkEq⟩ := hclSpec
            have hcArgsFv : fvarBoundDeep e0.toExpr ≤ d → ∀ x ∈ cArgsRev, fvarBoundDeep x.toExpr ≤ d := fun hfv => by
              obtain ⟨h1, h2⟩ := hspFv hfv; rw [hfn] at h1
              exact hClassifyProjHead_extra.2 n us cArgsRev hcl hfn'W (hfn'Fv h1) h2
            rcases match_optRecHead_res_eq h with ⟨_, h⟩ | ⟨hd, hrh, h⟩
            · obtain ⟨he'W, he'E, hc2⟩ := CheckCache.mkAppNArrRevC_spec hc1 hfn'W
                (argsRev := (hCollectAppSpineArr e0).argsRev) (fun x hx => (hspAC x hx).1)
              split at h; rename_i e' c2 he'R; rw [he'R] at he'W he'E hc2; cases h
              have he'C : out.toExpr.constsResolve env = true := by
                rw [he'E]
                exact constsResolve_mkAppN _ _ hfn'C (fun x hx => by
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                  exact (hspAC a (List.mem_reverse.mp ha)).2)
              refine ⟨he'W, he'C, fun hfv => ?_, ?_, hc2⟩
              · obtain ⟨h1, h2⟩ := hspFv hfv; rw [hfn] at h1
                rw [he'E]
                exact fvarBoundDeep_mkAppN_le _ _ (hfn'Fv h1) (fun x hx => by
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                  exact h2 a (List.mem_reverse.mp ha))
              · rw [he'E]; exact hredFn
            · rcases match_optRes_ns_res_eq h with ⟨_, h⟩ | ⟨c2, hiota, h⟩ | ⟨r, c2, hiota, h⟩
              · exact nomatch h
              · obtain ⟨hok, _, _, _, _⟩ := hRecHead_sound hfa hn hcArgsWC hrh
                obtain ⟨hc2, _⟩ := ih.iotaRec d hd c1 none c2 hok hc1 hiota
                obtain ⟨he'W, he'E, hc3⟩ := CheckCache.mkAppNArrRevC_spec hc2 hfn'W
                  (argsRev := (hCollectAppSpineArr e0).argsRev) (fun x hx => (hspAC x hx).1)
                split at h; rename_i e' c3 he'R; rw [he'R] at he'W he'E hc3; cases h
                have he'C : out.toExpr.constsResolve env = true := by
                  rw [he'E]
                  exact constsResolve_mkAppN _ _ hfn'C (fun x hx => by
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                    exact (hspAC a (List.mem_reverse.mp ha)).2)
                refine ⟨he'W, he'C, fun hfv => ?_, ?_, hc3⟩
                · obtain ⟨h1, h2⟩ := hspFv hfv; rw [hfn] at h1
                  rw [he'E]
                  exact fvarBoundDeep_mkAppN_le _ _ (hfn'Fv h1) (fun x hx => by
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                    exact h2 a (List.mem_reverse.mp ha))
                · rw [he'E]; exact hredFn
              · obtain ⟨hoW, hoC, hoFv, hredI, hc'⟩ := step_whnfCore_iota hfa ih hn hcArgsWC hrh hc1 hiota h
                exact ⟨hoW, hoC, fun hfv => hoFv (hcArgsFv hfv), .trans hredFn (hmkEq ▸ hredI), hc'⟩
          · obtain ⟨he'W, he'E, hc2⟩ := CheckCache.mkAppNArrRevC_spec hc1 hfn'W
              (argsRev := (hCollectAppSpineArr e0).argsRev) (fun x hx => (hspAC x hx).1)
            split at h; rename_i e' c2 he'R; rw [he'R] at he'W he'E hc2; cases h
            have he'C : out.toExpr.constsResolve env = true := by
              rw [he'E]
              exact constsResolve_mkAppN _ _ hfn'C (fun x hx => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                exact (hspAC a (List.mem_reverse.mp ha)).2)
            refine ⟨he'W, he'C, fun hfv => ?_, ?_, hc2⟩
            · obtain ⟨h1, h2⟩ := hspFv hfv; rw [hfn] at h1
              rw [he'E]
              exact fvarBoundDeep_mkAppN_le _ _ (hfn'Fv h1) (fun x hx => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                exact h2 a (List.mem_reverse.mp ha))
            · rw [he'E]; exact hredFn
      · cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc⟩
      · exact nomatch h
  | proj hh mm sn i pe =>
    rw [whnfCoreStepCached_succ_proj] at h
    let e0 : HExpr md := .proj hh mm sn i pe
    by_cases hlt : Nat.blt (HExpr.clampDepth d e0) d = true
    · rw [ite_eq_left hlt] at h
      obtain ⟨hkLe, hkEq⟩ := clampDepth_lt_spec heW hlt
      rcases match_cacheRes_ok_err_eq h with ⟨out0, c1, hrec, h⟩ | ⟨_, h⟩
      · obtain ⟨hoW, hoC, _, hredK, hc1⟩ := ih.whnfCoreStep cheap _ e0 c out0 c1 heW heC hc hrec
        by_cases hfv : HExpr.fvarBoundLe (HExpr.clampDepth d e0) out0 = true
        · rw [ite_eq_left hfv] at h; cases h
          have hfvOutK : fvarBoundDeep out.toExpr ≤ HExpr.clampDepth d e0 := (hoW.fvarBoundLe_iff _).mp hfv
          exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOutK hkLe,
            Red.lift_fvarBound hSC hkLe (by rw [hkEq]; exact Nat.le_refl _) hfvOutK hredK, hc1⟩
        · rw [ite_eq_right hfv] at h; exact nomatch h
      · exact nomatch h
    · rw [ite_eq_right hlt] at h
      have heC0 := heC
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
      obtain ⟨hsnIs, hpeC⟩ := heC
      have hpeW : pe.Wf := heW.inv_proj
      rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨e₀, c1, hwpe, h⟩
      · exact nomatch h
      · have ⟨he0W, he0C, he0Fv, hredPe, hc1⟩ : e₀.Wf ∧ e₀.toExpr.constsResolve env = true ∧
            (fvarBoundDeep pe.toExpr ≤ d → fvarBoundDeep e₀.toExpr ≤ d) ∧
            Red env d pe.toExpr e₀.toExpr ∧ c1.Ok env := by
          cases cheap with
          | true =>
            simp only [↓reduceIte] at hwpe
            exact ih.whnfCore true d pe c e₀ c1 hpeW hpeC hc hwpe
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hwpe
            exact ih.whnf d pe c e₀ c1 hpeW hpeC hc hwpe
        have hfbOk : ∀ {cEnd : CheckCache md}, cEnd.Ok env →
            (HExpr.proj hh mm sn i pe).Wf ∧
            (HExpr.proj hh mm sn i pe).toExpr.constsResolve env = true ∧
            (fvarBoundDeep (HExpr.proj hh mm sn i pe).toExpr ≤ d → fvarBoundDeep (HExpr.proj hh mm sn i pe).toExpr ≤ d) ∧
            Red env d (HExpr.proj hh mm sn i pe).toExpr (HExpr.proj hh mm sn i pe).toExpr ∧ cEnd.Ok env := fun hcEnd =>
          ⟨heW, heC0, fun hf => hf, .refl, hcEnd⟩
        rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨e', c2, hlit, h⟩
        · exact nomatch h
        · have ⟨he'W, he'C, he'Fv, hredLit, hc2⟩ : e'.Wf ∧ e'.toExpr.constsResolve env = true ∧
              (fvarBoundDeep e₀.toExpr ≤ d → fvarBoundDeep e'.toExpr ≤ d) ∧
              Red env d e₀.toExpr e'.toExpr ∧ c2.Ok env := by
            cases cheap with
            | true =>
              simp only [↓reduceIte] at hlit; cases hlit
              exact ⟨he0W, he0C, fun hf => hf, .refl, hc1⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hlit
              cases hs : hExprAsStrLit? e₀ with
              | none => rw [hs] at hlit; dsimp only at hlit; cases hlit; exact ⟨he0W, he0C, fun hf => hf, .refl, hc1⟩
              | some s =>
                rw [hs] at hlit; dsimp only at hlit
                have he0E : e₀.toExpr = .lit (.strVal s) := hExprAsStrLit?_eq_some hs
                obtain ⟨hc1a, hstS⟩ := hStrLitWhnfStep_spec hfa hwf (d := d) s hc1 (he0E ▸ he0C)
                have hstFv := fvarBoundDeep_hStrLitWhnfStep hfa hwf s hc1
                cases hst : hStrLitWhnfStep ctx s c1 with
                | mk st c1a =>
                  rw [hst] at hc1a hstS hstFv hlit; dsimp only at hlit
                  cases st with
                  | done eStr =>
                    cases hlit
                    exact ⟨hstS.1, hstS.2.1, fun _ => Nat.le_trans hstFv (Nat.zero_le d), he0E ▸ hstS.2.2, hc1a⟩
                  | cont eStr' =>
                    obtain ⟨hw, hcr, hfvW, hredW, hc2b⟩ := ih.whnf d eStr' c1a e' c2 hstS.1 hstS.2.1 hc1a hlit
                    exact ⟨hw, hcr, fun _ => hfvW (Nat.le_trans hstFv (Nat.zero_le d)),
                      .trans (he0E ▸ hstS.2.2) hredW, hc2b⟩
          rcases match_optProj_res_eq h with ⟨_, h⟩ | ⟨entry, hfp, h⟩
          · cases h; exact hfbOk hc2
          · obtain ⟨hspFnW, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineArr_spec he'W
            rcases match_optConstHead_eq h with ⟨_, h⟩ | ⟨hd, hhd, h⟩
            · cases h; exact hfbOk hc2
            · by_cases hcond : (keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                  Nat.beq (hCollectAppSpineArr e').argsRev.size (entry.numParams + entry.numFields) &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels) = true
              · rw [ite_eq_left hcond] at h
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨⟨⟨⟨hctEq0, hilt0⟩, halen0⟩, hulen0⟩, hfire0⟩ := hcond
                have hctEq : hd.name = entry.ctor := keyEqArr_sound hctEq0
                have hilt : i < entry.numFields := Nat.le_of_ble_eq_true hilt0
                have halen : (hCollectAppSpineArr e').argsRev.toList.length = entry.numParams + entry.numFields := by
                  rw [Array.length_toList]; exact Nat.eq_of_beq_eq_true halen0
                have hulen : hd.levels.length = entry.levelParams.length := Nat.eq_of_beq_eq_true hulen0
                have hfire : FireSem entry.toProjEntry hd.levels := HProjEntry.fireOk_sound hfire0
                have hfpE : env.findProj? sn i = some entry.toProjEntry := by
                  have h1 := hfa.findProj_of_isSome i hsnIs; rw [hfp] at h1; exact h1.symm
                have hfnEq : e'.toExpr.getAppFn = .const entry.ctor hd.levels := by
                  rw [← hspFnE, hExprAsConst?_eq_some hhd, hctEq]
                have hargsE : ((hCollectAppSpineArr e').argsRev.toList.reverse.map HExpr.toExpr) = e'.toExpr.getAppArgs := by
                  rw [List.map_reverse, hspAE, List.reverse_reverse]
                have halenE : e'.toExpr.getAppArgs.length = entry.numParams + entry.numFields := by
                  rw [← hargsE, List.length_map, List.length_reverse]; exact halen
                cases hcf : ctx.find? hd.name with
                | none => rw [hcf] at h; cases h; exact hfbOk hc2
                | some hci =>
                  rw [hcf] at h
                  cases hci with
                  | ctorInfo cvC nP nF _ slotsN =>
                    dsimp only at h
                    have hfnC : (hCollectAppSpineArr e').fn.toExpr.constsResolve env = true :=
                      hspFnE ▸ constsResolve_getAppFn he'C
                    have hhdIs : (env.find? hd.name).isSome = true := by
                      rw [hExprAsConst?_eq_some hhd] at hfnC; simp [Expr.constsResolve] at hfnC; exact hfnC
                    obtain ⟨hci0, hcf0, hwf0, hto0⟩ := hfa.find_of_isSome hhdIs
                    rw [hcf] at hcf0; obtain rfl := Option.some.inj hcf0
                    have hfeE : env.find? hd.name = some (.ctorInfo cvC.toConstantVal nP nF) := by
                      cases hf0 : env.find? hd.name with
                      | none => rw [hf0] at hhdIs; exact nomatch hhdIs
                      | some ci0 => rw [hf0] at hto0; exact congrArg some hto0.symm
                    have hcvCW : cvC.type.Wf := hwf0.1
                    have hsnEq : slotsN = hSlotsNever cvC.type (nP + nF) := hwf0.2.2
                    have hfcCtor : env.find? entry.ctor = some (.ctorInfo cvC.toConstantVal nP nF) := by
                      rw [← hctEq]; exact hfeE
                    have hspAC : ∀ x ∈ hArrRevToList (hCollectAppSpineArr e').argsRev,
                        x.Wf ∧ x.toExpr.constsResolve env = true := fun x hx => by
                      rw [hArrRevToList_eq] at hx
                      have hmem := List.mem_reverse.mp hx
                      exact ⟨hspAW x hmem, constsResolve_getAppArgs he'C x.toExpr (hargsE ▸ List.mem_map_of_mem hx)⟩
                    rcases match_boolRes_res_eq h with ⟨_, h⟩ | ⟨c3, hokic, h⟩ | ⟨c3, hokic, h⟩
                    · exact nomatch h
                    · have ⟨hc3, hcerts⟩ : c3.Ok env ∧
                          Certs env d true (cvC.toConstantVal.type.instantiateLevelParams cvC.toConstantVal.levelParams hd.levels)
                            e'.toExpr.getAppArgs := by
                        by_cases hs1 : (slotsN && Nat.beq (nP + nF) (entry.numParams + entry.numFields)) = true
                        · rw [ite_eq_left hs1] at hokic; cases hokic
                          have hsnT : hSlotsNever cvC.type (entry.numParams + entry.numFields) = true := by
                            simp only [Bool.and_eq_true] at hs1
                            rw [← Nat.eq_of_beq_eq_true hs1.2, ← hsnEq]; exact hs1.1
                          exact ⟨hc2, certs_of_hSlotsNever_instLevelParams (by rw [halenE]; exact hsnT)⟩
                        · rw [ite_eq_right hs1] at hokic
                          have hcvName : cvC.name = hd.name := env_find?_name_eq hfeE
                          have hfeN : env.find? cvC.name = some (.ctorInfo cvC.toConstantVal nP nF) := by
                            rw [hcvName]; exact hfeE
                          obtain ⟨hctW, hctE, hctC, hc2a⟩ := constTyAtH_spec hwf hc2 hfeN rfl rfl hcvCW (us := hd.levels)
                          cases hpct : constTyAtH cvC hd.levels c2 with
                          | mk ctorTyInst c2a =>
                            rw [hpct] at hctW hctE hctC hc2a; dsimp only at hctW hctE hctC hc2a
                            simp only [hpct] at hokic
                            by_cases hs2 : hSlotsNever ctorTyInst (entry.numParams + entry.numFields) = true
                            · rw [ite_eq_left hs2] at hokic; cases hokic
                              have hc0 := certs_of_hSlotsNever (env := env) (d := d) (T := ctorTyInst)
                                (args := e'.toExpr.getAppArgs) (by rw [halenE]; exact hs2)
                              rw [hctE] at hc0; exact ⟨hc2a, hc0⟩
                            · rw [ite_eq_right hs2] at hokic
                              obtain ⟨hc3, hcs⟩ := ih.iotaCertsSpine d true ctorTyInst [] _ c2a true c3
                                hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) hspAC rfl hc2a hokic
                              have hcs' := hcs rfl
                              rw [List.map_nil, Expr.instantiateList_nil, hctE, hArrRevToList_eq, hargsE] at hcs'
                              exact ⟨hc3, hcs'⟩
                      have hgdArr : (hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy =
                          (hCollectAppSpineArr e').argsRev.toList.getD (entry.numFields - 1 - i) HExpr.dummy := by
                        by_cases hltG : entry.numFields - 1 - i < (hCollectAppSpineArr e').argsRev.size
                        · simp [Array.getD, hltG, List.getD, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hltG)]
                        · have hgeG : (hCollectAppSpineArr e').argsRev.toList.length ≤ entry.numFields - 1 - i := by
                            rw [Array.length_toList]; omega
                          simp [Array.getD, hltG, List.getD, List.getElem?_eq_none hgeG]
                      obtain ⟨hpMem, hpToE⟩ := getD_reverse_projH halen hilt
                      rw [hargsE] at hpToE
                      have hpW : ((hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy).Wf :=
                        hgdArr ▸ hspAW _ hpMem
                      have hpC : ((hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy).toExpr.constsResolve env = true := by
                        rw [hgdArr]
                        have hmemE : ((hCollectAppSpineArr e').argsRev.toList.getD (entry.numFields - 1 - i) HExpr.dummy).toExpr ∈ e'.toExpr.getAppArgs := by
                          rw [← hargsE]; exact List.mem_map_of_mem (List.mem_reverse.mpr hpMem)
                        exact constsResolve_getAppArgs he'C _ hmemE
                      have hpFv : fvarBoundDeep (HExpr.proj hh mm sn i pe).toExpr ≤ d →
                          fvarBoundDeep ((hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy).toExpr ≤ d := fun hfv => by
                        rw [hgdArr]
                        have hmemE : ((hCollectAppSpineArr e').argsRev.toList.getD (entry.numFields - 1 - i) HExpr.dummy).toExpr ∈ e'.toExpr.getAppArgs := by
                          rw [← hargsE]; exact List.mem_map_of_mem (List.mem_reverse.mpr hpMem)
                        exact fvarBoundDeep_getAppArgs_le (he'Fv (he0Fv hfv)) _ hmemE
                      have hredProj : Red env d (HExpr.proj hh mm sn i pe).toExpr
                          ((hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy).toExpr := by
                        rw [hgdArr, hpToE]
                        exact .trans (.projArg (.trans hredPe hredLit))
                          (.proj hfpE hfnEq hilt halenE hulen hfire hfcCtor hcerts)
                      by_cases hnw : hExprNeedsWhnfCore ((hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy) = true
                      · rw [ite_eq_left hnw] at h
                        obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ := ih.whnfCore cheap d _ c3 out c' hpW hpC hc3 h
                        exact ⟨hoW, hoC, fun hf => hoFv (hpFv hf), .trans hredProj hred2, hc'⟩
                      · rw [ite_eq_right hnw] at h; cases h; exact ⟨hpW, hpC, hpFv, hredProj, hc3⟩
                    · have hc3 : c3.Ok env := by
                        by_cases hs1 : (slotsN && Nat.beq (nP + nF) (entry.numParams + entry.numFields)) = true
                        · rw [ite_eq_left hs1] at hokic; exact nomatch hokic
                        · rw [ite_eq_right hs1] at hokic
                          have hcvName : cvC.name = hd.name := env_find?_name_eq hfeE
                          have hfeN : env.find? cvC.name = some (.ctorInfo cvC.toConstantVal nP nF) := by
                            rw [hcvName]; exact hfeE
                          obtain ⟨hctW, _, hctC, hc2a⟩ := constTyAtH_spec hwf hc2 hfeN rfl rfl hcvCW (us := hd.levels)
                          cases hpct : constTyAtH cvC hd.levels c2 with
                          | mk ctorTyInst c2a =>
                            rw [hpct] at hctW hctC hc2a; dsimp only at hctW hctC hc2a; simp only [hpct] at hokic
                            by_cases hs2 : hSlotsNever ctorTyInst (entry.numParams + entry.numFields) = true
                            · rw [ite_eq_left hs2] at hokic; exact nomatch hokic
                            · rw [ite_eq_right hs2] at hokic
                              exact (ih.iotaCertsSpine d true ctorTyInst [] _ c2a false c3
                                hctW hctC (fun _ hx => False.elim (List.not_mem_nil hx)) hspAC rfl hc2a hokic).1
                      cases h; exact hfbOk hc3
                  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
                    cases h; exact hfbOk hc2
              · rw [ite_eq_right hcond] at h; cases h; exact hfbOk hc2

private theorem whnfCoreCached_succ {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (cheap : Bool) (depth : Nat) (e : HExpr md) (cache : CheckCache md) :
    whnfCoreCached (fuel + 1) ctx cheap depth e cache =
    (match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e cache
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .app _ _ f _ =>
      let kind := hClassifyWhnfAppGo ctx f 1
      if kind.isStuck then .ok e cache
      else
        let effCheap := cheap && kind.isProj
        let k := HExpr.fvarBound e
        if Nat.ble k depth then
          let hit? : Option (HExpr md) :=
            match cache.whnfCoreC.get? e with
            | some hit => some hit
            | none => if effCheap then cache.whnfCoreCheapC.get? e else none
          match hit? with
          | some hit => .ok hit cache
          | none =>
            match whnfCoreStepCached fuel ctx effCheap k e cache with
            | .err => .err
            | .ok out c1 =>
              if HExpr.fvarBoundLe k out then
                if effCheap then .ok out (c1.setWhnfCoreCheap e out)
                else if hexprEqFO e out then .ok out c1
                else .ok out (c1.setWhnfCore e out)
              else .err
        else whnfCoreStepCached fuel ctx effCheap depth e cache
    | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        let hit? : Option (HExpr md) :=
          match cache.whnfCoreC.get? e with
          | some hit => some hit
          | none => if cheap then cache.whnfCoreCheapC.get? e else none
        match hit? with
        | some hit => .ok hit cache
        | none =>
          match whnfCoreStepCached fuel ctx cheap k e cache with
          | .err => .err
          | .ok out c1 =>
            if HExpr.fvarBoundLe k out then
              if cheap then .ok out (c1.setWhnfCoreCheap e out)
              else .ok out (c1.setWhnfCore e out)
            else .err
      else whnfCoreStepCached fuel ctx cheap depth e cache) := rfl

private theorem step_whnfCoreCached (hwf : EnvWF env) (ih : CoreCachedSound env ctx fuel) :
    ∀ cheap d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      whnfCoreCached (fuel + 1) ctx cheap d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro cheap d e c out c' heW heC hc h
  rw [whnfCoreCached_succ] at h
  have hSC := StoreClosed.of_envWF hwf
  have hcacheBody : ∀ (storeEq : Bool) (effCheap : Bool) (e0 : HExpr md),
      e0.Wf → e0.toExpr.constsResolve env = true →
      (if Nat.ble (HExpr.fvarBound e0) d then
        match (match c.whnfCoreC.get? e0 with
               | some hit => some hit
               | none => if effCheap then c.whnfCoreCheapC.get? e0 else none) with
        | some hit => .ok hit c
        | none =>
          match whnfCoreStepCached fuel ctx effCheap (HExpr.fvarBound e0) e0 c with
          | .err => .err
          | .ok out0 c1 =>
            if HExpr.fvarBoundLe (HExpr.fvarBound e0) out0 then
              if effCheap then .ok out0 (c1.setWhnfCoreCheap e0 out0)
              else if storeEq then .ok out0 (c1.setWhnfCore e0 out0)
              else if hexprEqFO e0 out0 then .ok out0 c1
              else .ok out0 (c1.setWhnfCore e0 out0)
            else .err
       else whnfCoreStepCached fuel ctx effCheap d e0 c) = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep e0.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d e0.toExpr out.toExpr ∧ c'.Ok env := by
    intro storeEq effCheap e0 he0W he0C h0
    by_cases hble : Nat.ble (HExpr.fvarBound e0) d = true
    · rw [ite_eq_left hble] at h0
      have hfvLe : fvarBoundDeep e0.toExpr ≤ d := he0W.fvarBound_eq ▸ Nat.le_of_ble_eq_true hble
      rcases match_optExpr_res_eq h0 with ⟨hit, hget, h0⟩ | ⟨_, h0⟩
      · cases h0
        have hhitRel : out.Wf ∧ RedCacheRel env e0 out := by
          cases hg1 : c.whnfCoreC.get? e0 with
          | some h1 =>
            rw [hg1] at hget; obtain rfl := Option.some.inj hget
            exact ExprCache.get?_sound hc.whnfCoreOk he0W hg1
          | none =>
            rw [hg1] at hget
            by_cases hec : effCheap = true
            · rw [ite_eq_left hec] at hget
              exact ExprCache.get?_sound hc.whnfCoreCheapOk he0W hget
            · rw [ite_eq_right hec] at hget; exact nomatch hget
        obtain ⟨hitW, hred0, hfvHit, hitC⟩ := hhitRel
        exact ⟨hitW, hitC, fun _ => Nat.le_trans hfvHit hfvLe,
          Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvHit hred0, hc⟩
      · rcases match_cacheRes_res_eq h0 with ⟨_, h0⟩ | ⟨out0, c1, hst, h0⟩
        · exact nomatch h0
        · obtain ⟨hoW, hoC, _, hredK, hc1⟩ := ih.whnfCoreStep effCheap (HExpr.fvarBound e0) e0 c out0 c1 he0W he0C hc hst
          by_cases hleO : HExpr.fvarBoundLe (HExpr.fvarBound e0) out0 = true
          · rw [ite_eq_left hleO] at h0
            have hfvOut : fvarBoundDeep out0.toExpr ≤ fvarBoundDeep e0.toExpr :=
              he0W.fvarBound_eq ▸ (hoW.fvarBoundLe_iff _).mp hleO
            have hredK' : Red env (fvarBoundDeep e0.toExpr) e0.toExpr out0.toExpr :=
              he0W.fvarBound_eq ▸ hredK
            have hredD : Red env d e0.toExpr out0.toExpr :=
              Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvOut hredK'
            by_cases hec : effCheap = true
            · rw [ite_eq_left hec] at h0; cases h0
              exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut hfvLe, hredD,
                hc1.setWhnfCoreCheap he0W hoW ⟨hredK', hfvOut, hoC⟩⟩
            · rw [ite_eq_right hec] at h0
              by_cases hse : storeEq = true
              · rw [ite_eq_left hse] at h0; cases h0
                exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut hfvLe, hredD,
                  hc1.setWhnfCore he0W hoW ⟨hredK', hfvOut, hoC⟩⟩
              · rw [ite_eq_right hse] at h0
                by_cases hskip : hexprEqFO e0 out0 = true
                · rw [ite_eq_left hskip] at h0; cases h0
                  exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut hfvLe, hredD, hc1⟩
                · rw [ite_eq_right hskip] at h0; cases h0
                  exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut hfvLe, hredD,
                    hc1.setWhnfCore he0W hoW ⟨hredK', hfvOut, hoC⟩⟩
          · rw [ite_eq_right hleO] at h0; exact nomatch h0
    · rw [ite_eq_right hble] at h0
      exact ih.whnfCoreStep effCheap d e0 c out c' he0W he0C hc h0
  cases e with
  | sort _ _ _ | fvar _ _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | const _ _ _ _ | lit _ _ _ =>
    cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ => exact nomatch h
  | app hh mm f a =>
    dsimp only at h
    by_cases hst : (hClassifyWhnfAppGo ctx f 1).isStuck = true
    · rw [ite_eq_left hst] at h; cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc⟩
    · rw [ite_eq_right hst] at h; exact hcacheBody false _ _ heW heC h
  | proj hh mm sn i pe => exact hcacheBody true _ _ heW heC h

private theorem flushWhnfPend_sound {md : Mode} {env : Env md} (hSC : StoreClosed env)
    {d : Nat} {pend : List (HExpr md)} {e out out' : HExpr md} {c c' : CheckCache md}
    (hc : c.Ok env) (houtW : out.Wf) (houtC : out.toExpr.constsResolve env = true)
    (hpend : ∀ p ∈ pend, p.Wf ∧ d ≤ fvarBoundDeep p.toExpr ∧
      fvarBoundDeep e.toExpr ≤ d ∧
      Red env (fvarBoundDeep p.toExpr) p.toExpr e.toExpr)
    (hred : Red env d e.toExpr out.toExpr)
    (hres : flushWhnfPend d pend out c = .ok out' c') :
    out' = out ∧ c'.Ok env := by
  unfold flushWhnfPend at hres
  cases pend with
  | nil => cases hres; exact ⟨rfl, hc⟩
  | cons p ps =>
    dsimp only at hres
    by_cases hfb : HExpr.fvarBoundLe d out = true
    · rw [ite_eq_left hfb] at hres; cases hres
      have hfb' : fvarBoundDeep out.toExpr ≤ d := (houtW.fvarBoundLe_iff d).mp hfb
      refine ⟨rfl, hc.storeWhnfChain houtW fun q hq => ?_⟩
      obtain ⟨hqW, hqd, hed, hqr⟩ := hpend q hq
      exact ⟨hqW, .trans hqr (Red.lift_fvarBound hSC hqd hed hfb' hred),
        Nat.le_trans hfb' hqd, houtC⟩
    · rw [ite_eq_right hfb] at hres; cases hres; exact ⟨rfl, hc⟩

private theorem whnfLoopCached_succ {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (depth : Nat) (pend : List (HExpr md)) (e : HExpr md) (cache : CheckCache md) :
    whnfLoopCached (fuel + 1) ctx depth pend e cache =
    (match hClassifyWhnfKind e with
    | .val => flushWhnfPend depth pend e cache
    | .err => .err
    | .constHead =>
      match cache.whnfC.get? e with
      | some hit => flushWhnfPend depth pend hit cache
      | none =>
        let (uOpt, c1) := hUnfoldConstHead ctx e cache
        match uOpt with
        | some e₂ => whnfLoopCached fuel ctx 0 (e :: pend) e₂ c1
        | none => flushWhnfPend depth pend e c1
    | .redex =>
      let k := HExpr.fvarBound e
      let inScope := Nat.ble k depth
      let effDepth := if inScope then k else depth
      let hit? : Option (HExpr md) := if inScope then cache.whnfC.get? e else none
      match hit? with
      | some hit => flushWhnfPend depth pend hit cache
      | none =>
        match whnfCoreCached fuel ctx false effDepth e cache with
        | .err => .err
        | .ok e₁ c1 =>
          let natStep : CacheOptRes md :=
            if hIsNatRedCandidate e₁ then reduceNatCached fuel ctx effDepth e₁ c1
            else .ok none c1
          match natStep with
          | .err => .err
          | .ok (some e₂) c2 =>
            let pend' := if inScope then e :: pend else pend
            if hExprIsLit e₂ then flushWhnfPend effDepth pend' e₂ c2
            else whnfLoopCached fuel ctx effDepth pend' e₂ c2
          | .ok none c2 =>
            let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
            match uOpt with
            | some e₂ =>
              let pend' := if inScope then e :: pend else pend
              whnfLoopCached fuel ctx effDepth pend' e₂ c2a
            | none =>
              let pend' := if inScope && !hexprEqFO e e₁ then e :: pend else pend
              flushWhnfPend effDepth pend' e₁ c2a) := rfl

private theorem step_whnfLoopCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d pend e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      (∀ p ∈ pend, p.Wf ∧ d ≤ fvarBoundDeep p.toExpr ∧
        fvarBoundDeep e.toExpr ≤ d ∧
        Red env (fvarBoundDeep p.toExpr) p.toExpr e.toExpr) →
      whnfLoopCached (fuel + 1) ctx d pend e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro d pend e c out c' heW heC hc hpend h
  rw [whnfLoopCached_succ] at h
  have hSC := StoreClosed.of_envWF hwf
  rcases match_whnfKind_res_eq h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk, h⟩ | ⟨_, h⟩
  · obtain ⟨rfl, hc'⟩ := flushWhnfPend_sound hSC hc heW heC hpend .refl h
    exact ⟨heW, heC, fun hf => hf, .refl, hc'⟩
  · exact nomatch h
  · have heFv0 : fvarBoundDeep e.toExpr = 0 := by
      cases e <;> simp [hClassifyWhnfKind] at hk; rfl
    rcases match_optExpr_res_eq h with ⟨hit, hget, h⟩ | ⟨_, h⟩
    · obtain ⟨hitW, hred0, hfvHit, hitC⟩ := ExprCache.get?_sound hc.whnfOk heW hget
      have hredD : Red env d e.toExpr hit.toExpr :=
        Red.lift_fvarBound hSC (heFv0 ▸ Nat.zero_le d) (Nat.le_refl _) hfvHit hred0
      obtain ⟨rfl, hc'⟩ := flushWhnfPend_sound hSC hc hitW hitC hpend hredD h
      exact ⟨hitW, hitC, fun _ => Nat.le_trans hfvHit (heFv0 ▸ Nat.zero_le d), hredD, hc'⟩
    · obtain ⟨hc1, hunf⟩ := hUnfoldConstHead_spec hfa hwf heC hc
      split at h; rename_i uOpt c1 huR
      rw [huR] at hc1 hunf
      rcases match_optExpr_res_eq h with ⟨e₂, huSome, h⟩ | ⟨_, h⟩
      · obtain ⟨he2W, he2C, huf⟩ := hunf e₂ huSome
        have he2Fv0 : fvarBoundDeep e₂.toExpr ≤ 0 :=
          fvarBoundDeep_unfoldDefinition hSC huf (Nat.le_of_eq heFv0)
        have hpend' : ∀ p ∈ e :: pend, p.Wf ∧ 0 ≤ fvarBoundDeep p.toExpr ∧
            fvarBoundDeep e₂.toExpr ≤ 0 ∧
            Red env (fvarBoundDeep p.toExpr) p.toExpr e₂.toExpr := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨heW, Nat.zero_le _, he2Fv0, .delta huf⟩
          · obtain ⟨hpW, _, _, hpr⟩ := hpend p hp'
            exact ⟨hpW, Nat.zero_le _, he2Fv0, .trans hpr (.delta huf)⟩
        obtain ⟨hoW, hoC, hoFv0, hred0, hc'⟩ := ih.whnfLoop 0 (e :: pend) e₂ c1 out c' he2W he2C hc1 hpend' h
        have hfvOut0 : fvarBoundDeep out.toExpr ≤ 0 := hoFv0 he2Fv0
        exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut0 (Nat.zero_le d),
          Red.lift_fvarBound hSC (Nat.zero_le d) (Nat.le_of_eq heFv0) hfvOut0 (.trans (.delta huf) hred0), hc'⟩
      · obtain ⟨rfl, hc'⟩ := flushWhnfPend_sound hSC hc1 heW heC hpend .refl h
        exact ⟨heW, heC, fun hf => hf, .refl, hc'⟩
  · let inScope := Nat.ble (HExpr.fvarBound e) d
    let effDepth := if inScope then HExpr.fvarBound e else d
    have hpendEff : ∀ p ∈ pend, p.Wf ∧ effDepth ≤ fvarBoundDeep p.toExpr ∧
        fvarBoundDeep e.toExpr ≤ effDepth ∧
        Red env (fvarBoundDeep p.toExpr) p.toExpr e.toExpr := by
      intro p hp
      obtain ⟨hpW, hpd, hed, hpr⟩ := hpend p hp
      have hble : inScope = true := by
        simp only [inScope]; rw [heW.fvarBound_eq]; exact Nat.ble_eq_true_of_le hed
      have heff : effDepth = fvarBoundDeep e.toExpr := by
        simp only [effDepth, hble, ↓reduceIte]; exact heW.fvarBound_eq
      rw [heff]
      exact ⟨hpW, Nat.le_trans hed hpd, Nat.le_refl _, hpr⟩
    have hpush : ∀ (cond : Bool) (hcond : cond = true → inScope = true) {eNext : HExpr md},
        (fvarBoundDeep e.toExpr ≤ effDepth → fvarBoundDeep eNext.toExpr ≤ effDepth) →
        Red env effDepth e.toExpr eNext.toExpr →
        ∀ p ∈ (if cond then e :: pend else pend), p.Wf ∧ effDepth ≤ fvarBoundDeep p.toExpr ∧
          fvarBoundDeep eNext.toExpr ≤ effDepth ∧
          Red env (fvarBoundDeep p.toExpr) p.toExpr eNext.toExpr := by
      intro cond hcond eNext heNextFv hredNext
      by_cases hc0 : cond = true
      · rw [ite_eq_left hc0]
        have hble := hcond hc0
        have heff : effDepth = fvarBoundDeep e.toExpr := by
          simp only [effDepth, hble, ↓reduceIte]; exact heW.fvarBound_eq
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨heW, Nat.le_of_eq heff, heNextFv (Nat.le_of_eq heff.symm), heff ▸ hredNext⟩
        · obtain ⟨hpW, hpeff, heeff, hpr⟩ := hpendEff p hp'
          have hneff := heNextFv heeff
          exact ⟨hpW, hpeff, hneff, .trans hpr (Red.lift_fvarBound hSC hpeff heeff hneff hredNext)⟩
      · rw [ite_eq_right hc0]
        intro p hp
        obtain ⟨hpW, hpeff, heeff, hpr⟩ := hpendEff p hp
        have hneff := heNextFv heeff
        exact ⟨hpW, hpeff, hneff, .trans hpr (Red.lift_fvarBound hSC hpeff heeff hneff hredNext)⟩
    have hbody : ∀ c0, c0.Ok env →
        (match whnfCoreCached fuel ctx false effDepth e c0 with
         | .err => CacheRes.err
         | .ok e₁ c1 =>
           let natStep : CacheOptRes md :=
             if hIsNatRedCandidate e₁ then reduceNatCached fuel ctx effDepth e₁ c1
             else .ok none c1
           match natStep with
           | .err => CacheRes.err
           | .ok (some e₂) c2 =>
             let pend' := if inScope then e :: pend else pend
             if hExprIsLit e₂ then flushWhnfPend effDepth pend' e₂ c2
             else whnfLoopCached fuel ctx effDepth pend' e₂ c2
           | .ok none c2 =>
             let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
             match uOpt with
             | some e₂ =>
               let pend' := if inScope then e :: pend else pend
               whnfLoopCached fuel ctx effDepth pend' e₂ c2a
             | none =>
               let pend' := if inScope && !hexprEqFO e e₁ then e :: pend else pend
               flushWhnfPend effDepth pend' e₁ c2a) = CacheRes.ok out c' →
        out.Wf ∧ out.toExpr.constsResolve env = true ∧
        (fvarBoundDeep e.toExpr ≤ effDepth → fvarBoundDeep out.toExpr ≤ effDepth) ∧
        Red env effDepth e.toExpr out.toExpr ∧ c'.Ok env := by
      intro c0 hc0 hb
      rcases match_cacheRes_res_eq hb with ⟨_, hb⟩ | ⟨e₁, c1, hwc, hb⟩
      · exact nomatch hb
      · obtain ⟨he1W, he1C, he1Fv, hred1, hc1⟩ := ih.whnfCore false effDepth e c0 e₁ c1 heW heC hc0 hwc
        rcases match_optRes_res_eq hb with ⟨_, hb⟩ | ⟨e₂, c2, hnat, hb⟩ | ⟨c2, hnat, hb⟩
        · exact nomatch hb
        · have ⟨he2W, he2C, he2Fv, hred2, hc2⟩ : e₂.Wf ∧ e₂.toExpr.constsResolve env = true ∧
              (fvarBoundDeep e₁.toExpr ≤ effDepth → fvarBoundDeep e₂.toExpr ≤ effDepth) ∧
              Red env effDepth e₁.toExpr e₂.toExpr ∧ c2.Ok env := by
            by_cases hcand : hIsNatRedCandidate e₁ = true
            · rw [ite_eq_left hcand] at hnat
              obtain ⟨hc2, hrS⟩ := ih.reduceNat effDepth e₁ c1 (some e₂) c2 he1W he1C hc1 hnat
              obtain ⟨hw, hcr, hfv, hred⟩ := hrS e₂ rfl
              exact ⟨hw, hcr, hfv, hred, hc2⟩
            · rw [ite_eq_right hcand] at hnat; exact nomatch hnat
          have hpend2 := hpush inScope id (fun hf => he2Fv (he1Fv hf)) (.trans hred1 hred2)
          by_cases hlit : hExprIsLit e₂ = true
          · rw [ite_eq_left hlit] at hb
            obtain ⟨rfl, hc'⟩ := flushWhnfPend_sound hSC hc2 he2W he2C hpend2 .refl hb
            exact ⟨he2W, he2C, fun hf => he2Fv (he1Fv hf), .trans hred1 hred2, hc'⟩
          · rw [ite_eq_right hlit] at hb
            obtain ⟨hoW, hoC, hoFv, hred3, hc'⟩ :=
              ih.whnfLoop effDepth (if inScope then e :: pend else pend) e₂ c2 out c' he2W he2C hc2 hpend2 hb
            exact ⟨hoW, hoC, fun hf => hoFv (he2Fv (he1Fv hf)), .trans hred1 (.trans hred2 hred3), hc'⟩
        · have hc2 : c2.Ok env := by
            by_cases hcand : hIsNatRedCandidate e₁ = true
            · rw [ite_eq_left hcand] at hnat
              exact (ih.reduceNat effDepth e₁ c1 none c2 he1W he1C hc1 hnat).1
            · rw [ite_eq_right hcand] at hnat; cases hnat; exact hc1
          obtain ⟨hc2a, hunf⟩ := hUnfoldDefinition_spec hfa hwf he1W he1C hc2
          split at hb; rename_i uOpt c2a huR
          rw [huR] at hc2a hunf
          rcases match_optExpr_res_eq hb with ⟨e₂, huSome, hb⟩ | ⟨_, hb⟩
          · obtain ⟨he2W, he2C, hredU, hfvU⟩ := hunf e₂ huSome
            have hpend2 := hpush inScope id (fun hf => Nat.le_trans hfvU (he1Fv hf)) (.trans hred1 (hredU effDepth))
            obtain ⟨hoW, hoC, hoFv, hred2, hc'⟩ :=
              ih.whnfLoop effDepth (if inScope then e :: pend else pend) e₂ c2a out c' he2W he2C hc2a hpend2 hb
            exact ⟨hoW, hoC, fun hf => hoFv (Nat.le_trans hfvU (he1Fv hf)),
              .trans hred1 (.trans (hredU effDepth) hred2), hc'⟩
          · have hpend1 := hpush (inScope && !hexprEqFO e e₁) (fun h0 => (Bool.and_eq_true .. |>.mp h0).1)
              he1Fv hred1
            obtain ⟨rfl, hc'⟩ := flushWhnfPend_sound hSC hc2a he1W he1C hpend1 .refl hb
            exact ⟨he1W, he1C, he1Fv, hred1, hc'⟩
    rcases match_optExpr_res_eq h with ⟨hit, hhit, h⟩ | ⟨_, h⟩
    · by_cases hble : Nat.ble (HExpr.fvarBound e) d = true
      · rw [ite_eq_left hble] at hhit
        have hfvLe : fvarBoundDeep e.toExpr ≤ d := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hble
        obtain ⟨hitW, hred0, hfvHit, hitC⟩ := ExprCache.get?_sound hc.whnfOk heW hhit
        have hredD : Red env d e.toExpr hit.toExpr :=
          Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvHit hred0
        obtain ⟨rfl, hc'⟩ := flushWhnfPend_sound hSC hc hitW hitC hpend hredD h
        exact ⟨hitW, hitC, fun _ => Nat.le_trans hfvHit hfvLe, hredD, hc'⟩
      · rw [ite_eq_right hble] at hhit; exact nomatch hhit
    · obtain ⟨hoW, hoC, hoFv, hredE, hc'⟩ := hbody c hc h
      by_cases hble : Nat.ble (HExpr.fvarBound e) d = true
      · have heff : effDepth = fvarBoundDeep e.toExpr := by
          simp only [effDepth, inScope, hble, ↓reduceIte]; exact heW.fvarBound_eq
        have hfvLe : fvarBoundDeep e.toExpr ≤ d := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hble
        rw [heff] at hoFv hredE
        have hfvOut : fvarBoundDeep out.toExpr ≤ fvarBoundDeep e.toExpr := hoFv (Nat.le_refl _)
        exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut hfvLe,
          Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvOut hredE, hc'⟩
      · have heff : effDepth = d := by simp only [effDepth, inScope, hble, Bool.false_eq_true, ↓reduceIte]
        rw [heff] at hoFv hredE
        exact ⟨hoW, hoC, hoFv, hredE, hc'⟩

private theorem whnfCached_succ {md : Mode} (fuel : Nat) (ctx : FinalHEnv md)
    (depth : Nat) (e : HExpr md) (cache : CheckCache md) :
    whnfCached (fuel + 1) ctx depth e cache =
    (match hClassifyWhnfKind e with
    | .val => .ok e cache
    | .err => .err
    | .constHead =>
      match cache.whnfC.get? e with
      | some hit => .ok hit cache
      | none =>
        let (uOpt, c1) := hUnfoldConstHead ctx e cache
        match uOpt with
        | some e₂ =>
          match whnfLoopCached fuel ctx 0 [] e₂ c1 with
          | .err => .err
          | .ok out c2 =>
            if !HExpr.hasFvar out then
              .ok out (c2.setWhnf e out)
            else .err
        | none => .ok e c1
    | .redex =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        match cache.whnfC.get? e with
        | some hit => .ok hit cache
        | none =>
          match whnfCoreCached fuel ctx false k e cache with
          | .err => .err
          | .ok e₁ c1 =>
            let natStep : CacheOptRes md :=
              if hIsNatRedCandidate e₁ then reduceNatCached fuel ctx k e₁ c1
              else .ok none c1
            match natStep with
            | .err => .err
            | .ok (some e₂) c2 =>
              if hExprIsLit e₂ then
                if HExpr.fvarBoundLe k e₂ then
                  .ok e₂ (c2.setWhnf e e₂)
                else .err
              else
                match whnfLoopCached fuel ctx k [] e₂ c2 with
                | .err => .err
                | .ok out c3 =>
                  if HExpr.fvarBoundLe k out then
                    .ok out (c3.setWhnf e out)
                  else .err
            | .ok none c2 =>
              let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
              match uOpt with
              | some e₂ =>
                match whnfLoopCached fuel ctx k [] e₂ c2a with
                | .err => .err
                | .ok out c3 =>
                  if HExpr.fvarBoundLe k out then
                    .ok out (c3.setWhnf e out)
                  else .err
              | none =>
                if HExpr.fvarBoundLe k e₁ then
                  if hexprEqFO e e₁ then .ok e₁ c2a
                  else .ok e₁ (c2a.setWhnf e e₁)
                else .err
      else whnfLoopCached fuel ctx depth [] e cache) := rfl

private theorem step_whnfCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : CoreCachedSound env ctx fuel) :
    ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      whnfCached (fuel + 1) ctx d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
      Red env d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro d e c out c' heW heC hc h
  rw [whnfCached_succ] at h
  have hSC := StoreClosed.of_envWF hwf
  rcases match_whnfKind_res_eq h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk, h⟩ | ⟨_, h⟩
  · cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc⟩
  · exact nomatch h
  · have heFv0 : fvarBoundDeep e.toExpr = 0 := by
      cases e <;> simp [hClassifyWhnfKind] at hk; rfl
    rcases match_optExpr_res_eq h with ⟨hit, hget, h⟩ | ⟨_, h⟩
    · cases h
      obtain ⟨hitW, hred0, hfvHit, hitC⟩ := ExprCache.get?_sound hc.whnfOk heW hget
      exact ⟨hitW, hitC, fun _ => Nat.le_trans hfvHit (heFv0 ▸ Nat.zero_le d),
        Red.lift_fvarBound hSC (heFv0 ▸ Nat.zero_le d) (Nat.le_refl _) hfvHit hred0, hc⟩
    · obtain ⟨hc1, hunf⟩ := hUnfoldConstHead_spec hfa hwf heC hc
      split at h; rename_i uOpt c1 huR
      rw [huR] at hc1 hunf
      rcases match_optExpr_res_eq h with ⟨e₂, huSome, h⟩ | ⟨_, h⟩
      · obtain ⟨he2W, he2C, huf⟩ := hunf e₂ huSome
        rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨out0, c2, hwl, h⟩
        · exact nomatch h
        · obtain ⟨hoW, hoC, _, hred0, hc2⟩ :=
            ih.whnfLoop 0 [] e₂ c1 out0 c2 he2W he2C hc1 (fun _ hp => nomatch hp) hwl
          by_cases hnfv : (!HExpr.hasFvar out0) = true
          · rw [ite_eq_left hnfv] at h; cases h
            have hhf : out.toExpr.hasFvar = false := by
              rw [← hoW.hasFvar_eq]
              cases h0 : HExpr.hasFvar out with
              | false => rfl
              | true => rw [h0] at hnfv; exact absurd hnfv (by decide)
            have hfvOut0 : fvarBoundDeep out.toExpr ≤ 0 := by
              rw [fvarBoundDeep_of_hasFvar_false _ hhf]; exact Nat.le_refl 0
            have hredAll0 : Red env (fvarBoundDeep e.toExpr) e.toExpr out.toExpr := by
              rw [heFv0]; exact .trans (.delta huf) hred0
            exact ⟨hoW, hoC, fun _ => Nat.le_trans hfvOut0 (Nat.zero_le d),
              Red.lift_fvarBound hSC (heFv0 ▸ Nat.zero_le d) (Nat.le_refl _) (heFv0 ▸ hfvOut0) hredAll0,
              hc2.setWhnf heW hoW ⟨hredAll0, heFv0 ▸ hfvOut0, hoC⟩⟩
          · rw [ite_eq_right hnfv] at h; exact nomatch h
      · cases h; exact ⟨heW, heC, fun hf => hf, .refl, hc1⟩
  · by_cases hble : Nat.ble (HExpr.fvarBound e) d = true
    · rw [ite_eq_left hble] at h
      have hfvLe : fvarBoundDeep e.toExpr ≤ d := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hble
      have hfin : ∀ (res : HExpr md) (cEnd : CheckCache md),
          res.Wf → res.toExpr.constsResolve env = true →
          Red env (HExpr.fvarBound e) e.toExpr res.toExpr → cEnd.Ok env →
          (if HExpr.fvarBoundLe (HExpr.fvarBound e) res then CacheRes.ok res (cEnd.setWhnf e res) else CacheRes.err) = CacheRes.ok out c' →
          out.Wf ∧ out.toExpr.constsResolve env = true ∧
          (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
          Red env d e.toExpr out.toExpr ∧ c'.Ok env := by
        intro res cEnd hrW hrC hredK hcEnd hfin0
        by_cases hleO : HExpr.fvarBoundLe (HExpr.fvarBound e) res = true
        · rw [ite_eq_left hleO] at hfin0; cases hfin0
          have hfvOut : fvarBoundDeep out.toExpr ≤ fvarBoundDeep e.toExpr :=
            heW.fvarBound_eq ▸ (hrW.fvarBoundLe_iff _).mp hleO
          have hredK' : Red env (fvarBoundDeep e.toExpr) e.toExpr out.toExpr := heW.fvarBound_eq ▸ hredK
          exact ⟨hrW, hrC, fun _ => Nat.le_trans hfvOut hfvLe,
            Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvOut hredK',
            hcEnd.setWhnf heW hrW ⟨hredK', hfvOut, hrC⟩⟩
        · rw [ite_eq_right hleO] at hfin0; exact nomatch hfin0
      rcases match_optExpr_res_eq h with ⟨hit, hget, h⟩ | ⟨_, h⟩
      · cases h
        obtain ⟨hitW, hred0, hfvHit, hitC⟩ := ExprCache.get?_sound hc.whnfOk heW hget
        exact ⟨hitW, hitC, fun _ => Nat.le_trans hfvHit hfvLe,
          Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvHit hred0, hc⟩
      · rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨e₁, c1, hwc, h⟩
        · exact nomatch h
        · obtain ⟨he1W, he1C, _, hred1, hc1⟩ := ih.whnfCore false (HExpr.fvarBound e) e c e₁ c1 heW heC hc hwc
          rcases match_optRes_res_eq h with ⟨_, h⟩ | ⟨e₂, c2, hnat, h⟩ | ⟨c2, hnat, h⟩
          · exact nomatch h
          · have ⟨he2W, he2C, hred2, hc2⟩ : e₂.Wf ∧ e₂.toExpr.constsResolve env = true ∧
                Red env (HExpr.fvarBound e) e₁.toExpr e₂.toExpr ∧ c2.Ok env := by
              by_cases hcand : hIsNatRedCandidate e₁ = true
              · rw [ite_eq_left hcand] at hnat
                obtain ⟨hc2, hrS⟩ := ih.reduceNat (HExpr.fvarBound e) e₁ c1 (some e₂) c2 he1W he1C hc1 hnat
                obtain ⟨hw, hcr, _, hred⟩ := hrS e₂ rfl
                exact ⟨hw, hcr, hred, hc2⟩
              · rw [ite_eq_right hcand] at hnat; exact nomatch hnat
            by_cases hlit : hExprIsLit e₂ = true
            · rw [ite_eq_left hlit] at h
              exact hfin e₂ c2 he2W he2C (.trans hred1 hred2) hc2 h
            · rw [ite_eq_right hlit] at h
              rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨out0, c3, hwl, h⟩
              · exact nomatch h
              · obtain ⟨hoW, hoC, _, hred3, hc3⟩ :=
                  ih.whnfLoop (HExpr.fvarBound e) [] e₂ c2 out0 c3 he2W he2C hc2 (fun _ hp => nomatch hp) hwl
                exact hfin out0 c3 hoW hoC (.trans hred1 (.trans hred2 hred3)) hc3 h
          · have hc2 : c2.Ok env := by
              by_cases hcand : hIsNatRedCandidate e₁ = true
              · rw [ite_eq_left hcand] at hnat
                exact (ih.reduceNat (HExpr.fvarBound e) e₁ c1 none c2 he1W he1C hc1 hnat).1
              · rw [ite_eq_right hcand] at hnat; cases hnat; exact hc1
            obtain ⟨hc2a, hunf⟩ := hUnfoldDefinition_spec hfa hwf he1W he1C hc2
            split at h; rename_i uOpt c2a huR
            rw [huR] at hc2a hunf
            rcases match_optExpr_res_eq h with ⟨e₂, huSome, h⟩ | ⟨_, h⟩
            · obtain ⟨he2W, he2C, hredU, _⟩ := hunf e₂ huSome
              rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨out0, c3, hwl, h⟩
              · exact nomatch h
              · obtain ⟨hoW, hoC, _, hred2, hc3⟩ :=
                  ih.whnfLoop (HExpr.fvarBound e) [] e₂ c2a out0 c3 he2W he2C hc2a (fun _ hp => nomatch hp) hwl
                exact hfin out0 c3 hoW hoC (.trans hred1 (.trans (hredU (HExpr.fvarBound e)) hred2)) hc3 h
            · by_cases hleO : HExpr.fvarBoundLe (HExpr.fvarBound e) e₁ = true
              · rw [ite_eq_left hleO] at h
                have hfvOut : fvarBoundDeep e₁.toExpr ≤ fvarBoundDeep e.toExpr :=
                  heW.fvarBound_eq ▸ (he1W.fvarBoundLe_iff _).mp hleO
                have hredK' : Red env (fvarBoundDeep e.toExpr) e.toExpr e₁.toExpr := heW.fvarBound_eq ▸ hred1
                have hredD : Red env d e.toExpr e₁.toExpr :=
                  Red.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvOut hredK'
                by_cases heq : hexprEqFO e e₁ = true
                · rw [ite_eq_left heq] at h; cases h
                  exact ⟨he1W, he1C, fun _ => Nat.le_trans hfvOut hfvLe, hredD, hc2a⟩
                · rw [ite_eq_right heq] at h; cases h
                  exact ⟨he1W, he1C, fun _ => Nat.le_trans hfvOut hfvLe, hredD,
                    hc2a.setWhnf heW he1W ⟨hredK', hfvOut, he1C⟩⟩
              · rw [ite_eq_right hleO] at h; exact nomatch h
    · rw [ite_eq_right hble] at h
      exact ih.whnfLoop d [] e c out c' heW heC hc (fun _ hp => nomatch hp) h

private theorem coreCached_sound (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env) :
    ∀ fuel, CoreCachedSound env ctx fuel
  | 0 => coreCached_zero env ctx
  | fuel + 1 =>
    let ih := coreCached_sound hfa hwf hrc hnop fuel
    let hse := step_structEtaCertWithCached_both hfa hwf ih
    { reduceNat := step_reduceNatCached hfa hnop ih
      iotaRec := step_iotaRecCached hfa hwf ih
      majorToCtor := step_majorToCtorCached hfa hwf hrc ih
      structEtaCertWith := hse.1
      structEtaCertWith_proj := hse.2
      defeqCore := step_defeqCoreCached hfa hwf ih
      whnfCoreStep := step_whnfCoreStepCached hfa hwf ih
      whnfCore := step_whnfCoreCached hwf ih
      inferIO := step_inferIOCached hfa hwf ih
      inferIOStep := step_inferIOStepCached hfa hwf ih
      structUnitCert := step_structUnitCertCached hfa hwf ih
      proofIrrel := step_proofIrrelCached hfa hwf ih
      propIrrel := step_propIrrelCached ih
      stuckIrrel := step_stuckIrrelCached ih
      defeqStuck := step_defeqStuckCached hfa hwf ih
      whnfLoop := step_whnfLoopCached hfa hwf ih
      whnf := step_whnfCached hfa hwf ih
      iotaCertsSpine := step_iotaCertsSpineCached ih
      structEtaProjCerts := step_structEtaProjCertsCached hfa hwf ih
      etaCert := step_etaCertCached ih
      defEqList := step_defEqListCached ih
      defeq := step_defeqCached hfa hwf ih
      whnfBetaSpine := step_whnfBetaSpineCached ih
      inferIOAppSpine := step_inferIOAppSpineCached ih
      inferIOAppSpineArr := step_inferIOAppSpineArrCached ih
      inferIOForallTele := step_inferIOForallTeleCached hwf ih
      inferIOLamTele := step_inferIOLamTeleCached hfa hwf ih
      defeqTele := step_defeqTeleCached ih }

end CoreSteps

/-! ## Public Core Soundness Theorems -/

theorem whnfCoreCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {cheap : Bool} {d : Nat} {e out : HExpr md} {c c' : CheckCache md}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : whnfCoreCached fuel ctx cheap d e c = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Rules.Red env d e.toExpr out.toExpr ∧ c'.Ok env :=
  (coreCached_sound hfa hwf hrc hnop fuel).whnfCore cheap d e c out c' heW heC hc h

theorem whnfCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {e out : HExpr md} {c c' : CheckCache md}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : whnfCached fuel ctx d e c = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    (fvarBoundDeep e.toExpr ≤ d → fvarBoundDeep out.toExpr ≤ d) ∧
    Rules.Red env d e.toExpr out.toExpr ∧ c'.Ok env :=
  (coreCached_sound hfa hwf hrc hnop fuel).whnf d e c out c' heW heC hc h

theorem inferIOCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {e out : HExpr md} {c c' : CheckCache md}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : inferIOCached fuel ctx d e c = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Rules.Infer env .io d e.toExpr out.toExpr ∧ c'.Ok env :=
  (coreCached_sound hfa hwf hrc hnop fuel).inferIO d e c out c' heW heC hc h

theorem defeqCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {canCache : Bool} {a b : HExpr md} {c c' : CheckCache md} {res : Bool}
    (haW : a.Wf) (hbW : b.Wf)
    (haC : a.toExpr.constsResolve env = true) (hbC : b.toExpr.constsResolve env = true)
    (hc : c.Ok env) (h : defeqCached fuel ctx d canCache a b c = .ok res c') :
    c'.Ok env ∧ (res = true → Rules.DefEq env d a.toExpr b.toExpr) :=
  (coreCached_sound hfa hwf hrc hnop fuel).defeq d canCache a b c res c' haW hbW haC hbC hc h

theorem isDefEqCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {a b : HExpr md} {c c' : CheckCache md} {res : Bool}
    (haW : a.Wf) (hbW : b.Wf)
    (haC : a.toExpr.constsResolve env = true) (hbC : b.toExpr.constsResolve env = true)
    (hc : c.Ok env) (h : isDefEqCached fuel ctx d a b c = .ok res c') :
    c'.Ok env ∧ (res = true → Rules.DefEq env d a.toExpr b.toExpr) :=
  defeqCached_sound hfa hwf hrc hnop haW hbW haC hbC hc h

theorem ensureSortCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {e : HExpr md} {c c' : CheckCache md} {u : Level}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : ensureSortCached fuel ctx d e c = .ok u c') :
    Rules.Red env d e.toExpr (.sort u) ∧ c'.Ok env := by
  unfold ensureSortCached at h
  cases hw : whnfCached fuel ctx d e c with
  | err => simp only [hw] at h; exact nomatch h
  | ok w c1 =>
    simp only [hw] at h
    obtain ⟨_, _, _, hred, hc1⟩ := whnfCached_sound hfa hwf hrc hnop heW heC hc hw
    cases hs : hExprAsSort? w with
    | none => simp only [hs] at h; exact nomatch h
    | some u0 =>
      simp only [hs] at h; cases h
      rw [hExprAsSort?_eq_some hs] at hred
      exact ⟨hred, hc1⟩

/-! ## Section 3: Full-Grade `inferCached` Mutual Block Soundness (`InferCachedSound`) -/

section InferSteps

open Rules

private structure InferCachedSound {md : Mode} (env : Env md) (ctx : FinalHEnv md) (fuel : Nat) : Prop where
  infer : ∀ d e c out c',
    e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    inferCached fuel ctx d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .full d e.toExpr out.toExpr ∧ c'.Ok env
  inferStep : ∀ d e c out c',
    e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    inferStepCached fuel ctx d e c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .full d e.toExpr out.toExpr ∧ c'.Ok env
  inferAppSpine : ∀ d f tySpine subsRev args c out c',
    tySpine.Wf → tySpine.toExpr.constsResolve env = true →
    (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
    hAllBVarClosed subsRev = true →
    Infer env .full d f (tySpine.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) →
    c.Ok env → inferAppSpineCached fuel ctx d tySpine subsRev args c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Infer env .full d (Expr.mkAppN f (args.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env
  inferAppSpineArr : ∀ d f tySpine (argsRev : Array (HExpr md)) rem count c out c',
    tySpine.Wf → tySpine.toExpr.constsResolve env = true →
    rem + count ≤ argsRev.size →
    (∀ a ∈ argsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true ∧ a.toExpr.bvarBound = 0) →
    Infer env .full d f
      (tySpine.toExpr.instantiateList (((argsRev.toList.drop rem).take count).map HExpr.toExpr) 0) →
    c.Ok env → inferAppSpineArrCached fuel ctx d tySpine argsRev rem count c = .ok out c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Infer env .full d (Expr.mkAppN f ((argsRev.toList.take rem).reverse.map HExpr.toExpr)) out.toExpr ∧
    c'.Ok env
  inferForallTele : ∀ d e fvsRev c u pw c',
    e.Wf → e.toExpr.constsResolve env = true →
    (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    hAllBVarClosed fvsRev = true → c.Ok env →
    inferForallTeleCached fuel ctx d e fvsRev c = .ok u pw c' →
    c'.Ok env ∧ pw = Level.zeronessOf u ∧
    ∃ sb, Infer env .full d (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) sb ∧
      Red env d sb (.sort u)
  inferLamTele : ∀ baseDepth k e fvsRev c res c',
    e.Wf → e.toExpr.constsResolve env = true →
    (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
    fvsRev.length = k →
    IsFvarChain baseDepth (fvsRev.map HExpr.toExpr) →
    e.toExpr.fvarRange ≤ baseDepth → e.toExpr.bvarBound ≤ k →
    c.Ok env → inferLamTeleCached fuel ctx baseDepth k e fvsRev c = .ok res c' →
    res.Wf ∧ res.toExpr.constsResolve env = true ∧ c'.Ok env ∧
    ∃ rawTy, Infer env .full (baseDepth + k)
      (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) rawTy ∧
      res.toExpr = rawTy.abstractRange baseDepth k 0

variable {md : Mode} {env : Env md} {ctx : FinalHEnv md} {fuel : Nat}

private theorem inferCached_zero (env : Env md) (ctx : FinalHEnv md) :
    InferCachedSound env ctx 0 where
  infer := fun _ _ _ _ _ _ _ _ h => nomatch h
  inferStep := fun _ _ _ _ _ _ _ _ h => nomatch h
  inferAppSpine := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  inferAppSpineArr := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  inferForallTele := fun _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  inferLamTele := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h

private theorem step_inferAppSpineCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : InferCachedSound env ctx fuel) :
    ∀ d f tySpine subsRev args c out c',
      tySpine.Wf → tySpine.toExpr.constsResolve env = true →
      (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      (∀ a ∈ args, a.Wf ∧ a.toExpr.constsResolve env = true) →
      hAllBVarClosed subsRev = true →
      Infer env .full d f (tySpine.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) →
      c.Ok env → inferAppSpineCached (fuel + 1) ctx d tySpine subsRev args c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      Infer env .full d (Expr.mkAppN f (args.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
  intro d f tySpine subsRev args c out c' htyW htyC hsubs hargs hcl hf hc h
  unfold inferAppSpineCached at h
  have hsubsW : ∀ s ∈ subsRev, s.Wf := fun s hs => (hsubs s hs).1
  have hcl0 : ∀ s ∈ subsRev, s.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hsubsW).mp hcl
  have hsubsC : ∀ x ∈ subsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hsubs s hs).2
  cases args with
  | nil =>
    obtain ⟨hvW, hvE, hc0⟩ := CheckCache.instListClosedC_spec hc htyW hsubsW hcl0 0
    have hvC : (c.instListClosedC tySpine subsRev 0).val.toExpr.constsResolve env = true := by
      rw [hvE]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC hsubsC
    have hres : out = (c.instListClosedC tySpine subsRev 0).val ∧ c' = (c.instListClosedC tySpine subsRev 0).cache := by
      cases h; exact ⟨rfl, rfl⟩
    rw [hres.1, hres.2]
    exact ⟨hvW, hvC, by simp only [List.map_nil, Expr.mkAppN, List.foldl_nil, hvE]; exact hf, hc0⟩
  | cons arg rest =>
    have ha := hargs arg (List.mem_cons_self ..)
    have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    by_cases hbb : Nat.beq arg.bvarBound 0 = true
    · simp only [hbb, ↓reduceIte] at h
      have hcl' : hAllBVarClosed (arg :: subsRev) = true := by
        simp only [hAllBVarClosed, hbb, hcl, Bool.and_self]
      have hsubs' : ∀ s ∈ arg :: subsRev, s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hm; exact ha; exact hsubs s hm
      cases hp : hExprAsForall? tySpine with
      | some p =>
        simp only [hp] at h
        obtain ⟨htyEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
        obtain ⟨hpTyW, hpBodyW⟩ := hsubW htyW
        obtain ⟨hpTyC, hpBodyC⟩ := hsubC env htyC
        rw [htyEq, Expr.instantiateList] at hf
        cases hta : inferCached fuel ctx d arg c with
        | err => simp only [hta] at h; exact nomatch h
        | ok ta c1 =>
          simp only [hta] at h
          obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.infer d arg c ta c1 ha.1 ha.2 hc hta
          by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
          · rw [ite_eq_left heqi] at h
            have hdeT : DefEq env d ta.toExpr (p.ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0) := by
              rw [hEqInstListClosed_sound hcl0 hpTyW heqi]; exact .refl
            have hfa' : Infer env .full d (.app f arg.toExpr)
                (p.body.toExpr.instantiateList ((arg :: subsRev).map HExpr.toExpr) 0) := by
              simp only [List.map_cons, Expr.instantiateList_cons]; exact .app hf .refl hinfA hdeT
            exact ih.inferAppSpine d (.app f arg.toExpr) p.body (arg :: subsRev) rest c1 out c'
              hpBodyW hpBodyC hsubs' hrest hcl' hfa' hc1 h
          · rw [ite_eq_right heqi] at h
            obtain ⟨hptyW, hptyE, hc1a⟩ := CheckCache.instListClosedC_spec hc1 hpTyW hsubsW hcl0 0
            have hptyC : (c1.instListClosedC p.ty subsRev 0).val.toExpr.constsResolve env = true := by
              rw [hptyE]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hsubsC
            cases hde : defeqCached fuel ctx d true ta (c1.instListClosedC p.ty subsRev 0).val
                (c1.instListClosedC p.ty subsRev 0).cache with
            | err => simp only [hde] at h; exact nomatch h
            | ok okd c2 =>
              simp only [hde] at h
              obtain ⟨hc2, hdeS⟩ := defeqCached_sound hfa hwf hrc hnop htaW hptyW htaC hptyC hc1a hde
              cases okd with
              | false => exact nomatch h
              | true =>
                have hdeT := hdeS rfl; rw [hptyE] at hdeT
                have hfa' : Infer env .full d (.app f arg.toExpr)
                    (p.body.toExpr.instantiateList ((arg :: subsRev).map HExpr.toExpr) 0) := by
                  simp only [List.map_cons, Expr.instantiateList_cons]; exact .app hf .refl hinfA hdeT
                exact ih.inferAppSpine d (.app f arg.toExpr) p.body (arg :: subsRev) rest c2 out c'
                  hpBodyW hpBodyC hsubs' hrest hcl' hfa' hc2 h
      | none =>
        simp only [hp] at h
        obtain ⟨hsp'W, hsp'E, hc0⟩ := CheckCache.instListClosedC_spec hc htyW hsubsW hcl0 0
        have hsp'C : (c.instListClosedC tySpine subsRev 0).val.toExpr.constsResolve env = true := by
          rw [hsp'E]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC hsubsC
        cases hwf1 : whnfCached fuel ctx d (c.instListClosedC tySpine subsRev 0).val
            (c.instListClosedC tySpine subsRev 0).cache with
        | err => simp only [hwf1] at h; exact nomatch h
        | ok wf c1 =>
          simp only [hwf1] at h
          obtain ⟨hwfW, hwfC, _, hred, hc1⟩ := whnfCached_sound hfa hwf hrc hnop hsp'W hsp'C hc0 hwf1
          cases hp2 : hExprAsForall? wf with
          | none => simp only [hp2] at h; exact nomatch h
          | some p =>
            simp only [hp2] at h
            obtain ⟨hwfEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp2
            obtain ⟨hpTyW, hpBodyW⟩ := hsubW hwfW
            obtain ⟨hpTyC, hpBodyC⟩ := hsubC env hwfC
            rw [hsp'E, hwfEq] at hred
            have hcl1 : hAllBVarClosed [arg] = true := by simp only [hAllBVarClosed, hbb, Bool.and_true]
            have hsubs1 : ∀ s ∈ [arg], s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
              simp at hs; subst hs; exact ha
            cases hta : inferCached fuel ctx d arg c1 with
            | err => simp only [hta] at h; exact nomatch h
            | ok ta c2 =>
              simp only [hta] at h
              obtain ⟨htaW, htaC, hinfA, hc2⟩ := ih.infer d arg c1 ta c2 ha.1 ha.2 hc1 hta
              cases hde : defeqCached fuel ctx d true ta p.ty c2 with
              | err => simp only [hde] at h; exact nomatch h
              | ok okd c3 =>
                simp only [hde] at h
                obtain ⟨hc3, hdeS⟩ := defeqCached_sound hfa hwf hrc hnop htaW hpTyW htaC hpTyC hc2 hde
                cases okd with
                | false => exact nomatch h
                | true =>
                  have hfa' : Infer env .full d (.app f arg.toExpr)
                      (p.body.toExpr.instantiateList ([arg].map HExpr.toExpr) 0) := by
                    simp only [List.map_singleton, Expr.instantiateList_cons, Expr.instantiateList_nil]
                    exact .app hf hred hinfA (hdeS rfl)
                  exact ih.inferAppSpine d (.app f arg.toExpr) p.body [arg] rest c3 out c'
                    hpBodyW hpBodyC hsubs1 hrest hcl1 hfa' hc3 h
    · simp only [hbb, ↓reduceIte] at h; exact nomatch h

private theorem step_inferAppSpineArrCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : InferCachedSound env ctx fuel) :
    ∀ d f tySpine (argsRev : Array (HExpr md)) rem count c out c',
      tySpine.Wf → tySpine.toExpr.constsResolve env = true →
      rem + count ≤ argsRev.size →
      (∀ a ∈ argsRev.toList, a.Wf ∧ a.toExpr.constsResolve env = true ∧ a.toExpr.bvarBound = 0) →
      Infer env .full d f
        (tySpine.toExpr.instantiateList (((argsRev.toList.drop rem).take count).map HExpr.toExpr) 0) →
      c.Ok env → inferAppSpineArrCached (fuel + 1) ctx d tySpine argsRev rem count c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧
      Infer env .full d (Expr.mkAppN f ((argsRev.toList.take rem).reverse.map HExpr.toExpr)) out.toExpr ∧
      c'.Ok env := by
  intro d f tySpine argsRev rem count c out c' htyW htyC hbound hargs hf hc h
  unfold inferAppSpineArrCached at h
  have hargsW : ∀ a ∈ argsRev.toList, a.Wf := fun a ha => (hargs a ha).1
  have hargsCl : ∀ a ∈ argsRev.toList, a.toExpr.bvarBound = 0 := fun a ha => (hargs a ha).2.2
  have hsliceC : ∀ b k, ∀ x ∈ ((argsRev.toList.drop b).take k).map HExpr.toExpr,
      x.constsResolve env = true := by
    intro b k x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (hargs a (List.mem_of_mem_drop (List.mem_of_mem_take ha))).2.1
  cases rem with
  | zero =>
    obtain ⟨hvW, hvE, hc0⟩ := CheckCache.instArrRevRangeC_spec hc hbound htyW hargsW hargsCl 0
    have hvC : (c.instArrRevRangeC tySpine argsRev 0 count 0).val.toExpr.constsResolve env = true := by
      rw [hvE]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC (hsliceC 0 count)
    have hres : out = (c.instArrRevRangeC tySpine argsRev 0 count 0).val ∧
        c' = (c.instArrRevRangeC tySpine argsRev 0 count 0).cache := by cases h; exact ⟨rfl, rfl⟩
    rw [hres.1, hres.2]
    exact ⟨hvW, hvC, by simp only [List.take_zero, List.reverse_nil, List.map_nil, Expr.mkAppN,
      List.foldl_nil, hvE]; exact hf, hc0⟩
  | succ r =>
    have hr : r < argsRev.size := by omega
    have ha := hargs (argsRev.getD r HExpr.dummy) (mem_argsRev_getD argsRev hr)
    have hmkStep : Expr.mkAppN f ((argsRev.toList.take (r + 1)).reverse.map HExpr.toExpr) =
        Expr.mkAppN (.app f (argsRev.getD r HExpr.dummy).toExpr)
          ((argsRev.toList.take r).reverse.map HExpr.toExpr) := by
      rw [list_take_succ_reverse argsRev hr]; rfl
    rw [hmkStep]
    cases hp : hExprAsForall? tySpine with
    | some p =>
      simp only [hp] at h
      obtain ⟨htyEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW htyW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env htyC
      rw [htyEq, Expr.instantiateList] at hf
      have hfin : ∀ c0, c0.Ok env →
          Infer env .full d (.app f (argsRev.getD r HExpr.dummy).toExpr)
            (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) →
          (if Nat.beq r 0 then
            let ⟨v, c1⟩ := c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0
            CacheRes.ok v c1
          else inferAppSpineArrCached fuel ctx d p.body argsRev r (count + 1) c0) = .ok out c' →
          out.Wf ∧ out.toExpr.constsResolve env = true ∧
          Infer env .full d (Expr.mkAppN (.app f (argsRev.getD r HExpr.dummy).toExpr)
            ((argsRev.toList.take r).reverse.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
        intro c0 hc0 hfa' hk
        by_cases hr0 : Nat.beq r 0 = true
        · rw [ite_eq_left hr0] at hk
          have hreq : r = 0 := Nat.eq_of_beq_eq_true hr0
          subst hreq
          obtain ⟨hvW, hvE, hc1⟩ := CheckCache.instArrRevRangeC_spec hc0 (base := 0) (count := count + 1)
            (by omega) hpBodyW hargsW hargsCl 0
          have hvC : (c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0).val.toExpr.constsResolve env = true := by
            rw [hvE]; exact constsResolve_instantiateList _ p.body.toExpr 0 hpBodyC (hsliceC 0 (count + 1))
          have hres : out = (c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0).val ∧
              c' = (c0.instArrRevRangeC p.body argsRev 0 (count + 1) 0).cache := by cases hk; exact ⟨rfl, rfl⟩
          rw [hres.1, hres.2]
          exact ⟨hvW, hvC, by simp only [List.take_zero, List.reverse_nil, List.map_nil,
            Expr.mkAppN, List.foldl_nil, hvE]; exact hfa', hc1⟩
        · rw [ite_eq_right hr0] at hk
          exact ih.inferAppSpineArr d _ p.body argsRev r (count + 1) c0 out c'
            hpBodyW hpBodyC (by omega) hargs hfa' hc0 hk
      cases hta : inferCached fuel ctx d (argsRev.getD r HExpr.dummy) c with
      | err => simp only [hta] at h; exact nomatch h
      | ok ta c1 =>
        simp only [hta] at h
        obtain ⟨htaW, htaC, hinfA, hc1⟩ := ih.infer d _ c ta c1 ha.1 ha.2.1 hc hta
        by_cases heqi : hEqInstArrRevRange ta p.ty argsRev (r + 1) count 0 = true
        · rw [ite_eq_left heqi] at h
          have hdeT : DefEq env d ta.toExpr
              (p.ty.toExpr.instantiateList (((argsRev.toList.drop (r + 1)).take count).map HExpr.toExpr) 0) := by
            rw [hEqInstArrRevRange_sound hbound hargsCl hpTyW heqi]; exact .refl
          have hfa' : Infer env .full d (.app f (argsRev.getD r HExpr.dummy).toExpr)
              (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) := by
            rw [list_drop_take_cons argsRev hr, List.map_cons, Expr.instantiateList_cons]
            exact .app hf .refl hinfA hdeT
          exact hfin c1 hc1 hfa' h
        · rw [ite_eq_right heqi] at h
          obtain ⟨hptyW, hptyE, hc1a⟩ := CheckCache.instArrRevRangeC_spec hc1 hbound hpTyW hargsW hargsCl 0
          have hptyC : (c1.instArrRevRangeC p.ty argsRev (r + 1) count 0).val.toExpr.constsResolve env = true := by
            rw [hptyE]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC (hsliceC (r + 1) count)
          cases hde : defeqCached fuel ctx d true ta
              (c1.instArrRevRangeC p.ty argsRev (r + 1) count 0).val
              (c1.instArrRevRangeC p.ty argsRev (r + 1) count 0).cache with
          | err => simp only [hde] at h; exact nomatch h
          | ok okd c2 =>
            simp only [hde] at h
            obtain ⟨hc2, hdeS⟩ := defeqCached_sound hfa hwf hrc hnop htaW hptyW htaC hptyC hc1a hde
            cases okd with
            | false => exact nomatch h
            | true =>
              have hdeT := hdeS rfl; rw [hptyE] at hdeT
              have hfa' : Infer env .full d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                  (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take (count + 1)).map HExpr.toExpr) 0) := by
                rw [list_drop_take_cons argsRev hr, List.map_cons, Expr.instantiateList_cons]
                exact .app hf .refl hinfA hdeT
              exact hfin c2 hc2 hfa' h
    | none =>
      simp only [hp] at h
      obtain ⟨hsp'W, hsp'E, hc0⟩ := CheckCache.instArrRevRangeC_spec hc hbound htyW hargsW hargsCl 0
      have hsp'C : (c.instArrRevRangeC tySpine argsRev (r + 1) count 0).val.toExpr.constsResolve env = true := by
        rw [hsp'E]; exact constsResolve_instantiateList _ tySpine.toExpr 0 htyC (hsliceC (r + 1) count)
      cases hwf1 : whnfCached fuel ctx d (c.instArrRevRangeC tySpine argsRev (r + 1) count 0).val
          (c.instArrRevRangeC tySpine argsRev (r + 1) count 0).cache with
      | err => simp only [hwf1] at h; exact nomatch h
      | ok wf c1 =>
        simp only [hwf1] at h
        obtain ⟨hwfW, hwfC, _, hred, hc1⟩ := whnfCached_sound hfa hwf hrc hnop hsp'W hsp'C hc0 hwf1
        cases hp2 : hExprAsForall? wf with
        | none => simp only [hp2] at h; exact nomatch h
        | some p =>
          simp only [hp2] at h
          obtain ⟨hwfEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp2
          obtain ⟨hpTyW, hpBodyW⟩ := hsubW hwfW
          obtain ⟨hpTyC, hpBodyC⟩ := hsubC env hwfC
          rw [hsp'E, hwfEq] at hred
          have hfin1 : ∀ cFin, cFin.Ok env →
              Infer env .full d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                (p.body.toExpr.instantiate1 (argsRev.getD r HExpr.dummy).toExpr 0) →
              (if Nat.beq r 0 then
                let ⟨v, c1⟩ := cFin.inst1C p.body (argsRev.getD r HExpr.dummy) 0
                CacheRes.ok v c1
              else inferAppSpineArrCached fuel ctx d p.body argsRev r 1 cFin) = .ok out c' →
              out.Wf ∧ out.toExpr.constsResolve env = true ∧
              Infer env .full d (Expr.mkAppN (.app f (argsRev.getD r HExpr.dummy).toExpr)
                ((argsRev.toList.take r).reverse.map HExpr.toExpr)) out.toExpr ∧ c'.Ok env := by
            intro cFin hcFin hfa' hk
            by_cases hr0 : Nat.beq r 0 = true
            · rw [ite_eq_left hr0] at hk
              have hreq : r = 0 := Nat.eq_of_beq_eq_true hr0
              subst hreq
              obtain ⟨hvW, hvE, hcEnd⟩ := CheckCache.inst1C_spec hcFin hpBodyW ha.1 0
              have hvC : (cFin.inst1C p.body (argsRev.getD 0 HExpr.dummy) 0).val.toExpr.constsResolve env = true := by
                rw [hvE]
                have h1 := constsResolve_instantiateList [(argsRev.getD 0 HExpr.dummy).toExpr] p.body.toExpr 0 hpBodyC
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ha.2.1)
                simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
              have hres : out = (cFin.inst1C p.body (argsRev.getD 0 HExpr.dummy) 0).val ∧
                  c' = (cFin.inst1C p.body (argsRev.getD 0 HExpr.dummy) 0).cache := by cases hk; exact ⟨rfl, rfl⟩
              rw [hres.1, hres.2]
              exact ⟨hvW, hvC, by simp only [List.take_zero, List.reverse_nil, List.map_nil,
                Expr.mkAppN, List.foldl_nil, hvE]; exact hfa', hcEnd⟩
            · rw [ite_eq_right hr0] at hk
              have hfa1 : Infer env .full d (.app f (argsRev.getD r HExpr.dummy).toExpr)
                  (p.body.toExpr.instantiateList (((argsRev.toList.drop r).take 1).map HExpr.toExpr) 0) := by
                rw [list_drop_take_one argsRev hr, List.map_singleton, Expr.instantiateList_cons,
                  Expr.instantiateList_nil]
                exact hfa'
              exact ih.inferAppSpineArr d _ p.body argsRev r 1 cFin out c'
                hpBodyW hpBodyC (by omega) hargs hfa1 hcFin hk
          cases hta : inferCached fuel ctx d (argsRev.getD r HExpr.dummy) c1 with
          | err => simp only [hta] at h; exact nomatch h
          | ok ta c2 =>
            simp only [hta] at h
            obtain ⟨htaW, htaC, hinfA, hc2⟩ := ih.infer d _ c1 ta c2 ha.1 ha.2.1 hc1 hta
            by_cases heq : hexprEqFO ta p.ty = true
            · rw [ite_eq_left heq] at h
              have hdeT : DefEq env d ta.toExpr p.ty.toExpr := by rw [hexprEqFO_toExpr heq]; exact .refl
              exact hfin1 c2 hc2 (.app hf hred hinfA hdeT) h
            · rw [ite_eq_right heq] at h
              cases hde : defeqCached fuel ctx d true ta p.ty c2 with
              | err => simp only [hde] at h; exact nomatch h
              | ok okd c3 =>
                simp only [hde] at h
                obtain ⟨hc3, hdeS⟩ := defeqCached_sound hfa hwf hrc hnop htaW hpTyW htaC hpTyC hc2 hde
                cases okd with
                | false => exact nomatch h
                | true => exact hfin1 c3 hc3 (.app hf hred hinfA (hdeS rfl)) h

private theorem step_inferForallTeleCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : InferCachedSound env ctx fuel) :
    ∀ d e fvsRev c u pw c',
      e.Wf → e.toExpr.constsResolve env = true →
      (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      hAllBVarClosed fvsRev = true → c.Ok env →
      inferForallTeleCached (fuel + 1) ctx d e fvsRev c = .ok u pw c' →
      c'.Ok env ∧ pw = Level.zeronessOf u ∧
      ∃ sb, Infer env .full d (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) sb ∧
        Red env d sb (.sort u) := by
  intro d e fvsRev c u pw c' heW heC hfvs hcl hc h
  unfold inferForallTeleCached at h
  have hSC := StoreClosed.of_envWF hwf
  have hfvsW : ∀ s ∈ fvsRev, s.Wf := fun s hs => (hfvs s hs).1
  have hcl0 : ∀ s ∈ fvsRev, s.toExpr.bvarBound = 0 := (hAllBVarClosed_iff hfvsW).mp hcl
  have hfvsC : ∀ x ∈ fvsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs s hs).2
  have hhitCheck :
      (∀ v, (if !hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 && Nat.ble e.fvarBound d then
          match c.inferC.get? e with
          | some (.sort _ _ v) => some v
          | _ => none
        else none) = some v →
        ∃ sb, Infer env .full d (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) sb ∧
          Red env d sb (.sort v)) := by
    intro v hget
    by_cases hcond : (!hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 && Nat.ble e.fvarBound d) = true
    · simp only [hcond, ↓reduceIte] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.2
      have hfvLe : fvarBoundDeep e.toExpr ≤ d := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcond.2
      have hinstEq : e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0 = e.toExpr :=
        instantiateList_of_bvarBound_zero _ 0 hbb0
      cases h1 : c.inferC.get? e with
      | none => simp only [h1] at hget; exact nomatch hget
      | some r1 =>
        simp only [h1] at hget
        cases r1 with
        | sort _ _ v1 =>
          obtain rfl := Option.some.inj hget
          have hinfE := (ExprCache.get?_sound hc.inferOk heW h1).2.1
          exact ⟨.sort v1, by rw [hinstEq]; exact Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) (Nat.zero_le _) hinfE, .refl⟩
        | bvar _ _ _ | fvar _ _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
        | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch hget
    · simp only [hcond, ↓reduceIte] at hget; exact nomatch hget
  rcases match_optLvl_eq h with ⟨v, hch, h⟩ | ⟨_, h⟩
  · cases h
    exact ⟨hc, rfl, hhitCheck u hch⟩
  · cases hp : hExprAsForall? e with
    | some p =>
      simp only [hp] at h
      obtain ⟨heEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW heW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env heC
      obtain ⟨hty'W, hty'E, hc0⟩ := CheckCache.instListClosedC_spec hc hpTyW hfvsW hcl0 0
      have hty'C : (c.instListClosedC p.ty fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [hty'E]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hfvsC
      cases hsty : inferCached fuel ctx d (c.instListClosedC p.ty fvsRev 0).val (c.instListClosedC p.ty fvsRev 0).cache with
      | err => simp only [hsty] at h; exact nomatch h
      | ok sty c1 =>
        simp only [hsty] at h
        obtain ⟨hstyW, hstyC, hinfTy, hc1⟩ := ih.infer d _ _ sty c1 hty'W hty'C hc0 hsty
        cases hwty : whnfCached fuel ctx d sty c1 with
        | err => simp only [hwty] at h; exact nomatch h
        | ok wty c2 =>
          simp only [hwty] at h
          obtain ⟨_, _, _, hredTy, hc2⟩ := whnfCached_sound hfa hwf hrc hnop hstyW hstyC hc1 hwty
          cases hsu : hExprAsSort? wty with
          | none => simp only [hsu] at h; exact nomatch h
          | some u₀ =>
            simp only [hsu] at h
            have hwtyEq := hExprAsSort?_eq_some hsu
            obtain ⟨hfvEq, hc2a⟩ := CheckCache.internFVarC_spec hc2 d hty'W
            have hfvW : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.Wf := by
              rw [hfvEq]; exact .fvar d hty'W
            have hfvE : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.toExpr =
                .fvar d (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
              rw [hfvEq, HExpr.toExpr_mkFVar, hty'E]
            have hfvC : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.toExpr.constsResolve env = true := by
              rw [hfvE]; exact hty'E ▸ hty'C
            have hfvs' : ∀ s ∈ (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val :: fvsRev,
                s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hm; exact ⟨hfvW, hfvC⟩; exact hfvs s hm
            have hcl' : hAllBVarClosed ((c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val :: fvsRev) = true := by
              have hbb0 : (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val.bvarBound = 0 := by
                rw [hfvW.bvarBound_eq, hfvE]; rfl
              simp only [hAllBVarClosed, hbb0, Nat.beq_refl, Bool.true_and, hcl]
            cases hrec : inferForallTeleCached fuel ctx (d + 1) p.body
                ((c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).val :: fvsRev)
                (c2.internFVarC d (c.instListClosedC p.ty fvsRev 0).val).cache with
            | err => simp only [hrec] at h; exact nomatch h
            | ok v pv c3 =>
              simp only [hrec] at h
              obtain ⟨hc3, hpvEq, sb, hinfSb, hredSb⟩ :=
                ih.inferForallTele (d + 1) p.body _ _ v pv c3 hpBodyW hpBodyC hfvs' hcl' hc2a hrec
              by_cases hpw : pwEqFO pv p.bmeta.pw = true
              · simp only [hpw, ↓reduceIte] at h; cases h
                have hpvB : Level.zeronessOf v = p.bmeta.pw := by
                  rw [← hpvEq]; exact beq_iff_eq.mp (pwEqFO_eq pw p.bmeta.pw ▸ hpw)
                refine ⟨hc3, ?_, .sort (.imax u₀ v), ?_, .refl⟩
                · rw [hpvEq]; rfl
                · rw [hty'E] at hinfTy; rw [hwtyEq] at hredTy
                  simp only [List.map_cons, hfvE, Expr.instantiateList_cons] at hinfSb
                  rw [heEq, Expr.instantiateList]
                  exact .forallE hinfTy hredTy hinfSb hredSb hpvB
              · simp only [hpw, ↓reduceIte] at h; exact nomatch h
    | none =>
      simp only [hp] at h
      obtain ⟨he'W, he'E, hc0⟩ := CheckCache.instListClosedC_spec hc heW hfvsW hcl0 0
      have he'C : (c.instListClosedC e fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [he'E]; exact constsResolve_instantiateList _ e.toExpr 0 heC hfvsC
      cases hsb : inferCached fuel ctx d (c.instListClosedC e fvsRev 0).val (c.instListClosedC e fvsRev 0).cache with
      | err => simp only [hsb] at h; exact nomatch h
      | ok sb c1 =>
        simp only [hsb] at h
        obtain ⟨hsbW, hsbC, hinfSb, hc1⟩ := ih.infer d _ _ sb c1 he'W he'C hc0 hsb
        cases hwb : whnfCached fuel ctx d sb c1 with
        | err => simp only [hwb] at h; exact nomatch h
        | ok wb c2 =>
          simp only [hwb] at h
          obtain ⟨_, _, _, hredSb, hc2⟩ := whnfCached_sound hfa hwf hrc hnop hsbW hsbC hc1 hwb
          cases hsv : hExprAsSort? wb with
          | none => simp only [hsv] at h; exact nomatch h
          | some v =>
            simp only [hsv] at h; cases h
            have hwbEq := hExprAsSort?_eq_some hsv
            rw [he'E] at hinfSb; rw [hwbEq] at hredSb
            exact ⟨hc2, rfl, sb.toExpr, hinfSb, hredSb⟩

private theorem step_inferLamTeleCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : InferCachedSound env ctx fuel) :
    ∀ baseDepth k e fvsRev c res c',
      e.Wf → e.toExpr.constsResolve env = true →
      (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true) →
      fvsRev.length = k →
      IsFvarChain baseDepth (fvsRev.map HExpr.toExpr) →
      e.toExpr.fvarRange ≤ baseDepth → e.toExpr.bvarBound ≤ k →
      c.Ok env → inferLamTeleCached (fuel + 1) ctx baseDepth k e fvsRev c = .ok res c' →
      res.Wf ∧ res.toExpr.constsResolve env = true ∧ c'.Ok env ∧
      ∃ rawTy, Infer env .full (baseDepth + k)
        (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) rawTy ∧
        res.toExpr = rawTy.abstractRange baseDepth k 0 := by
  intro baseDepth k e fvsRev c res c' heW heC hfvs hlen hchain hfv hbb hc h
  unfold inferLamTeleCached at h
  have hSC := StoreClosed.of_envWF hwf
  have hfvsW : ∀ s ∈ fvsRev, s.Wf := fun s hs => (hfvs s hs).1
  have hfvsC : ∀ x ∈ fvsRev.map HExpr.toExpr, x.constsResolve env = true := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs s hs).2
  have hcl0 : ∀ s ∈ fvsRev, s.toExpr.bvarBound = 0 := by
    have hall := hchain.allBVarClosed
    have hgo : ∀ (xs : List (HExpr md)), allBVarClosedFO (xs.map HExpr.toExpr) = true →
        ∀ s ∈ xs, s.toExpr.bvarBound = 0 := by
      intro xs hall0; induction xs with
      | nil => intro _ hm; exact nomatch hm
      | cons x xs ihx =>
        simp only [List.map_cons, allBVarClosedFO, Bool.and_eq_true] at hall0
        intro s hs; rcases List.mem_cons.mp hs with rfl | hm
        · rw [← bvarBoundFO_eq]; exact Nat.eq_of_beq_eq_true hall0.1
        · exact ihx hall0.2 s hm
    exact hgo fvsRev hall
  have hhitCheck :
      ∀ hit, (if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 &&
          Nat.ble e.fvarBound baseDepth then
        c.inferC.get? e
      else none) = some hit →
      hit.Wf ∧ hit.toExpr.constsResolve env = true ∧
      ∃ rawTy, Infer env .full (baseDepth + k)
        (e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) rawTy ∧
        hit.toExpr = rawTy.abstractRange baseDepth k 0 := by
    intro hit hget
    by_cases hcond : (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq e.bvarBound 0 &&
        Nat.ble e.fvarBound baseDepth) = true
    · simp only [hcond, ↓reduceIte] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.2
      have hfvLe : fvarBoundDeep e.toExpr ≤ baseDepth := heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcond.2
      have hinstEq : e.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0 = e.toExpr :=
        instantiateList_of_bvarBound_zero _ 0 hbb0
      obtain ⟨hitW, hinf0, hhitFv, hitC⟩ := ExprCache.get?_sound hc.inferOk heW hget
      have hhitBase : fvarBoundDeep hit.toExpr ≤ baseDepth := Nat.le_trans hhitFv hfvLe
      have hinfLift : Infer env .full (baseDepth + k) e.toExpr hit.toExpr :=
        Infer.lift_fvarBound hSC (Nat.le_trans hfvLe (Nat.le_add_right baseDepth k)) (Nat.le_refl _) hhitFv hinf0
      refine ⟨hitW, hitC, hit.toExpr, by rw [hinstEq]; exact hinfLift,
        (abstractRange_eq_self_of_fvarBoundDeep_le hit.toExpr 0 hhitBase).symm⟩
    · simp only [hcond, ↓reduceIte] at hget; exact nomatch hget
  rcases match_optExpr_eq h with ⟨hit, hch, h⟩ | ⟨_, h⟩
  · cases h
    obtain ⟨hitW, hitC, hraw⟩ := hhitCheck res hch
    exact ⟨hitW, hitC, hc, hraw⟩
  · cases hlam : hExprAsLam? e with
    | none => simp only [hlam] at h; exact nomatch h
    | some p =>
      simp only [hlam] at h
      obtain ⟨heEq, hsubW, hsubC⟩ := hExprAsLam?_eq_some hlam
      obtain ⟨hpTyW, hpBodyW⟩ := hsubW heW
      obtain ⟨hpTyC, hpBodyC⟩ := hsubC env heC
      rw [heEq] at hfv hbb
      simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
      obtain ⟨hty'W, hty'E, hc0⟩ := CheckCache.instListClosedC_spec hc hpTyW hfvsW hcl0 0
      have hty'C : (c.instListClosedC p.ty fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [hty'E]; exact constsResolve_instantiateList _ p.ty.toExpr 0 hpTyC hfvsC
      cases hsty : inferCached fuel ctx (baseDepth + k) (c.instListClosedC p.ty fvsRev 0).val
          (c.instListClosedC p.ty fvsRev 0).cache with
      | err => simp only [hsty] at h; exact nomatch h
      | ok sty c1 =>
        simp only [hsty] at h
        obtain ⟨hstyW, hstyC, hinfTy, hc1⟩ := ih.infer (baseDepth + k) _ _ sty c1 hty'W hty'C hc0 hsty
        cases hwty : whnfCached fuel ctx (baseDepth + k) sty c1 with
        | err => simp only [hwty] at h; exact nomatch h
        | ok wty c2 =>
          simp only [hwty] at h
          obtain ⟨_, _, _, hredTy, hc2⟩ := whnfCached_sound hfa hwf hrc hnop hstyW hstyC hc1 hwty
          cases hsu : hExprAsSort? wty with
          | none => simp only [hsu] at h; exact nomatch h
          | some u₀ =>
            simp only [hsu] at h
            have hwtyEq := hExprAsSort?_eq_some hsu
            rw [hty'E] at hinfTy; rw [hwtyEq] at hredTy
            obtain ⟨hfvEq, hc20⟩ := CheckCache.internFVarC_spec hc2 (baseDepth + k) hty'W
            have hfvW : (c2.internFVarC (baseDepth + k) (c.instListClosedC p.ty fvsRev 0).val).val.Wf := by
              rw [hfvEq]; exact .fvar (baseDepth + k) hty'W
            have hfvE : (c2.internFVarC (baseDepth + k) (c.instListClosedC p.ty fvsRev 0).val).val.toExpr =
                .fvar (baseDepth + k) (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
              rw [hfvEq, HExpr.toExpr_mkFVar, hty'E]
            have hfvC : (c2.internFVarC (baseDepth + k) (c.instListClosedC p.ty fvsRev 0).val).val.toExpr.constsResolve env = true := by
              rw [hfvE]; exact hty'E ▸ hty'C
            let fv := (c2.internFVarC (baseDepth + k) (c.instListClosedC p.ty fvsRev 0).val).val
            let c20 := (c2.internFVarC (baseDepth + k) (c.instListClosedC p.ty fvsRev 0).val).cache
            have hlen' : (fv :: fvsRev).length = k + 1 := by simp [hlen]
            have hchain' : IsFvarChain baseDepth ((fv :: fvsRev).map HExpr.toExpr) := by
              simp only [fv, List.map_cons, hfvE]
              exact ⟨⟨_, by rw [List.length_map, hlen]⟩, hchain⟩
            have hfvs' : ∀ s ∈ fv :: fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hm; exact ⟨hfvW, hfvC⟩; exact hfvs s hm
            have hdom : (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0).abstractRange baseDepth k 0 = p.ty.toExpr := by
              have hlm : (fvsRev.map HExpr.toExpr).length = k := by rw [List.length_map, hlen]
              rw [← hlm]
              exact abstractRange_instantiateList_fvarChain hchain p.ty.toExpr 0 hfv.1 (by omega)
            cases hlpw : hLamPw p.body with
            | some pwI =>
              simp only [hlpw] at h
              rw [hLamPw_eq] at hlpw
              have hlpw' : (p.body.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 1).lamPw = some pwI :=
                (lamPw_instantiateList_fvarChain hchain p.body.toExpr 1).trans hlpw
              by_cases hpw : pwEqFO p.bmeta.pw pwI = true
              · simp only [hpw, ↓reduceIte] at h
                cases hrec : inferLamTeleCached fuel ctx baseDepth (k + 1) p.body (fv :: fvsRev) c20 with
                | err => simp only [fv, c20] at hrec; simp only [hrec] at h; exact nomatch h
                | ok resBody c3 =>
                  have hrec' := hrec; simp only [fv, c20] at hrec'; simp only [hrec'] at h
                  obtain ⟨hrbW, hrbC, hc3, bt, hbt, hrbEq⟩ :=
                    ih.inferLamTele baseDepth (k + 1) p.body (fv :: fvsRev) c20 resBody c3
                      hpBodyW hpBodyC hfvs' hlen' hchain' hfv.2 (by omega) hc20 hrec
                  obtain ⟨hresEq, hc4⟩ := CheckCache.internForallEC_spec hc3 p.bmeta hpTyW hrbW
                  cases h
                  refine ⟨by rw [hresEq]; exact .forallE p.bmeta hpTyW hrbW, ?_, hc4, ?_⟩
                  · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hpTyC, hrbC, Bool.and_self]
                  · simp only [fv, List.map_cons, hfvE, Expr.instantiateList_cons] at hbt
                    rw [← Nat.add_assoc] at hbt
                    refine ⟨.forallE (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
                      (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                    · rw [heEq, Expr.instantiateList]
                      exact .lam (btt := .bvar 0) (v := .zero)
                        (fun _ => hinfTy) (fun _ => hredTy) hbt
                        (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact beq_iff_eq.mp (pwEqFO_eq p.bmeta.pw pwI ▸ hpw))
                        (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                        (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                        (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                    · rw [hresEq, HExpr.toExpr_mkForallE]
                      simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0, ← hrbEq]
              · simp only [hpw, ↓reduceIte] at h; exact nomatch h
            | none =>
              simp only [hlpw] at h
              rw [hLamPw_eq] at hlpw
              have hlpw' : (p.body.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 1).lamPw = none :=
                (lamPw_instantiateList_fvarChain hchain p.body.toExpr 1).trans hlpw
              have hcl0' : ∀ s ∈ fv :: fvsRev, s.toExpr.bvarBound = 0 := fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hm
                · rw [hfvE]; rfl
                · exact hcl0 s hm
              obtain ⟨hboW, hboE, hc2a⟩ := CheckCache.instListClosedC_spec hc20 hpBodyW (fun s hs => (hfvs' s hs).1) hcl0' 0
              have hboC : (c20.instListClosedC p.body (fv :: fvsRev) 0).val.toExpr.constsResolve env = true := by
                rw [hboE]
                exact constsResolve_instantiateList _ p.body.toExpr 0 hpBodyC (fun x hx => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hfvs' s hs).2)
              cases hbt0 : inferCached fuel ctx (baseDepth + k + 1) (c20.instListClosedC p.body (fv :: fvsRev) 0).val
                  (c20.instListClosedC p.body (fv :: fvsRev) 0).cache with
              | err => simp only [fv, c20] at hbt0; simp only [hbt0] at h; exact nomatch h
              | ok bt c3 =>
                have hbt0' := hbt0; simp only [fv, c20] at hbt0'; simp only [hbt0'] at h
                obtain ⟨hbtW, hbtC, hinfBt, hc3⟩ := ih.infer (baseDepth + k + 1) _ _ bt c3 hboW hboC hc2a hbt0
                simp only [fv, hboE, List.map_cons, hfvE, Expr.instantiateList_cons] at hinfBt
                cases hts : hTypeSortPW ctx bt with
                | some pw =>
                  simp only [hts] at h
                  have htsE := hTypeSortPW_sound hfa hbtC hts
                  by_cases hpw : pwEqFO pw p.bmeta.pw = true
                  · simp only [hpw, ↓reduceIte] at h
                    have hpwEq : pw = p.bmeta.pw := beq_iff_eq.mp (pwEqFO_eq pw p.bmeta.pw ▸ hpw)
                    subst hpwEq
                    obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstractRangeC_spec hc3 hbtW baseDepth (k + 1) 0
                    obtain ⟨hresEq, hc5⟩ := CheckCache.internForallEC_spec hc4 p.bmeta hpTyW habsW
                    cases h
                    have habsC : (c3.abstractRangeC bt baseDepth (k + 1) 0).val.toExpr.constsResolve env = true := by
                      rw [habsE]; exact constsResolve_abstractRange baseDepth (k + 1) bt.toExpr 0 hbtC
                    refine ⟨by rw [hresEq]; exact .forallE p.bmeta hpTyW habsW, ?_, hc5, ?_⟩
                    · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hpTyC, habsC, Bool.and_self]
                    · refine ⟨.forallE (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
                        (bt.toExpr.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                      · rw [heEq, Expr.instantiateList]
                        exact .lamPW (fun _ => hinfTy) (fun _ => hredTy) hinfBt hlpw' htsE
                      · rw [hresEq, HExpr.toExpr_mkForallE, habsE]
                        simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt.toExpr baseDepth k 0]
                  · simp only [hpw, ↓reduceIte] at h; exact nomatch h
                | none =>
                  simp only [hts] at h
                  cases hbtt : inferIOCached fuel ctx (baseDepth + k + 1) bt c3 with
                  | err => simp only [hbtt] at h; exact nomatch h
                  | ok btt c4 =>
                    simp only [hbtt] at h
                    obtain ⟨hbttW, hbttC, hinfBtt, hc4⟩ := inferIOCached_sound hfa hwf hrc hnop hbtW hbtC hc3 hbtt
                    cases hwb : whnfCached fuel ctx (baseDepth + k + 1) btt c4 with
                    | err => simp only [hwb] at h; exact nomatch h
                    | ok wb c5 =>
                      simp only [hwb] at h
                      obtain ⟨_, _, _, hredWb, hc5⟩ := whnfCached_sound hfa hwf hrc hnop hbttW hbttC hc4 hwb
                      cases hsv : hExprAsSort? wb with
                      | none => simp only [hsv] at h; exact nomatch h
                      | some vb =>
                        simp only [hsv] at h
                        have hwbEq := hExprAsSort?_eq_some hsv
                        by_cases hpw : pwEqFO (Level.zeronessOf vb) p.bmeta.pw = true
                        · simp only [hpw, ↓reduceIte] at h
                          have hpwEq : Level.zeronessOf vb = p.bmeta.pw :=
                            beq_iff_eq.mp (pwEqFO_eq (Level.zeronessOf vb) p.bmeta.pw ▸ hpw)
                          obtain ⟨habsW, habsE, hc6⟩ := CheckCache.abstractRangeC_spec hc5 hbtW baseDepth (k + 1) 0
                          obtain ⟨hresEq, hc7⟩ := CheckCache.internForallEC_spec hc6 p.bmeta hpTyW habsW
                          cases h
                          have habsC : (c5.abstractRangeC bt baseDepth (k + 1) 0).val.toExpr.constsResolve env = true := by
                            rw [habsE]; exact constsResolve_abstractRange baseDepth (k + 1) bt.toExpr 0 hbtC
                          refine ⟨by rw [hresEq]; exact .forallE p.bmeta hpTyW habsW, ?_, hc7, ?_⟩
                          · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hpTyC, habsC, Bool.and_self]
                          · refine ⟨.forallE (p.ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
                              (bt.toExpr.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                            · rw [heEq, Expr.instantiateList]; rw [hwbEq] at hredWb
                              exact .lam (fun _ => hinfTy) (fun _ => hredTy) hinfBt
                                (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                                (fun _ => hinfBtt) (fun _ => hredWb) (fun _ => hpwEq)
                            · rw [hresEq, HExpr.toExpr_mkForallE, habsE]
                              simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt.toExpr baseDepth k 0]
                        · simp only [hpw, ↓reduceIte] at h; exact nomatch h

private theorem step_inferStepCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : InferCachedSound env ctx fuel) :
    ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      inferStepCached (fuel + 1) ctx d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .full d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro d e c out c' heW heC hc h
  unfold inferStepCached at h
  cases e with
  | forallE _ _ ty body mb =>
    obtain ⟨htyW, hbdW⟩ := heW.inv_forallE
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases hsty : inferCached fuel ctx d ty c with
    | err => simp only [hsty] at h; exact nomatch h
    | ok sty c1 =>
      simp only [hsty] at h
      obtain ⟨hstyW, hstyC, hinfTy, hc1⟩ := ih.infer d ty c sty c1 htyW heC.1 hc hsty
      cases hwty : whnfCached fuel ctx d sty c1 with
      | err => simp only [hwty] at h; exact nomatch h
      | ok wty c2 =>
        simp only [hwty] at h
        obtain ⟨_, _, _, hredTy, hc2⟩ := whnfCached_sound hfa hwf hrc hnop hstyW hstyC hc1 hwty
        cases hsu : hExprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hwtyEq := hExprAsSort?_eq_some hsu
          obtain ⟨hfvEq, hc2a⟩ := CheckCache.internFVarC_spec hc2 d htyW
          have hfvW : (c2.internFVarC d ty).val.Wf := by rw [hfvEq]; exact .fvar d htyW
          have hfvE : (c2.internFVarC d ty).val.toExpr = .fvar d ty.toExpr := by
            rw [hfvEq, HExpr.toExpr_mkFVar]
          have hfvC : (c2.internFVarC d ty).val.toExpr.constsResolve env = true := by
            rw [hfvE]; exact heC.1
          have hfvs : ∀ s ∈ [(c2.internFVarC d ty).val], s.Wf ∧ s.toExpr.constsResolve env = true := by
            intro s hs; simp at hs; subst hs; exact ⟨hfvW, hfvC⟩
          have hcl1 : hAllBVarClosed [(c2.internFVarC d ty).val] = true := by
            have hbb0 : (c2.internFVarC d ty).val.bvarBound = 0 := by rw [hfvW.bvarBound_eq, hfvE]; rfl
            simp only [hAllBVarClosed, hbb0, Nat.beq_refl, Bool.and_true]
          cases hft : inferForallTeleCached fuel ctx (d + 1) body [(c2.internFVarC d ty).val]
              (c2.internFVarC d ty).cache with
          | err => simp only [hft] at h; exact nomatch h
          | ok v pv c3 =>
            simp only [hft] at h
            obtain ⟨hc3, hpvEq, sb, hinfSb, hredSb⟩ :=
              ih.inferForallTele (d + 1) body _ _ v pv c3 hbdW heC.2 hfvs hcl1 hc2a hft
            by_cases hpw : pwEqFO pv mb.pw = true
            · simp only [hpw, ↓reduceIte] at h; cases h
              have hpvB : Level.zeronessOf v = mb.pw := by
                rw [← hpvEq]; exact beq_iff_eq.mp (pwEqFO_eq pv mb.pw ▸ hpw)
              refine ⟨.sort _, ?_, ?_, hc3⟩
              · rw [HExpr.toExpr_mkSort]; rfl
              · rw [HExpr.toExpr_mkSort]; rw [hwtyEq] at hredTy
                simp only [List.map_singleton, hfvE, Expr.instantiateList_cons, Expr.instantiateList_nil] at hinfSb
                exact .forallE hinfTy hredTy hinfSb hredSb hpvB
            · simp only [hpw, ↓reduceIte] at h; exact nomatch h
  | lam hh mm ty body mb =>
    obtain ⟨htyW, hbdW⟩ := heW.inv_lam
    have heC0 := heC
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    by_cases htele : (Nat.beq (HExpr.bvarBound (.lam hh mm ty body mb)) 0 &&
        Nat.ble (HExpr.fvarBound (.lam hh mm ty body mb)) d) = true
    · simp only [htele, ↓reduceIte] at h
      obtain ⟨hbb, hfv⟩ := (Bool.and_eq_true ..).mp htele
      have hbb0 : (HExpr.lam hh mm ty body mb).toExpr.bvarBound ≤ 0 := by
        rw [← heW.bvarBound_eq, Nat.eq_of_beq_eq_true hbb]; exact Nat.le_refl 0
      have hfvLe : (HExpr.lam hh mm ty body mb).toExpr.fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep _) (heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hfv)
      obtain ⟨hoW, hoC, hc', rawTy, hinfR, hresEq⟩ :=
        ih.inferLamTele d 0 (.lam hh mm ty body mb) [] c out c' heW heC0
          (fun _ hx => nomatch hx) rfl trivial hfvLe hbb0 hc h
      refine ⟨hoW, hoC, ?_, hc'⟩
      rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero] at hinfR
      rw [abstractRange_zero] at hresEq
      rwa [hresEq]
    · simp only [htele, ↓reduceIte] at h
      cases hsty : inferCached fuel ctx d ty c with
      | err => simp only [hsty] at h; exact nomatch h
      | ok sty c1 =>
        simp only [hsty] at h
        obtain ⟨hstyW, hstyC, hinfTy, hc1⟩ := ih.infer d ty c sty c1 htyW heC.1 hc hsty
        cases hwty : whnfCached fuel ctx d sty c1 with
        | err => simp only [hwty] at h; exact nomatch h
        | ok wty c2 =>
          simp only [hwty] at h
          obtain ⟨_, _, _, hredTy, hc2⟩ := whnfCached_sound hfa hwf hrc hnop hstyW hstyC hc1 hwty
          cases hsu : hExprAsSort? wty with
          | none => simp only [hsu] at h; exact nomatch h
          | some u =>
            simp only [hsu] at h
            have hwtyEq := hExprAsSort?_eq_some hsu
            rw [hwtyEq] at hredTy
            have hfvW : (HExpr.mkFVar d ty).Wf := .fvar d htyW
            have hfvE : (HExpr.mkFVar d ty).toExpr = .fvar d ty.toExpr := HExpr.toExpr_mkFVar d ty
            obtain ⟨hboW, hboE, hc2a⟩ := CheckCache.inst1C_spec hc2 hbdW hfvW 0
            have hboC : (c2.inst1C body (HExpr.mkFVar d ty) 0).val.toExpr.constsResolve env = true := by
              rw [hboE, hfvE]
              have h1 := constsResolve_instantiateList [.fvar d ty.toExpr] body.toExpr 0 heC.2
                (fun x hx => by simp at hx; subst hx; exact heC.1)
              simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
            cases hbt : inferCached fuel ctx (d + 1)
                (c2.inst1C body (HExpr.mkFVar d ty) 0).val
                (c2.inst1C body (HExpr.mkFVar d ty) 0).cache with
            | err => simp only [hbt] at h; exact nomatch h
            | ok bt c3 =>
              simp only [hbt] at h
              obtain ⟨hbtW, hbtC, hinfBt, hc3⟩ := ih.infer (d + 1) _ _ bt c3 hboW hboC hc2a hbt
              rw [hboE, hfvE] at hinfBt
              cases hlpw : hLamPw body with
              | some pwI =>
                simp only [hlpw] at h; rw [hLamPw_eq] at hlpw
                by_cases hpw : pwEqFO mb.pw pwI = true
                · simp only [hpw, ↓reduceIte] at h
                  obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstract1C_spec hc3 hbtW d 0
                  cases h
                  have habsC : (c3.abstract1C bt d 0).val.toExpr.constsResolve env = true := by
                    rw [habsE]; exact constsResolve_abstract1 d bt.toExpr 0 hbtC
                  refine ⟨.forallE mb htyW habsW, ?_, ?_, hc4⟩
                  · rw [HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, heC.1, habsC, Bool.and_self]
                  · rw [HExpr.toExpr_mkForallE, habsE]
                    exact .lam (btt := .bvar 0) (v := .zero)
                      (fun _ => hinfTy) (fun _ => hredTy) hinfBt
                      (fun pw' h' => by rw [hlpw] at h'; obtain rfl := Option.some.inj h'; exact beq_iff_eq.mp (pwEqFO_eq mb.pw pwI ▸ hpw))
                      (fun h' => by rw [hlpw] at h'; exact nomatch h')
                      (fun h' => by rw [hlpw] at h'; exact nomatch h')
                      (fun h' => by rw [hlpw] at h'; exact nomatch h')
                · simp only [hpw, ↓reduceIte] at h; exact nomatch h
              | none =>
                simp only [hlpw] at h; rw [hLamPw_eq] at hlpw
                cases hts : hTypeSortPW ctx bt with
                | some pw =>
                  simp only [hts] at h
                  have htsE := hTypeSortPW_sound hfa hbtC hts
                  by_cases hpw : pwEqFO pw mb.pw = true
                  · simp only [hpw, ↓reduceIte] at h
                    have hpwEq : pw = mb.pw := beq_iff_eq.mp (pwEqFO_eq pw mb.pw ▸ hpw)
                    subst hpwEq
                    obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstract1C_spec hc3 hbtW d 0
                    cases h
                    have habsC : (c3.abstract1C bt d 0).val.toExpr.constsResolve env = true := by
                      rw [habsE]; exact constsResolve_abstract1 d bt.toExpr 0 hbtC
                    refine ⟨.forallE mb htyW habsW, ?_, ?_, hc4⟩
                    · rw [HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, heC.1, habsC, Bool.and_self]
                    · rw [HExpr.toExpr_mkForallE, habsE]
                      exact .lamPW (fun _ => hinfTy) (fun _ => hredTy) hinfBt hlpw htsE
                  · simp only [hpw, ↓reduceIte] at h; exact nomatch h
                | none =>
                  simp only [hts] at h
                  cases hbtt : inferIOCached fuel ctx (d + 1) bt c3 with
                  | err => simp only [hbtt] at h; exact nomatch h
                  | ok btt c4 =>
                    simp only [hbtt] at h
                    obtain ⟨hbttW, hbttC, hinfBtt, hc4⟩ := inferIOCached_sound hfa hwf hrc hnop hbtW hbtC hc3 hbtt
                    cases hwb : whnfCached fuel ctx (d + 1) btt c4 with
                    | err => simp only [hwb] at h; exact nomatch h
                    | ok wb c5 =>
                      simp only [hwb] at h
                      obtain ⟨_, _, _, hredWb, hc5⟩ := whnfCached_sound hfa hwf hrc hnop hbttW hbttC hc4 hwb
                      cases hsv : hExprAsSort? wb with
                      | none => simp only [hsv] at h; exact nomatch h
                      | some vb =>
                        simp only [hsv] at h
                        have hwbEq := hExprAsSort?_eq_some hsv
                        by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                        · simp only [hpw, ↓reduceIte] at h
                          have hpwEq : Level.zeronessOf vb = mb.pw :=
                            beq_iff_eq.mp (pwEqFO_eq (Level.zeronessOf vb) mb.pw ▸ hpw)
                          obtain ⟨habsW, habsE, hc6⟩ := CheckCache.abstract1C_spec hc5 hbtW d 0
                          cases h
                          have habsC : (c5.abstract1C bt d 0).val.toExpr.constsResolve env = true := by
                            rw [habsE]; exact constsResolve_abstract1 d bt.toExpr 0 hbtC
                          refine ⟨.forallE mb htyW habsW, ?_, ?_, hc6⟩
                          · rw [HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, heC.1, habsC, Bool.and_self]
                          · rw [HExpr.toExpr_mkForallE, habsE]; rw [hwbEq] at hredWb
                            exact .lam (fun _ => hinfTy) (fun _ => hredTy) hinfBt
                              (fun _ h' => by rw [hlpw] at h'; exact nomatch h')
                              (fun _ => hinfBtt) (fun _ => hredWb) (fun _ => hpwEq)
                        · simp only [hpw, ↓reduceIte] at h; exact nomatch h
  | app hh mm f a =>
    dsimp only at h
    by_cases h1 : (!hExprIsApp f) = true
    · rw [ite_eq_left h1] at h
      obtain ⟨hfW, haW⟩ := heW.inv_app
      have heC' := heC
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC'
      cases htf : inferCached fuel ctx d f c with
      | err => simp only [htf] at h; exact nomatch h
      | ok tf c1 =>
        simp only [htf] at h
        obtain ⟨htfW, htfC, hinfFn, hc1⟩ := ih.infer d f c tf c1 hfW heC'.1 hc htf
        rcases match_cacheRes_res_eq h with ⟨_, h⟩ | ⟨wf, c2, hwfS, h⟩
        · exact nomatch h
        · have ⟨hwfW, hwfC, hred, hc2⟩ : wf.Wf ∧ wf.toExpr.constsResolve env = true ∧
              Red env d tf.toExpr wf.toExpr ∧ c2.Ok env := by
            by_cases hfa' : hExprIsForall tf = true
            · rw [ite_eq_left hfa'] at hwfS; cases hwfS; exact ⟨htfW, htfC, .refl, hc1⟩
            · rw [ite_eq_right hfa'] at hwfS
              obtain ⟨w1, w2, _, w3, w4⟩ := whnfCached_sound hfa hwf hrc hnop htfW htfC hc1 hwfS
              exact ⟨w1, w2, w3, w4⟩
          cases hp : hExprAsForall? wf with
          | none => simp only [hp] at h; exact nomatch h
          | some p =>
            simp only [hp] at h
            obtain ⟨hwfEq, hsubW, hsubC⟩ := hExprAsForall?_eq_some hp
            obtain ⟨hpTyW, hpBodyW⟩ := hsubW hwfW
            obtain ⟨hpTyC, hpBodyC⟩ := hsubC env hwfC
            rw [hwfEq] at hred
            have hdone : ∀ (c0 : CheckCache md), c0.Ok env →
                Infer env .full d (.app f.toExpr a.toExpr) (p.body.toExpr.instantiate1 a.toExpr 0) →
                (let ⟨v, cEnd⟩ := c0.inst1C p.body a 0; CacheRes.ok v cEnd) = .ok out c' →
                out.Wf ∧ out.toExpr.constsResolve env = true ∧
                Infer env .full d (HExpr.app hh mm f a).toExpr out.toExpr ∧ c'.Ok env := by
              intro c0 hc0 hinfApp hk
              obtain ⟨hvW, hvE, hcEnd⟩ := CheckCache.inst1C_spec hc0 hpBodyW haW 0
              have hvC : (c0.inst1C p.body a 0).val.toExpr.constsResolve env = true := by
                rw [hvE]
                have h0 := constsResolve_instantiateList [a.toExpr] p.body.toExpr 0 hpBodyC
                  (fun x hx => by simp at hx; subst hx; exact heC'.2)
                simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h0
              have hres : out = (c0.inst1C p.body a 0).val ∧
                  c' = (c0.inst1C p.body a 0).cache := by cases hk; exact ⟨rfl, rfl⟩
              rw [hres.1, hres.2]
              exact ⟨hvW, hvC, by rw [hvE]; exact hinfApp, hcEnd⟩
            cases hta : inferCached fuel ctx d a c2 with
            | err => simp only [hta] at h; exact nomatch h
            | ok ta c3 =>
              simp only [hta] at h
              obtain ⟨htaW, htaC, hinfA, hc3⟩ := ih.infer d a c2 ta c3 haW heC'.2 hc2 hta
              by_cases heq : hexprEqFO ta p.ty = true
              · rw [ite_eq_left heq] at h
                have hdeT : DefEq env d ta.toExpr p.ty.toExpr := by rw [hexprEqFO_toExpr heq]; exact .refl
                exact hdone c3 hc3 (.app hinfFn hred hinfA hdeT) h
              · rw [ite_eq_right heq] at h
                cases hde : defeqCached fuel ctx d true ta p.ty c3 with
                | err => simp only [hde] at h; exact nomatch h
                | ok okd c4 =>
                  simp only [hde] at h
                  obtain ⟨hc4, hdeS⟩ := defeqCached_sound hfa hwf hrc hnop htaW hpTyW htaC hpTyC hc3 hde
                  cases okd with
                  | false => exact nomatch h
                  | true => exact hdone c4 hc4 (.app hinfFn hred hinfA (hdeS rfl)) h
    · rw [ite_eq_right h1] at h
      by_cases hbb : Nat.beq (HExpr.app hh mm f a).bvarBound 0 = true
      · rw [ite_eq_left hbb] at h
        obtain ⟨hfnW, hargsW, hfnE, hargsE⟩ := hCollectAppSpineArr_spec heW
        have heBB : (HExpr.app hh mm f a).toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
        have hfnC : (hCollectAppSpineArr (.app hh mm f a)).fn.toExpr.constsResolve env = true := by
          rw [hfnE]; exact constsResolve_getAppFn heC
        have hargsAll : ∀ x ∈ (hCollectAppSpineArr (.app hh mm f a)).argsRev.toList,
            x.Wf ∧ x.toExpr.constsResolve env = true ∧ x.toExpr.bvarBound = 0 := by
          intro x hx
          have hmem : x.toExpr ∈ (HExpr.app hh mm f a).toExpr.getAppArgs :=
            List.mem_reverse.mp (hargsE ▸ List.mem_map_of_mem hx)
          exact ⟨hargsW x hx, constsResolve_getAppArgs heC x.toExpr hmem, bvarBound_getAppArgs heBB x.toExpr hmem⟩
        cases htf : inferCached fuel ctx d (hCollectAppSpineArr (.app hh mm f a)).fn c with
        | err => simp only [htf] at h; exact nomatch h
        | ok tf c1 =>
          simp only [htf] at h
          obtain ⟨htfW, htfC, hinfFn, hc1⟩ := ih.infer d _ c tf c1 hfnW hfnC hc htf
          have hinfFn' : Infer env .full d (hCollectAppSpineArr (.app hh mm f a)).fn.toExpr
              (tf.toExpr.instantiateList ((((hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.drop
                (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).take 0).map HExpr.toExpr) 0) := by
            simp only [List.take_zero, List.map_nil, Expr.instantiateList_nil]; exact hinfFn
          obtain ⟨hoW, hoC, hinfApp, hc'⟩ :=
            ih.inferAppSpineArr d _ tf (hCollectAppSpineArr (.app hh mm f a)).argsRev
              (hCollectAppSpineArr (.app hh mm f a)).argsRev.size 0 c1 out c'
              htfW htfC (Nat.le_refl _) hargsAll hinfFn' hc1 h
          have hmk : Expr.mkAppN (hCollectAppSpineArr (.app hh mm f a)).fn.toExpr
              (((hCollectAppSpineArr (.app hh mm f a)).argsRev.toList.take
                (hCollectAppSpineArr (.app hh mm f a)).argsRev.size).reverse.map HExpr.toExpr) =
              (HExpr.app hh mm f a).toExpr := by
            rw [← Array.length_toList, List.take_length, List.map_reverse, hargsE, List.reverse_reverse, hfnE]
            exact Expr.mkAppN_getApp' _
          rw [hmk] at hinfApp
          exact ⟨hoW, hoC, hinfApp, hc'⟩
      · rw [ite_eq_right hbb] at h
        obtain ⟨hfnW, hargsW, hfnE, hargsE⟩ := hCollectAppSpineAcc_spec heW (acc := []) (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hargsE
        have hfnC : (hCollectAppSpineAcc (.app hh mm f a) []).fn.toExpr.constsResolve env = true := by
          rw [hfnE]; exact constsResolve_getAppFn heC
        have hargsC : ∀ x ∈ (hCollectAppSpineAcc (.app hh mm f a) []).args, x.Wf ∧ x.toExpr.constsResolve env = true := by
          intro x hx
          exact ⟨hargsW x hx, constsResolve_getAppArgs heC x.toExpr (hargsE ▸ List.mem_map_of_mem hx)⟩
        cases htf : inferCached fuel ctx d (hCollectAppSpineAcc (.app hh mm f a) []).fn c with
        | err => simp only [htf] at h; exact nomatch h
        | ok tf c1 =>
          simp only [htf] at h
          obtain ⟨htfW, htfC, hinfFn, hc1⟩ := ih.infer d _ c tf c1 hfnW hfnC hc htf
          have hinfFn' : Infer env .full d (hCollectAppSpineAcc (.app hh mm f a) []).fn.toExpr
              (tf.toExpr.instantiateList (([] : List (HExpr md)).map HExpr.toExpr) 0) := by
            rw [List.map_nil, Expr.instantiateList_nil]; exact hinfFn
          obtain ⟨hoW, hoC, hinfApp, hc'⟩ :=
            ih.inferAppSpine d _ tf [] _ c1 out c' htfW htfC (fun _ hx => nomatch hx) hargsC rfl hinfFn' hc1 h
          have hmk : Expr.mkAppN (hCollectAppSpineAcc (.app hh mm f a) []).fn.toExpr
              ((hCollectAppSpineAcc (.app hh mm f a) []).args.map HExpr.toExpr) = (HExpr.app hh mm f a).toExpr := by
            rw [hfnE, hargsE]; exact Expr.mkAppN_getApp' _
          rw [hmk] at hinfApp
          exact ⟨hoW, hoC, hinfApp, hc'⟩
  | proj _ _ sn i pe =>
    have hpeW := heW.inv_proj
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases htpe : inferCached fuel ctx d pe c with
    | err => simp only [htpe] at h; exact nomatch h
    | ok tpe c1 =>
      simp only [htpe] at h
      obtain ⟨htpeW, htpeC, hinfPe, hc1⟩ := ih.infer d pe c tpe c1 hpeW heC.2 hc htpe
      cases hte : whnfCached fuel ctx d tpe c1 with
      | err => simp only [hte] at h; exact nomatch h
      | ok te c2 =>
        simp only [hte] at h
        obtain ⟨hteW, hteC, _, hredTe, hc2⟩ := whnfCached_sound hfa hwf hrc hnop htpeW htpeC hc1 hte
        obtain ⟨_, hspAW, hspFnE, hspAE⟩ := hCollectAppSpineRev_spec hteW
        cases hhd : hExprAsConst? (hCollectAppSpineRev te).fn with
        | none => simp only [hhd] at h; exact nomatch h
        | some hd =>
          simp only [hhd] at h
          have hfnEq : te.toExpr.getAppFn = .const hd.name hd.levels := by
            rw [← hspFnE]; exact hExprAsConst?_eq_some hhd
          cases hfp : ctx.findProj? hd.name i with
          | none => simp only [hfp] at h; exact nomatch h
          | some entry =>
            simp only [hfp] at h
            by_cases hcond : (keyEqArr hd.name sn &&
                Nat.beq (hCollectAppSpineRev te).argsRev.length entry.numParams &&
                Nat.beq hd.levels.length entry.levelParams.length &&
                entry.fireOk hd.levels) = true
            · simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨⟨hkey, hplen⟩, hulen⟩, hfire⟩ := hcond
              have hsnEq : hd.name = sn := keyEqArr_sound hkey
              subst hsnEq
              have hspAC : ∀ x ∈ (hCollectAppSpineRev te).argsRev, x.toExpr.constsResolve env = true := by
                intro x hx
                exact constsResolve_getAppArgs hteC x.toExpr (List.mem_reverse.mp (hspAE ▸ List.mem_map_of_mem hx))
              obtain ⟨hoW, hoE, hoC, hc'⟩ :=
                hProjEntryTypeAtClosedRevC_spec hfa hwf heC.1 hfp hspAW hpeW hspAC heC.2 hc2 h
              have hfpE : env.findProj? hd.name i = some entry.toProjEntry := by
                have h0 := hfa.findProj_of_isSome i heC.1; rw [hfp] at h0; exact h0.symm
              have hargEq : (hCollectAppSpineRev te).argsRev.reverse.map HExpr.toExpr = te.toExpr.getAppArgs := by
                rw [List.map_reverse, hspAE, List.reverse_reverse]
              have hargLen : te.toExpr.getAppArgs.length = entry.toProjEntry.numParams := by
                rw [← hargEq, List.length_map, List.length_reverse]
                exact Nat.eq_of_beq_eq_true hplen
              have hfireSem : FireSem entry.toProjEntry hd.levels := HProjEntry.fireOk_sound hfire
              rw [hargEq] at hoE
              refine ⟨hoW, hoC, ?_, hc'⟩
              rw [hoE]
              exact .proj hinfPe hredTe hfnEq hfpE hargLen (Nat.eq_of_beq_eq_true hulen) hfireSem
            · simp only [hcond, ↓reduceIte] at h; exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
    exact ih.infer d _ c out c' heW heC hc h

private theorem step_inferCached (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (ih : InferCachedSound env ctx fuel) :
    ∀ d e c out c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      inferCached (fuel + 1) ctx d e c = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .full d e.toExpr out.toExpr ∧ c'.Ok env := by
  intro d e c out c' heW heC hc h
  unfold inferCached at h
  have hSC := StoreClosed.of_envWF hwf
  have hcompound : ∀ {e0 : HExpr md}, e0.Wf → e0.toExpr.constsResolve env = true →
      (if Nat.ble e0.fvarBound d = true then
        match c.inferC.get? e0 with
        | some hit => .ok hit c
        | none =>
          match inferStepCached fuel ctx e0.fvarBound e0 c with
          | .err => .err
          | .ok out0 c1 =>
            if HExpr.fvarBoundLe e0.fvarBound out0 then .ok out0 (c1.setInfer e0 out0) else .err
      else inferStepCached fuel ctx d e0 c) = .ok out c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Infer env .full d e0.toExpr out.toExpr ∧ c'.Ok env := by
    intro e0 he0W he0C h0
    by_cases hble : Nat.ble e0.fvarBound d = true
    · simp only [hble, ↓reduceIte] at h0
      have hfvLe : fvarBoundDeep e0.toExpr ≤ d := he0W.fvarBound_eq ▸ Nat.le_of_ble_eq_true hble
      cases hget : c.inferC.get? e0 with
      | some hit =>
        simp only [hget] at h0; cases h0
        obtain ⟨hitW, hinf0, hhitFv, hitC⟩ := ExprCache.get?_sound hc.inferOk he0W hget
        exact ⟨hitW, hitC, Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) hhitFv hinf0, hc⟩
      | none =>
        simp only [hget] at h0
        cases hs : inferStepCached fuel ctx e0.fvarBound e0 c with
        | err => simp only [hs] at h0; exact nomatch h0
        | ok out0 c1 =>
          simp only [hs] at h0
          obtain ⟨hoW, hoC, hinf0, hc1⟩ := ih.inferStep e0.fvarBound e0 c out0 c1 he0W he0C hc hs
          by_cases hleO : HExpr.fvarBoundLe e0.fvarBound out0 = true
          · simp only [hleO, ↓reduceIte] at h0; cases h0
            have hfvOut : fvarBoundDeep out.toExpr ≤ fvarBoundDeep e0.toExpr := by
              rw [← he0W.fvarBound_eq]; exact (hoW.fvarBoundLe_iff e0.fvarBound).mp hleO
            have hinfK : Infer env .full (fvarBoundDeep e0.toExpr) e0.toExpr out.toExpr := by
              rwa [← he0W.fvarBound_eq]
            exact ⟨hoW, hoC, Infer.lift_fvarBound hSC hfvLe (Nat.le_refl _) hfvOut hinfK,
              hc1.setInfer he0W hoW ⟨hinfK, hfvOut, hoC⟩⟩
          · simp only [hleO, ↓reduceIte] at h0; exact nomatch h0
    · simp only [hble, ↓reduceIte] at h0
      exact ih.inferStep d e0 c out c' he0W he0C hc h0
  cases e with
  | sort _ _ u =>
    cases h
    refine ⟨.sort _, ?_, ?_, hc⟩
    · rw [HExpr.toExpr_mkSort]; rfl
    · rw [HExpr.toExpr_mkSort]; exact .sort
  | fvar _ _ idx ty =>
    by_cases hlt : Nat.blt idx d = true
    · simp only [hlt, ↓reduceIte] at h; cases h
      exact ⟨heW.inv_fvar, heC, .fvar (Nat.le_of_ble_eq_true hlt), hc⟩
    · simp only [hlt, ↓reduceIte] at h; exact nomatch h
  | const _ _ n us =>
    cases hf : env.find? n with
    | none => simp [HExpr.toExpr, Expr.constsResolve, hf] at heC
    | some ci =>
      obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
      simp only [hcf] at h
      have htow : hci.isTowerEntry = ci.isTowerEntry := hto ▸ hci.toConstInfo_isTowerEntry
      have hcvEq : hci.toConstantVal.toConstantVal = ci.toConstantVal := hto ▸ hci.toConstInfo_toConstantVal
      have hlps : hci.toConstantVal.levelParams = ci.toConstantVal.levelParams :=
        congrArg ConstantVal.levelParams hcvEq
      rw [htow] at h
      cases hte : ci.isTowerEntry with
      | true => simp only [hte, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [hte, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : Nat.beq us.length hci.toConstantVal.levelParams.length = true
        · simp only [hlen, ↓reduceIte] at h
          have hname : hci.toConstantVal.name = n := by
            have h1 := env_find?_name_eq hf
            have h2 : ci.toConstantVal.name = ci.name := by cases ci <;> rfl
            rw [← h2, ← hcvEq] at h1; exact h1
          have hfN : env.find? hci.toConstantVal.name = some ci := by rw [hname]; exact hf
          obtain ⟨hoW, hoE, hoC, hc1⟩ :=
            constTyAtH_spec hwf hc hfN hte hcvEq hwfci.toConstantVal (us := us)
          cases h
          refine ⟨hoW, hoC, ?_, hc1⟩
          rw [hoE]
          exact .const hf hte (by rw [← hlps]; exact Nat.eq_of_beq_eq_true hlen)
        · simp only [hlen, ↓reduceIte] at h; exact nomatch h
  | lit _ _ l =>
    cases l with
    | natVal n =>
      by_cases hnat : ctx.hasNat = true
      · simp only [hnat, ↓reduceIte] at h; cases h
        have hns : natLitSupported env = true := hfa.caps.1 ▸ hnat
        refine ⟨.const _ _, ?_, ?_, hc⟩
        · rw [HExpr.toExpr_mkConst]; exact (constsResolve_natLit_of_supported hns).1
        · rw [HExpr.toExpr_mkConst]; exact .natLit hns
      · simp only [hnat, ↓reduceIte] at h; exact nomatch h
    | strVal s =>
      by_cases hstr : ctx.hasStr = true
      · simp only [hstr, ↓reduceIte] at h; cases h
        have hss : strLitSupported env = true := hfa.caps.2.1 ▸ hstr
        refine ⟨.const _ _, ?_, ?_, hc⟩
        · rw [HExpr.toExpr_mkConst]; exact (constsResolve_strLit_of_supported hss).2.1
        · rw [HExpr.toExpr_mkConst]; exact .strLit hss
      · simp only [hstr, ↓reduceIte] at h; exact nomatch h
  | letE _ _ _ _ _ _ | bvar _ _ _ => exact nomatch h
  | forallE _ _ _ _ _ | lam _ _ _ _ _ | app _ _ _ _ | proj _ _ _ _ _ =>
    exact hcompound heW heC h

private theorem inferCached_sound_aux (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env) :
    ∀ fuel, InferCachedSound env ctx fuel
  | 0 => inferCached_zero env ctx
  | fuel + 1 =>
    let ih := inferCached_sound_aux hfa hwf hrc hnop fuel
    { infer := step_inferCached hfa hwf ih
      inferStep := step_inferStepCached hfa hwf hrc hnop ih
      inferAppSpine := step_inferAppSpineCached hfa hwf hrc hnop ih
      inferAppSpineArr := step_inferAppSpineArrCached hfa hwf hrc hnop ih
      inferForallTele := step_inferForallTeleCached hfa hwf hrc hnop ih
      inferLamTele := step_inferLamTeleCached hfa hwf hrc hnop ih }

end InferSteps

theorem inferCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {e out : HExpr md} {c c' : CheckCache md}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : inferCached fuel ctx d e c = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Rules.Infer env .full d e.toExpr out.toExpr ∧ c'.Ok env :=
  (inferCached_sound_aux hfa hwf hrc hnop fuel).infer d e c out c' heW heC hc h

/-! ## Section 4: Pointer-Preserving Cached Annotation (`AnnotCachedSound`) -/

section AnnotSteps

open Rules

private def hAnnotBindersOutExpr {md : Mode} (isForall : Bool) (d : Nat) (pw? : Option PropWhen) :
    List (HAnnotBinder md) → Nat → Expr md → Expr md
  | [], _, cur => cur
  | ⟨ty', mb⟩ :: rest, j, cur =>
    let tyAbs := ty'.toExpr.abstractRange d j 0
    let mb' : BinderMeta :=
      match pw? with
      | none => mb
      | some pw => if pwWritten mb.pw then mb else { mb with pw }
    let node := if isForall then .forallE tyAbs cur mb' else .lam tyAbs cur mb'
    let pwNext : Option PropWhen :=
      match pw? with
      | none => none
      | some _ => some mb'.pw
    hAnnotBindersOutExpr isForall d pwNext rest (j - 1) node

private theorem hAnnotBindersOutC_spec {md : Mode} {env : Env md}
    (isForall : Bool) (d : Nat) :
    ∀ (stk : List (HAnnotBinder md)) (pw? : Option PropWhen) (j : Nat) (cur : HExpr md) (c : CheckCache md),
      (∀ b ∈ stk, b.ty.Wf ∧ b.ty.toExpr.constsResolve env = true) →
      cur.Wf → cur.toExpr.constsResolve env = true → c.Ok env →
      (hAnnotBindersOutC isForall d pw? stk j cur c).val.Wf ∧
      (hAnnotBindersOutC isForall d pw? stk j cur c).val.toExpr =
        hAnnotBindersOutExpr isForall d pw? stk j cur.toExpr ∧
      (hAnnotBindersOutC isForall d pw? stk j cur c).val.toExpr.constsResolve env = true ∧
      (hAnnotBindersOutC isForall d pw? stk j cur c).cache.Ok env
  | [], _, _, cur, c, _, hcurW, hcurC, hc => ⟨hcurW, rfl, hcurC, hc⟩
  | ⟨ty', mb⟩ :: rest, pw?, j, cur, c, hstk, hcurW, hcurC, hc => by
    unfold hAnnotBindersOutC hAnnotBindersOutExpr
    have hty := hstk ⟨ty', mb⟩ (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, b.ty.Wf ∧ b.ty.toExpr.constsResolve env = true :=
      fun b hb => hstk b (List.mem_cons_of_mem _ hb)
    obtain ⟨htyAbsW, htyAbsE, hc1⟩ := CheckCache.abstractRangeC_spec hc hty.1 d j 0
    rcases h1 : c.abstractRangeC ty' d j 0 with ⟨tyAbs, c1⟩
    rw [h1] at htyAbsW htyAbsE hc1; dsimp only at htyAbsW htyAbsE hc1
    have htyAbsC : tyAbs.toExpr.constsResolve env = true := by
      rw [htyAbsE]; exact constsResolve_abstractRange d j ty'.toExpr 0 hty.2
    have hstep : ∀ (mb' : BinderMeta) (pwNext : Option PropWhen),
        let nodeC := if isForall then c1.internForallEC tyAbs cur mb' else c1.internLamC tyAbs cur mb'
        let nodeE := if isForall then Expr.forallE (ty'.toExpr.abstractRange d j 0) cur.toExpr mb'
                     else Expr.lam (ty'.toExpr.abstractRange d j 0) cur.toExpr mb'
        (hAnnotBindersOutC isForall d pwNext rest (j - 1) nodeC.val nodeC.cache).val.Wf ∧
        (hAnnotBindersOutC isForall d pwNext rest (j - 1) nodeC.val nodeC.cache).val.toExpr =
          hAnnotBindersOutExpr isForall d pwNext rest (j - 1) nodeE ∧
        (hAnnotBindersOutC isForall d pwNext rest (j - 1) nodeC.val nodeC.cache).val.toExpr.constsResolve env = true ∧
        (hAnnotBindersOutC isForall d pwNext rest (j - 1) nodeC.val nodeC.cache).cache.Ok env := by
      intro mb' pwNext
      cases isForall with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hnodeEq, hc2⟩ := CheckCache.internForallEC_spec hc1 mb' htyAbsW hcurW
        have hnodeW : (c1.internForallEC tyAbs cur mb').val.Wf := by rw [hnodeEq]; exact .forallE mb' htyAbsW hcurW
        have hnodeE : (c1.internForallEC tyAbs cur mb').val.toExpr = .forallE (ty'.toExpr.abstractRange d j 0) cur.toExpr mb' := by
          rw [hnodeEq, HExpr.toExpr_mkForallE, htyAbsE]
        have hnodeC : (c1.internForallEC tyAbs cur mb').val.toExpr.constsResolve env = true := by
          rw [hnodeE]; simp only [Expr.constsResolve, htyAbsE ▸ htyAbsC, hcurC, Bool.and_self]
        have hih := hAnnotBindersOutC_spec true d rest pwNext (j - 1) _ _ hrest hnodeW hnodeC hc2
        rw [hnodeE] at hih; exact hih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hnodeEq, hc2⟩ := CheckCache.internLamC_spec hc1 mb' htyAbsW hcurW
        have hnodeW : (c1.internLamC tyAbs cur mb').val.Wf := by rw [hnodeEq]; exact .lam mb' htyAbsW hcurW
        have hnodeE : (c1.internLamC tyAbs cur mb').val.toExpr = .lam (ty'.toExpr.abstractRange d j 0) cur.toExpr mb' := by
          rw [hnodeEq, HExpr.toExpr_mkLam, htyAbsE]
        have hnodeC : (c1.internLamC tyAbs cur mb').val.toExpr.constsResolve env = true := by
          rw [hnodeE]; simp only [Expr.constsResolve, htyAbsE ▸ htyAbsC, hcurC, Bool.and_self]
        have hih := hAnnotBindersOutC_spec false d rest pwNext (j - 1) _ _ hrest hnodeW hnodeC hc2
        rw [hnodeE] at hih; exact hih
    cases pw? with
    | none => exact hstep mb none
    | some pw =>
      exact hstep (if pwWritten mb.pw then mb else { mb with pw })
        (some (if pwWritten mb.pw then mb else { mb with pw }).pw)

private theorem binderMeta_opt_eta (mb : BinderMeta) (pw? : Option PropWhen) :
    (match pw? with | none => mb | some pw => if pwWritten mb.pw then mb else { mb with pw }) =
    { mb with pw := (match pw? with | none => mb | some pw => if pwWritten mb.pw then mb else { mb with pw }).pw } := by
  cases pw? with
  | none => cases mb; rfl
  | some pw =>
    by_cases hw : pwWritten mb.pw = true
    · simp only [hw, ↓reduceIte]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]

private theorem binderMeta_with_pw_eq (mb : BinderMeta) (pw : PropWhen)
    (h : pwEqFO (if pwWritten mb.pw then mb.pw else pw) mb.pw = true) :
    (if pwWritten mb.pw then mb else { mb with pw }) = mb := by
  by_cases hw : pwWritten mb.pw = true
  · simp only [hw, ↓reduceIte]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hpw : pw = mb.pw := beq_iff_eq.mp (pwEqFO_eq pw mb.pw ▸ h)
    cases mb; simp [hpw]

private theorem allBVarClosed_of_fvarChain {md : Mode} {d : Nat} :
    ∀ {xs : List (HExpr md)}, IsFvarChain d (xs.map HExpr.toExpr) →
      ∀ s ∈ xs, s.toExpr.bvarBound = 0 := by
  intro xs hchain
  have hall := hchain.allBVarClosed
  induction xs with
  | nil => intro _ hm; exact nomatch hm
  | cons x xs ih =>
    simp only [List.map_cons, allBVarClosedFO, Bool.and_eq_true] at hall
    intro s hs; rcases List.mem_cons.mp hs with rfl | hm
    · rw [← bvarBoundFO_eq]; exact Nat.eq_of_beq_eq_true hall.1
    · exact ih hchain.2 hall.2 s hm

private structure HAnnotTeleInv {md : Mode} (env : Env md) (isForall : Bool)
    (d k : Nat) (orig : HExpr md) (canReuse : Bool) (t : HExpr md)
    (fvsRev : List (HExpr md)) (stk : List (HAnnotBinder md)) : Prop where
  origW : orig.Wf
  origC : orig.toExpr.constsResolve env = true
  tW : t.Wf
  tC : t.toExpr.constsResolve env = true
  tBvar : t.toExpr.bvarBound ≤ k
  fvsLen : fvsRev.length = k
  fvsOk : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.constsResolve env = true
  chain : IsFvarChain d (fvsRev.map HExpr.toExpr)
  stkOk : ∀ b ∈ stk, b.ty.Wf ∧ b.ty.toExpr.constsResolve env = true
  wrap : ∀ (leaf' : Expr md) (pw? : Option PropWhen),
    Annot (d + k) (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) leaf' →
    Annot d orig.toExpr (hAnnotBindersOutExpr isForall d pw? stk (k - 1) (leaf'.abstractRange d k 0))
  reuse : canReuse = true →
    t.toExpr.fvarRange ≤ d ∧
    ∀ (pw? : Option PropWhen),
      (pw? = none ∨ ∃ pw, pw? = some pw ∧ hAnnotBindersPwUnchanged stk pw = true) →
      hAnnotBindersOutExpr isForall d pw? stk (k - 1)
        ((t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0).abstractRange d k 0) = orig.toExpr

private theorem HAnnotTeleInv.init {md : Mode} {env : Env md}
    {isForall : Bool} {d : Nat} {orig ty body ty' fv : HExpr md} {mb : BinderMeta} {chTy : Bool}
    (horigW : orig.Wf) (horigC : orig.toExpr.constsResolve env = true)
    (horigEq : orig.toExpr = if isForall then .forallE ty.toExpr body.toExpr mb else .lam ty.toExpr body.toExpr mb)
    (horigBb : orig.toExpr.bvarBound = 0)
    (hbdW : body.Wf) (hbdC : body.toExpr.constsResolve env = true)
    (hty'W : ty'.Wf) (hty'C : ty'.toExpr.constsResolve env = true)
    (htyA : Annot d ty.toExpr ty'.toExpr)
    (hchTy : chTy = false → ty' = ty)
    (hfvW : fv.Wf) (hfvE : fv.toExpr = .fvar d ty'.toExpr) (hfvC : fv.toExpr.constsResolve env = true) :
    HAnnotTeleInv env isForall d 1 orig (Nat.ble (HExpr.fvarBound orig) d && !chTy)
      body [fv] [⟨ty', mb⟩] where
  origW := horigW
  origC := horigC
  tW := hbdW
  tC := hbdC
  tBvar := by
    rw [horigEq] at horigBb
    cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.bvarBound, Nat.max_eq_zero_iff] at horigBb <;> omega
  fvsLen := rfl
  fvsOk := fun s hs => by simp at hs; subst hs; exact ⟨hfvW, hfvC⟩
  chain := by simp only [List.map_singleton, hfvE]; exact ⟨⟨ty'.toExpr, rfl⟩, trivial⟩
  stkOk := fun b hb => by simp at hb; subst hb; exact ⟨hty'W, hty'C⟩
  wrap := fun leaf' pw? hleaf => by
    simp only [List.map_singleton, hfvE, Expr.instantiateList_cons, Expr.instantiateList_nil] at hleaf
    simp only [hAnnotBindersOutExpr, Nat.sub_self, abstractRange_zero]
    have habs1 : leaf'.abstractRange d 1 0 = leaf'.abstract1 d 0 := by
      simpa [Nat.add_zero, abstractRange_zero] using (abstractRange_succ leaf' d 0 0)
    rw [habs1, horigEq]
    have hmb := binderMeta_opt_eta mb pw?
    cases isForall with
    | true =>
      simp only [↓reduceIte]
      rw [hmb]
      exact .forallE htyA hleaf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmb]
      exact .lam htyA hleaf
  reuse := fun hcr => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcr
    have hfvOrig : orig.toExpr.fvarRange ≤ d :=
      Nat.le_trans (fvarRange_le_fvarBoundDeep _) (horigW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcr.1)
    have htyEq : ty' = ty := hchTy hcr.2
    rw [horigEq] at hfvOrig horigBb
    have hbdFv : body.toExpr.fvarRange ≤ d := by
      cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.fvarRange, Nat.max_le] at hfvOrig <;> exact hfvOrig.2
    have hbdBb : body.toExpr.bvarBound ≤ 1 := by
      cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.bvarBound, Nat.max_eq_zero_iff] at horigBb <;> omega
    refine ⟨hbdFv, fun pw? hpw? => ?_⟩
    have hchain1 : IsFvarChain d ([Expr.fvar d ty.toExpr] : List (Expr md)) := ⟨⟨ty.toExpr, rfl⟩, trivial⟩
    have hclose : (body.toExpr.instantiateList ([fv].map HExpr.toExpr) 0).abstractRange d 1 0 = body.toExpr := by
      simp only [List.map_singleton, hfvE, htyEq]
      have h1 := abstractRange_instantiateList_fvarChain hchain1 body.toExpr 0 hbdFv (by simp; omega)
      simpa only [List.length_singleton] using h1
    cases pw? with
    | none =>
      simp only [hAnnotBindersOutExpr, Nat.sub_self, abstractRange_zero, htyEq, hclose]
      rw [horigEq]
    | some pw =>
      rcases hpw? with h0 | ⟨pw0, h0, hpu⟩
      · exact nomatch h0
      · obtain rfl := Option.some.inj h0
        simp only [hAnnotBindersPwUnchanged, Bool.and_true] at hpu
        have hmbEq := binderMeta_with_pw_eq mb pw hpu
        simp only [hAnnotBindersOutExpr, Nat.sub_self, abstractRange_zero, htyEq, hclose, hmbEq]
        rw [horigEq]

private theorem HAnnotTeleInv.step {md : Mode} {env : Env md}
    {isForall : Bool} {d k : Nat} {orig t ty body ty' fv : HExpr md} {mb : BinderMeta}
    {canReuse chTy : Bool} {fvsRev : List (HExpr md)} {stk : List (HAnnotBinder md)}
    (hinv : HAnnotTeleInv env isForall d k orig canReuse t fvsRev stk)
    (htEq : t.toExpr = if isForall then .forallE ty.toExpr body.toExpr mb else .lam ty.toExpr body.toExpr mb)
    (hbdW : body.Wf) (hbdC : body.toExpr.constsResolve env = true)
    (hty'W : ty'.Wf) (hty'C : ty'.toExpr.constsResolve env = true)
    (htyA : Annot (d + k) (ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) ty'.toExpr)
    (hchTy : chTy = false → ty'.toExpr = ty.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
    (hfvW : fv.Wf) (hfvE : fv.toExpr = .fvar (d + k) ty'.toExpr) (hfvC : fv.toExpr.constsResolve env = true) :
    HAnnotTeleInv env isForall d (k + 1) orig (canReuse && !chTy)
      body (fv :: fvsRev) (⟨ty', mb⟩ :: stk) where
  origW := hinv.origW
  origC := hinv.origC
  tW := hbdW
  tC := hbdC
  tBvar := by
    have hb := hinv.tBvar; rw [htEq] at hb
    cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.bvarBound, Nat.max_le] at hb <;> omega
  fvsLen := by simp [hinv.fvsLen]
  fvsOk := fun s hs => by rcases List.mem_cons.mp hs with rfl | hm; exact ⟨hfvW, hfvC⟩; exact hinv.fvsOk s hm
  chain := by
    simp only [List.map_cons, hfvE]
    exact ⟨⟨ty'.toExpr, by rw [List.length_map, hinv.fvsLen]⟩, hinv.chain⟩
  stkOk := fun b hb => by rcases List.mem_cons.mp hb with rfl | hm; exact ⟨hty'W, hty'C⟩; exact hinv.stkOk b hm
  wrap := fun leaf' pw? hleaf => by
    simp only [List.map_cons, hfvE, Expr.instantiateList_cons] at hleaf
    rw [← Nat.add_assoc] at hleaf
    let mb' : BinderMeta :=
      match pw? with
      | none => mb
      | some pw => if pwWritten mb.pw then mb else { mb with pw }
    let pwNext : Option PropWhen :=
      match pw? with
      | none => none
      | some _ => some mb'.pw
    let mid : Expr md :=
      if isForall then .forallE ty'.toExpr (leaf'.abstract1 (d + k) 0) mb'
      else .lam ty'.toExpr (leaf'.abstract1 (d + k) 0) mb'
    have hmidA : Annot (d + k) (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) mid := by
      rw [htEq]
      have hmb := binderMeta_opt_eta mb pw?
      cases isForall with
      | true =>
        simp only [mid, Expr.instantiateList, ↓reduceIte]
        rw [show mb' = { mb with pw := mb'.pw } from hmb]
        exact .forallE htyA hleaf
      | false =>
        simp only [mid, Expr.instantiateList, Bool.false_eq_true, ↓reduceIte]
        rw [show mb' = { mb with pw := mb'.pw } from hmb]
        exact .lam htyA hleaf
    have hmidAbs : mid.abstractRange d k 0 =
        if isForall then .forallE (ty'.toExpr.abstractRange d k 0) (leaf'.abstractRange d (k + 1) 0) mb'
        else .lam (ty'.toExpr.abstractRange d k 0) (leaf'.abstractRange d (k + 1) 0) mb' := by
      cases isForall <;>
        simp only [mid, Expr.abstractRange, ← abstractRange_succ leaf' d k 0, ↓reduceIte, Bool.false_eq_true]
    have hres := hinv.wrap mid pwNext hmidA
    rw [hmidAbs] at hres
    simpa only [hAnnotBindersOutExpr, Nat.add_sub_cancel, mb', pwNext] using hres
  reuse := fun hcr => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcr
    have ⟨htFv, hreuseK⟩ := hinv.reuse hcr.1
    have hty'Eq := hchTy hcr.2
    have htBb := hinv.tBvar
    rw [htEq] at htFv htBb
    have htyFv : ty.toExpr.fvarRange ≤ d := by
      cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.fvarRange, Nat.max_le] at htFv <;> exact htFv.1
    have hbdFv : body.toExpr.fvarRange ≤ d := by
      cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.fvarRange, Nat.max_le] at htFv <;> exact htFv.2
    have htyBb : ty.toExpr.bvarBound ≤ k := by
      cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.bvarBound, Nat.max_le] at htBb <;> exact htBb.1
    have hbdBb : body.toExpr.bvarBound ≤ k + 1 := by
      cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.bvarBound, Nat.max_le] at htBb <;> omega
    refine ⟨hbdFv, fun pw? hpw? => ?_⟩
    have hlm : (fvsRev.map HExpr.toExpr).length = k := by rw [List.length_map, hinv.fvsLen]
    have htyClose : ty'.toExpr.abstractRange d k 0 = ty.toExpr := by
      rw [hty'Eq, ← hlm]
      exact abstractRange_instantiateList_fvarChain hinv.chain ty.toExpr 0 htyFv (by omega)
    have hchain' : IsFvarChain d ((fv :: fvsRev).map HExpr.toExpr) := by
      simp only [List.map_cons, hfvE]
      exact ⟨⟨ty'.toExpr, by rw [List.length_map, hinv.fvsLen]⟩, hinv.chain⟩
    have hlm' : ((fv :: fvsRev).map HExpr.toExpr).length = k + 1 := by simp [hlm]
    have hbdClose : (body.toExpr.instantiateList ((fv :: fvsRev).map HExpr.toExpr) 0).abstractRange d (k + 1) 0 =
        body.toExpr := by
      rw [← hlm']
      exact abstractRange_instantiateList_fvarChain hchain' body.toExpr 0 hbdFv (by omega)
    have htClose : (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0).abstractRange d k 0 = t.toExpr := by
      rw [← hlm]
      exact abstractRange_instantiateList_fvarChain hinv.chain t.toExpr 0
        (by rw [htEq]; cases isForall <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.fvarRange, Nat.max_le] <;> exact ⟨htyFv, hbdFv⟩)
        (by have := hinv.tBvar; omega)
    cases pw? with
    | none =>
      have hfin := hreuseK none (Or.inl rfl)
      rw [htClose, htEq] at hfin
      simpa only [hAnnotBindersOutExpr, Nat.add_sub_cancel, htyClose, hbdClose] using hfin
    | some pw =>
      rcases hpw? with h0 | ⟨pw0, h0, hpu⟩
      · exact nomatch h0
      · obtain rfl := Option.some.inj h0
        simp only [hAnnotBindersPwUnchanged, Bool.and_eq_true] at hpu
        have hmbEq := binderMeta_with_pw_eq mb pw hpu.1
        have hpw2 : (if pwWritten mb.pw then mb else { mb with pw }).pw =
            if pwWritten mb.pw then mb.pw else pw := by
          by_cases hw : pwWritten mb.pw = true <;> simp [hw]
        have hfin := hreuseK (some (if pwWritten mb.pw then mb.pw else pw)) (Or.inr ⟨_, rfl, hpu.2⟩)
        have hpwEq : (if pwWritten mb.pw then mb.pw else pw) = mb.pw := hpw2 ▸ congrArg BinderMeta.pw hmbEq
        rw [htClose, htEq, hpwEq] at hfin
        simp only [hAnnotBindersOutExpr, Nat.add_sub_cancel, htyClose, hbdClose, hpw2, hmbEq]
        exact hfin

private structure AnnotCachedSound {md : Mode} (env : Env md) (ctx : FinalHEnv md) (fuel : Nat) : Prop where
  annotateGo : ∀ pre d e c out ch c',
    e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    annotateGoCached fuel ctx pre d e c = .ok out ch c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d e.toExpr out.toExpr ∧
    (ch = false → out = e) ∧ c'.Ok env
  annotatePisLeaf : ∀ pre d k orig canReuse t fvsRev stk c out ch c',
    HAnnotTeleInv env true d k orig canReuse t fvsRev stk → c.Ok env →
    annotatePisLeafCached fuel ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
    (ch = false → out = orig) ∧ c'.Ok env
  annotatePis : ∀ pre d k orig canReuse t fvsRev stk c out ch c',
    HAnnotTeleInv env true d k orig canReuse t fvsRev stk → c.Ok env →
    annotatePisCached fuel ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
    (ch = false → out = orig) ∧ c'.Ok env
  annotateLamsLeaf : ∀ pre d k orig canReuse t fvsRev stk c out ch c',
    HAnnotTeleInv env false d k orig canReuse t fvsRev stk → c.Ok env →
    annotateLamsLeafCached fuel ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
    (ch = false → out = orig) ∧ c'.Ok env
  annotateLams : ∀ pre d k orig canReuse t fvsRev stk c out ch c',
    HAnnotTeleInv env false d k orig canReuse t fvsRev stk → c.Ok env →
    annotateLamsCached fuel ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
    (ch = false → out = orig) ∧ c'.Ok env
  annotateStep : ∀ pre d e c out ch c',
    e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
    annotateStepCached fuel ctx pre d e c = .ok out ch c' →
    out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d e.toExpr out.toExpr ∧
    (ch = false → out = e) ∧ c'.Ok env

variable {md : Mode} {env : Env md} {ctx : FinalHEnv md} {fuel : Nat}

private theorem annotCached_zero (env : Env md) (ctx : FinalHEnv md) :
    AnnotCachedSound env ctx 0 where
  annotateGo := fun _ _ _ _ _ _ _ _ _ _ h => nomatch h
  annotatePisLeaf := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  annotatePis := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  annotateLamsLeaf := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  annotateLams := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  annotateStep := fun _ _ _ _ _ _ _ _ _ _ h => nomatch h

private theorem annot_pwStep_pi_ok
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {d : Nat} {e : HExpr md} {c c' : CheckCache md} {pw : PropWhen}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : (match hTypeSortPW ctx e with
      | some pw => AnnotPWRes.ok pw c
      | none =>
        match inferIOCached fuel ctx d e c with
        | .err => .err
        | .ok sb c2 =>
          match whnfCached fuel ctx d sb c2 with
          | .err => .err
          | .ok wb c3 =>
            match hExprAsSort? wb with
            | none => .err
            | some v => .ok (Level.zeronessOf v) c3) = .ok pw c') :
    c'.Ok env := by
  cases hts : hTypeSortPW ctx e with
  | some pw0 => simp only [hts] at h; cases h; exact hc
  | none =>
    simp only [hts] at h
    cases hsb : inferIOCached fuel ctx d e c with
    | err => simp only [hsb] at h; exact nomatch h
    | ok sb c2 =>
      simp only [hsb] at h
      obtain ⟨hsbW, hsbC, _, hc2⟩ := inferIOCached_sound hfa hwf hrc hnop heW heC hc hsb
      cases hwb : whnfCached fuel ctx d sb c2 with
      | err => simp only [hwb] at h; exact nomatch h
      | ok wb c3 =>
        simp only [hwb] at h
        obtain ⟨_, _, _, _, hc3⟩ := whnfCached_sound hfa hwf hrc hnop hsbW hsbC hc2 hwb
        cases hsv : hExprAsSort? wb with
        | none => simp only [hsv] at h; exact nomatch h
        | some v => simp only [hsv] at h; cases h; exact hc3

private theorem annot_pwStep_lam_ok
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {d : Nat} {e : HExpr md} {c c' : CheckCache md} {pw : PropWhen}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : (match hProofPW ctx e with
      | some pw => AnnotPWRes.ok pw c
      | none =>
        match inferIOCached fuel ctx d e c with
        | .err => .err
        | .ok bt c2 =>
          match hTypeSortPW ctx bt with
          | some pw => .ok pw c2
          | none =>
            match inferIOCached fuel ctx d bt c2 with
            | .err => .err
            | .ok btt c3 =>
              match whnfCached fuel ctx d btt c3 with
              | .err => .err
              | .ok wb c4 =>
                match hExprAsSort? wb with
                | none => .err
                | some vb => .ok (Level.zeronessOf vb) c4) = .ok pw c') :
    c'.Ok env := by
  cases hp : hProofPW ctx e with
  | some pw0 => simp only [hp] at h; cases h; exact hc
  | none =>
    simp only [hp] at h
    cases hbt : inferIOCached fuel ctx d e c with
    | err => simp only [hbt] at h; exact nomatch h
    | ok bt c2 =>
      simp only [hbt] at h
      obtain ⟨hbtW, hbtC, _, hc2⟩ := inferIOCached_sound hfa hwf hrc hnop heW heC hc hbt
      exact annot_pwStep_pi_ok hfa hwf hrc hnop hbtW hbtC hc2 h

private theorem match_annotPW_eq {md : Mode} {x : AnnotPWRes md}
    {fErr : HAnnotRes md} {fOk : PropWhen → CheckCache md → HAnnotRes md} {y : HAnnotRes md}
    (h : (match x with | .err => fErr | .ok pw c => fOk pw c) = y) :
    (x = .err ∧ fErr = y) ∨ (∃ pw c, x = .ok pw c ∧ fOk pw c = y) := by
  cases x with
  | err => exact Or.inl ⟨rfl, h⟩
  | ok pw c => exact Or.inr ⟨pw, c, rfl, h⟩

private theorem annot_refl_of_no_blp {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, exprHasBLP e = false → e.fvarRange ≤ d → Annot d e e
  | .bvar _, _, _ => .bvar
  | .fvar _ _, _, hfv => .fvar (by simp [Expr.fvarRange] at hfv; omega)
  | .sort _, _, _ => .sort
  | .const _ _, _, _ => .const
  | .lit _, _, _ => .lit
  | .app f a, hblp, hfv => by
    simp only [exprHasBLP, Bool.or_eq_false_iff] at hblp
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    exact .app (annot_refl_of_no_blp hblp.1 hfv.1) (annot_refl_of_no_blp hblp.2 hfv.2)
  | .lam _ _ _, hblp, _ | .forallE _ _ _, hblp, _ | .letE _ _ _ _, hblp, _ | .proj _ _ _, hblp, _ =>
    nomatch hblp

private theorem exprHasBLP_inst1 {md : Mode} {v : Expr md} (hv : exprHasBLP v = false) :
    ∀ (e : Expr md) (k : Nat), exprHasBLP e = false → exprHasBLP (e.instantiate1 v k) = false
  | .bvar i, k, _ => by
    unfold Expr.instantiate1; split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [exprHasBLP, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, exprHasBLP, exprHasBLP_inst1 hv f k h.1, exprHasBLP_inst1 hv a k h.2, Bool.or_self]
  | .lam _ _ _, _, h | .forallE _ _ _, _, h | .letE _ _ _ _, _, h | .proj _ _ _, _, h =>
    nomatch h

private theorem exprHasBLP_instList {md : Mode} :
    ∀ {vs : List (Expr md)}, (∀ v ∈ vs, exprHasBLP v = false) →
      ∀ (e : Expr md) (k : Nat), exprHasBLP e = false → exprHasBLP (e.instantiateList vs k) = false
  | [], _, e, k, he => by rw [Expr.instantiateList_nil]; exact he
  | v :: rest, hvs, e, k, he => by
    rw [Expr.instantiateList_cons]
    exact exprHasBLP_inst1 (hvs v (List.mem_cons_self ..)) _ k
      (exprHasBLP_instList (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) e (k + 1) he)

private theorem fvarRange_inst1_le {md : Mode} {d : Nat} {v : Expr md} (hv : v.fvarRange ≤ d) :
    ∀ (e : Expr md) (k : Nat), e.fvarRange ≤ d → (e.instantiate1 v k).fvarRange ≤ d
  | .bvar i, k, _ => by
    unfold Expr.instantiate1; split
    · exact hv
    · split <;> exact Nat.zero_le _
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => Nat.zero_le _
  | .app f a, k, h => by
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le] at h ⊢
    exact ⟨fvarRange_inst1_le hv f k h.1, fvarRange_inst1_le hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le] at h ⊢
    exact ⟨fvarRange_inst1_le hv t k h.1, fvarRange_inst1_le hv b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le] at h ⊢
    exact ⟨fvarRange_inst1_le hv t k h.1, fvarRange_inst1_le hv b (k + 1) h.2⟩
  | .letE t v0 b _, k, h => by
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le] at h ⊢
    exact ⟨⟨fvarRange_inst1_le hv t k h.1.1, fvarRange_inst1_le hv v0 k h.1.2⟩,
      fvarRange_inst1_le hv b (k + 1) h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.instantiate1, Expr.fvarRange] at h ⊢
    exact fvarRange_inst1_le hv e k h

private theorem fvarRange_instList_le {md : Mode} {d : Nat} :
    ∀ {vs : List (Expr md)}, (∀ v ∈ vs, v.fvarRange ≤ d) →
      ∀ (e : Expr md) (k : Nat), e.fvarRange ≤ d → (e.instantiateList vs k).fvarRange ≤ d
  | [], _, e, k, he => by rw [Expr.instantiateList_nil]; exact he
  | v :: rest, hvs, e, k, he => by
    rw [Expr.instantiateList_cons]
    exact fvarRange_inst1_le (hvs v (List.mem_cons_self ..)) _ k
      (fvarRange_instList_le (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) e (k + 1) he)

private theorem isFvarChain_no_blp_fvarRange {md : Mode} {d : Nat} :
    ∀ {xs : List (Expr md)}, IsFvarChain d xs →
      ∀ x ∈ xs, exprHasBLP x = false ∧ x.fvarRange ≤ d + xs.length
  | [], _, _, hm => nomatch hm
  | x :: rest, hch, y, hy => by
    obtain ⟨⟨ty, rfl⟩, hrest⟩ := hch
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨rfl, by simp [Expr.fvarRange]; omega⟩
    · obtain ⟨h1, h2⟩ := isFvarChain_no_blp_fvarRange hrest y hmem
      exact ⟨h1, by simp; omega⟩

private theorem annot_instList_of_no_blp {md : Mode} {d : Nat} {xs : List (Expr md)}
    (hch : IsFvarChain d xs) {e : Expr md} (hblp : exprHasBLP e = false) (hfv : e.fvarRange ≤ d) :
    Annot (d + xs.length) (e.instantiateList xs 0) (e.instantiateList xs 0) :=
  annot_refl_of_no_blp
    (exprHasBLP_instList (fun x hx => (isFvarChain_no_blp_fvarRange hch x hx).1) e 0 hblp)
    (fvarRange_instList_le (fun x hx => (isFvarChain_no_blp_fvarRange hch x hx).2) e 0
      (Nat.le_trans hfv (Nat.le_add_right _ _)))

private theorem step_annotatePisLeafCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : AnnotCachedSound env ctx fuel) :
    ∀ pre d k orig canReuse t fvsRev stk c out ch c',
      HAnnotTeleInv env true d k orig canReuse t fvsRev stk → c.Ok env →
      annotatePisLeafCached (fuel + 1) ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
      (ch = false → out = orig) ∧ c'.Ok env := by
  intro pre d k orig canReuse t fvsRev stk c out ch c' hinv hc h
  unfold annotatePisLeafCached at h
  have hcl0 := allBVarClosed_of_fvarChain hinv.chain
  obtain ⟨htOpenW, htOpenE, hc0⟩ := CheckCache.instListClosedC_spec hc hinv.tW
    (fun s hs => (hinv.fvsOk s hs).1) hcl0 0
  have htOpenC : (c.instListClosedC t fvsRev 0).val.toExpr.constsResolve env = true := by
    rw [htOpenE]
    exact constsResolve_instantiateList _ t.toExpr 0 hinv.tC (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hinv.fvsOk s hs).2)
  by_cases hfast : (!HExpr.hasBLP t && (!HExpr.hasLit t || (ctx.hasNat && ctx.hasStr)) &&
      Nat.ble (HExpr.fvarBound t) d && Nat.ble (HExpr.bvarBound t) k) = true
  · rw [ite_eq_left hfast] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfast
    have htBlp : exprHasBLP t.toExpr = false := by rw [← hinv.tW.hasBLP_eq]; exact hfast.1.1.1
    have htFv : t.toExpr.fvarRange ≤ d :=
      Nat.le_trans (fvarRange_le_fvarBoundDeep _) (hinv.tW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hfast.1.2)
    have hlm : (fvsRev.map HExpr.toExpr).length = k := by rw [List.length_map, hinv.fvsLen]
    have hclose : (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0).abstractRange d k 0 = t.toExpr := by
      rw [← hlm]; exact abstractRange_instantiateList_fvarChain hinv.chain t.toExpr 0 htFv (by have := hinv.tBvar; omega)
    have hAnnotOpen : Annot (d + k) (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
        (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
      rw [← hlm]; exact annot_instList_of_no_blp hinv.chain htBlp htFv
    have hwrapT : ∀ pw?, Annot d orig.toExpr (hAnnotBindersOutExpr true d pw? stk (k - 1) t.toExpr) := fun pw? => by
      have hA := hinv.wrap _ pw? hAnnotOpen; rw [hclose] at hA; exact hA
    have hfastPw : ∀ (pw : PropWhen) (cEnd : CheckCache md), cEnd.Ok env →
        (if canReuse && hAnnotBindersPwUnchanged stk pw then HAnnotRes.ok orig false cEnd
         else
           HAnnotRes.ok (hAnnotBindersOutC true d (some pw) stk (k - 1) t cEnd).val true
             (hAnnotBindersOutC true d (some pw) stk (k - 1) t cEnd).cache) = .ok out ch c' →
        out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
        (ch = false → out = orig) ∧ c'.Ok env := by
      intro pw cEnd hcEnd hpw
      by_cases hre : (canReuse && hAnnotBindersPwUnchanged stk pw) = true
      · rw [ite_eq_left hre] at hpw; cases hpw
        simp only [Bool.and_eq_true] at hre
        have hA := hwrapT (some pw)
        have hEq := (hinv.reuse hre.1).2 (some pw) (Or.inr ⟨pw, rfl, hre.2⟩)
        rw [hclose] at hEq; rw [hEq] at hA
        exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hcEnd⟩
      · rw [ite_eq_right hre] at hpw
        obtain ⟨hoW, hoE, hoC, hc4⟩ := hAnnotBindersOutC_spec true d stk (some pw) (k - 1) t cEnd hinv.stkOk hinv.tW hinv.tC hcEnd
        cases hpw
        exact ⟨hoW, hoC, by rw [hoE]; exact hwrapT (some pw), (fun hf => nomatch hf), hc4⟩
    cases pre with
    | true =>
      simp only [↓reduceIte] at h
      by_cases hre : canReuse = true
      · rw [ite_eq_left hre] at h; cases h
        have hA := hwrapT none
        have hEq := (hinv.reuse hre).2 none (Or.inl rfl)
        rw [hclose] at hEq; rw [hEq] at hA
        exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hc⟩
      · rw [ite_eq_right hre] at h
        obtain ⟨hoW, hoE, hoC, hc3⟩ := hAnnotBindersOutC_spec true d stk none (k - 1) t c hinv.stkOk hinv.tW hinv.tC hc
        cases h
        exact ⟨hoW, hoC, by rw [hoE]; exact hwrapT none, (fun hf => nomatch hf), hc3⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i pw _; exact hfastPw pw c hc h
      · cases hsb : inferIOCached fuel ctx (d + k) (c.instListClosedC t fvsRev 0).val
            (c.instListClosedC t fvsRev 0).cache with
        | err => simp only [hsb] at h; exact nomatch h
        | ok sb c2 =>
          simp only [hsb] at h
          obtain ⟨hsbW, hsbC, _, hc2⟩ := inferIOCached_sound hfa hwf hrc hnop htOpenW htOpenC hc0 hsb
          cases hwb : whnfCached fuel ctx (d + k) sb c2 with
          | err => simp only [hwb] at h; exact nomatch h
          | ok wb c3 =>
            simp only [hwb] at h
            obtain ⟨_, _, _, _, hc3⟩ := whnfCached_sound hfa hwf hrc hnop hsbW hsbC hc2 hwb
            cases hsv : hExprAsSort? wb with
            | none => simp only [hsv] at h; exact nomatch h
            | some v =>
              simp only [hsv] at h
              exact hfastPw (Level.zeronessOf v) c3 hc3 h
  · rw [ite_eq_right hfast] at h
    cases hleaf : annotateGoCached fuel ctx pre (d + k)
        (c.instListClosedC t fvsRev 0).val (c.instListClosedC t fvsRev 0).cache with
    | err => simp only [hleaf] at h; exact nomatch h
    | ok leaf' leafCh c1 =>
      simp only [hleaf] at h
      obtain ⟨hleafW, hleafC, hleafA, hleafCh, hc1⟩ := ih.annotateGo pre (d + k) _ _ leaf' leafCh c1 htOpenW htOpenC hc0 hleaf
      cases pre with
      | true =>
        simp only [↓reduceIte] at h
        by_cases hre : (canReuse && !leafCh) = true
        · rw [ite_eq_left hre] at h; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hre
          have hEq : leaf' = (c.instListClosedC t fvsRev 0).val := hleafCh hre.2
          have hA := hinv.wrap leaf'.toExpr none (htOpenE ▸ hleafA)
          rw [hEq, htOpenE, (hinv.reuse hre.1).2 none (Or.inl rfl)] at hA
          exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hc1⟩
        · rw [ite_eq_right hre] at h
          obtain ⟨hcurW, hcurE, hc2⟩ := CheckCache.abstractRangeC_spec hc1 hleafW d k 0
          have hcurC : (c1.abstractRangeC leaf' d k 0).val.toExpr.constsResolve env = true := by
            rw [hcurE]; exact constsResolve_abstractRange d k leaf'.toExpr 0 hleafC
          obtain ⟨hoW, hoE, hoC, hc3⟩ := hAnnotBindersOutC_spec true d stk none (k - 1) _ _ hinv.stkOk hcurW hcurC hc2
          cases h
          have hA := hinv.wrap leaf'.toExpr none (htOpenE ▸ hleafA)
          exact ⟨hoW, hoC, by rw [hoE, hcurE]; exact hA, (fun hf => nomatch hf), hc3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases match_annotPW_eq h with ⟨_, h⟩ | ⟨pw, c2, hpwS, h⟩
        · exact nomatch h
        · have hc2 := annot_pwStep_pi_ok hfa hwf hrc hnop hleafW hleafC hc1 hpwS
          by_cases hre : (canReuse && !leafCh && hAnnotBindersPwUnchanged stk pw) = true
          · rw [ite_eq_left hre] at h; cases h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hre
            have hEq : leaf' = (c.instListClosedC t fvsRev 0).val := hleafCh hre.1.2
            have hA := hinv.wrap leaf'.toExpr (some pw) (htOpenE ▸ hleafA)
            rw [hEq, htOpenE, (hinv.reuse hre.1.1).2 (some pw) (Or.inr ⟨pw, rfl, hre.2⟩)] at hA
            exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hc2⟩
          · rw [ite_eq_right hre] at h
            obtain ⟨hcurW, hcurE, hc3⟩ := CheckCache.abstractRangeC_spec hc2 hleafW d k 0
            have hcurC : (c2.abstractRangeC leaf' d k 0).val.toExpr.constsResolve env = true := by
              rw [hcurE]; exact constsResolve_abstractRange d k leaf'.toExpr 0 hleafC
            obtain ⟨hoW, hoE, hoC, hc4⟩ := hAnnotBindersOutC_spec true d stk (some pw) (k - 1) _ _ hinv.stkOk hcurW hcurC hc3
            cases h
            have hA := hinv.wrap leaf'.toExpr (some pw) (htOpenE ▸ hleafA)
            exact ⟨hoW, hoC, by rw [hoE, hcurE]; exact hA, (fun hf => nomatch hf), hc4⟩

private theorem step_annotatePisCached (ih : AnnotCachedSound env ctx fuel) :
    ∀ pre d k orig canReuse t fvsRev stk c out ch c',
      HAnnotTeleInv env true d k orig canReuse t fvsRev stk → c.Ok env →
      annotatePisCached (fuel + 1) ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
      (ch = false → out = orig) ∧ c'.Ok env := by
  intro pre d k orig canReuse t fvsRev stk c out ch c' hinv hc h
  unfold annotatePisCached at h
  by_cases hth : (!pre && !hIsSmallMeta t.metaW && Nat.beq (HExpr.bvarBound t) 0 && c.annotC.contains t) = true
  · rw [ite_eq_left hth] at h
    exact ih.annotatePisLeaf pre d k orig canReuse t fvsRev stk c out ch c' hinv hc h
  · rw [ite_eq_right hth] at h
    cases t with
    | forallE _ _ ty body mb =>
      obtain ⟨htyW, hbdW⟩ := hinv.tW.inv_forallE
      have htC := hinv.tC
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at htC
      have hcl0 := allBVarClosed_of_fvarChain hinv.chain
      obtain ⟨htyOpenW, htyOpenE, hc0⟩ := CheckCache.instListClosedC_spec hc htyW
        (fun s hs => (hinv.fvsOk s hs).1) hcl0 0
      have htyOpenC : (c.instListClosedC ty fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [htyOpenE]
        exact constsResolve_instantiateList _ ty.toExpr 0 htC.1 (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hinv.fvsOk s hs).2)
      cases hty' : annotateGoCached fuel ctx pre (d + k)
          (c.instListClosedC ty fvsRev 0).val (c.instListClosedC ty fvsRev 0).cache with
      | err => simp only [hty'] at h; exact nomatch h
      | ok ty' chTy c1 =>
        simp only [hty'] at h
        obtain ⟨hty'W, hty'C, htyA, hchTy, hc1⟩ := ih.annotateGo pre (d + k) _ _ ty' chTy c1 htyOpenW htyOpenC hc0 hty'
        obtain ⟨hfvEq, hc2⟩ := CheckCache.internFVarC_spec hc1 (d + k) hty'W
        have hfvW : (c1.internFVarC (d + k) ty').val.Wf := by rw [hfvEq]; exact .fvar (d + k) hty'W
        have hfvE : (c1.internFVarC (d + k) ty').val.toExpr = .fvar (d + k) ty'.toExpr := by
          rw [hfvEq, HExpr.toExpr_mkFVar]
        have hfvC : (c1.internFVarC (d + k) ty').val.toExpr.constsResolve env = true := by
          rw [hfvE]; exact hty'C
        have hinv' := hinv.step rfl hbdW htC.2 hty'W hty'C (htyOpenE ▸ htyA)
          (fun hf => by rw [hchTy hf, htyOpenE]) hfvW hfvE hfvC
        exact ih.annotatePis pre d (k + 1) orig (canReuse && !chTy) body _ _ _ out ch c' hinv' hc2 h
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      exact ih.annotatePisLeaf pre d k orig canReuse _ fvsRev stk c out ch c' hinv hc h

private theorem step_annotateLamsLeafCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : AnnotCachedSound env ctx fuel) :
    ∀ pre d k orig canReuse t fvsRev stk c out ch c',
      HAnnotTeleInv env false d k orig canReuse t fvsRev stk → c.Ok env →
      annotateLamsLeafCached (fuel + 1) ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
      (ch = false → out = orig) ∧ c'.Ok env := by
  intro pre d k orig canReuse t fvsRev stk c out ch c' hinv hc h
  unfold annotateLamsLeafCached at h
  have hcl0 := allBVarClosed_of_fvarChain hinv.chain
  obtain ⟨htOpenW, htOpenE, hc0⟩ := CheckCache.instListClosedC_spec hc hinv.tW
    (fun s hs => (hinv.fvsOk s hs).1) hcl0 0
  have htOpenC : (c.instListClosedC t fvsRev 0).val.toExpr.constsResolve env = true := by
    rw [htOpenE]
    exact constsResolve_instantiateList _ t.toExpr 0 hinv.tC (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hinv.fvsOk s hs).2)
  by_cases hfast : (!HExpr.hasBLP t && (!HExpr.hasLit t || (ctx.hasNat && ctx.hasStr)) &&
      Nat.ble (HExpr.fvarBound t) d && Nat.ble (HExpr.bvarBound t) k) = true
  · rw [ite_eq_left hfast] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfast
    have htBlp : exprHasBLP t.toExpr = false := by rw [← hinv.tW.hasBLP_eq]; exact hfast.1.1.1
    have htFv : t.toExpr.fvarRange ≤ d :=
      Nat.le_trans (fvarRange_le_fvarBoundDeep _) (hinv.tW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hfast.1.2)
    have hlm : (fvsRev.map HExpr.toExpr).length = k := by rw [List.length_map, hinv.fvsLen]
    have hclose : (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0).abstractRange d k 0 = t.toExpr := by
      rw [← hlm]; exact abstractRange_instantiateList_fvarChain hinv.chain t.toExpr 0 htFv (by have := hinv.tBvar; omega)
    have hAnnotOpen : Annot (d + k) (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0)
        (t.toExpr.instantiateList (fvsRev.map HExpr.toExpr) 0) := by
      rw [← hlm]; exact annot_instList_of_no_blp hinv.chain htBlp htFv
    have hwrapT : ∀ pw?, Annot d orig.toExpr (hAnnotBindersOutExpr false d pw? stk (k - 1) t.toExpr) := fun pw? => by
      have hA := hinv.wrap _ pw? hAnnotOpen; rw [hclose] at hA; exact hA
    have hfastPw : ∀ (pw : PropWhen) (cEnd : CheckCache md), cEnd.Ok env →
        (if canReuse && hAnnotBindersPwUnchanged stk pw then HAnnotRes.ok orig false cEnd
         else
           HAnnotRes.ok (hAnnotBindersOutC false d (some pw) stk (k - 1) t cEnd).val true
             (hAnnotBindersOutC false d (some pw) stk (k - 1) t cEnd).cache) = .ok out ch c' →
        out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
        (ch = false → out = orig) ∧ c'.Ok env := by
      intro pw cEnd hcEnd hpw
      by_cases hre : (canReuse && hAnnotBindersPwUnchanged stk pw) = true
      · rw [ite_eq_left hre] at hpw; cases hpw
        simp only [Bool.and_eq_true] at hre
        have hA := hwrapT (some pw)
        have hEq := (hinv.reuse hre.1).2 (some pw) (Or.inr ⟨pw, rfl, hre.2⟩)
        rw [hclose] at hEq; rw [hEq] at hA
        exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hcEnd⟩
      · rw [ite_eq_right hre] at hpw
        obtain ⟨hoW, hoE, hoC, hc4⟩ := hAnnotBindersOutC_spec false d stk (some pw) (k - 1) t cEnd hinv.stkOk hinv.tW hinv.tC hcEnd
        cases hpw
        exact ⟨hoW, hoC, by rw [hoE]; exact hwrapT (some pw), (fun hf => nomatch hf), hc4⟩
    cases pre with
    | true =>
      simp only [↓reduceIte] at h
      by_cases hre : canReuse = true
      · rw [ite_eq_left hre] at h; cases h
        have hA := hwrapT none
        have hEq := (hinv.reuse hre).2 none (Or.inl rfl)
        rw [hclose] at hEq; rw [hEq] at hA
        exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hc⟩
      · rw [ite_eq_right hre] at h
        obtain ⟨hoW, hoE, hoC, hc3⟩ := hAnnotBindersOutC_spec false d stk none (k - 1) t c hinv.stkOk hinv.tW hinv.tC hc
        cases h
        exact ⟨hoW, hoC, by rw [hoE]; exact hwrapT none, (fun hf => nomatch hf), hc3⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i pw _; exact hfastPw pw c hc h
      · cases hbt : inferIOCached fuel ctx (d + k) (c.instListClosedC t fvsRev 0).val
            (c.instListClosedC t fvsRev 0).cache with
        | err => simp only [hbt] at h; exact nomatch h
        | ok bt c2 =>
          simp only [hbt] at h
          obtain ⟨hbtW, hbtC, _, hc2⟩ := inferIOCached_sound hfa hwf hrc hnop htOpenW htOpenC hc0 hbt
          rcases match_annotPW_eq h with ⟨_, h⟩ | ⟨pw, c4, hpwS, h⟩
          · exact nomatch h
          · exact hfastPw pw c4 (annot_pwStep_pi_ok hfa hwf hrc hnop hbtW hbtC hc2 hpwS) h
  · rw [ite_eq_right hfast] at h
    cases hleaf : annotateGoCached fuel ctx pre (d + k)
        (c.instListClosedC t fvsRev 0).val (c.instListClosedC t fvsRev 0).cache with
    | err => simp only [hleaf] at h; exact nomatch h
    | ok leaf' leafCh c1 =>
      simp only [hleaf] at h
      obtain ⟨hleafW, hleafC, hleafA, hleafCh, hc1⟩ := ih.annotateGo pre (d + k) _ _ leaf' leafCh c1 htOpenW htOpenC hc0 hleaf
      cases pre with
      | true =>
        simp only [↓reduceIte] at h
        by_cases hre : (canReuse && !leafCh) = true
        · rw [ite_eq_left hre] at h; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hre
          have hEq : leaf' = (c.instListClosedC t fvsRev 0).val := hleafCh hre.2
          have hA := hinv.wrap leaf'.toExpr none (htOpenE ▸ hleafA)
          rw [hEq, htOpenE, (hinv.reuse hre.1).2 none (Or.inl rfl)] at hA
          exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hc1⟩
        · rw [ite_eq_right hre] at h
          obtain ⟨hcurW, hcurE, hc2⟩ := CheckCache.abstractRangeC_spec hc1 hleafW d k 0
          have hcurC : (c1.abstractRangeC leaf' d k 0).val.toExpr.constsResolve env = true := by
            rw [hcurE]; exact constsResolve_abstractRange d k leaf'.toExpr 0 hleafC
          obtain ⟨hoW, hoE, hoC, hc3⟩ := hAnnotBindersOutC_spec false d stk none (k - 1) _ _ hinv.stkOk hcurW hcurC hc2
          cases h
          have hA := hinv.wrap leaf'.toExpr none (htOpenE ▸ hleafA)
          exact ⟨hoW, hoC, by rw [hoE, hcurE]; exact hA, (fun hf => nomatch hf), hc3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases match_annotPW_eq h with ⟨_, h⟩ | ⟨pw, c2, hpwS, h⟩
        · exact nomatch h
        · have hc2 := annot_pwStep_lam_ok hfa hwf hrc hnop hleafW hleafC hc1 hpwS
          by_cases hre : (canReuse && !leafCh && hAnnotBindersPwUnchanged stk pw) = true
          · rw [ite_eq_left hre] at h; cases h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hre
            have hEq : leaf' = (c.instListClosedC t fvsRev 0).val := hleafCh hre.1.2
            have hA := hinv.wrap leaf'.toExpr (some pw) (htOpenE ▸ hleafA)
            rw [hEq, htOpenE, (hinv.reuse hre.1.1).2 (some pw) (Or.inr ⟨pw, rfl, hre.2⟩)] at hA
            exact ⟨hinv.origW, hinv.origC, hA, fun _ => rfl, hc2⟩
          · rw [ite_eq_right hre] at h
            obtain ⟨hcurW, hcurE, hc3⟩ := CheckCache.abstractRangeC_spec hc2 hleafW d k 0
            have hcurC : (c2.abstractRangeC leaf' d k 0).val.toExpr.constsResolve env = true := by
              rw [hcurE]; exact constsResolve_abstractRange d k leaf'.toExpr 0 hleafC
            obtain ⟨hoW, hoE, hoC, hc4⟩ := hAnnotBindersOutC_spec false d stk (some pw) (k - 1) _ _ hinv.stkOk hcurW hcurC hc3
            cases h
            have hA := hinv.wrap leaf'.toExpr (some pw) (htOpenE ▸ hleafA)
            exact ⟨hoW, hoC, by rw [hoE, hcurE]; exact hA, (fun hf => nomatch hf), hc4⟩

private theorem step_annotateLamsCached (ih : AnnotCachedSound env ctx fuel) :
    ∀ pre d k orig canReuse t fvsRev stk c out ch c',
      HAnnotTeleInv env false d k orig canReuse t fvsRev stk → c.Ok env →
      annotateLamsCached (fuel + 1) ctx pre d k orig canReuse t fvsRev stk c = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d orig.toExpr out.toExpr ∧
      (ch = false → out = orig) ∧ c'.Ok env := by
  intro pre d k orig canReuse t fvsRev stk c out ch c' hinv hc h
  unfold annotateLamsCached at h
  by_cases hth : (!pre && !hIsSmallMeta t.metaW && Nat.beq (HExpr.bvarBound t) 0 && c.annotC.contains t) = true
  · rw [ite_eq_left hth] at h
    exact ih.annotateLamsLeaf pre d k orig canReuse t fvsRev stk c out ch c' hinv hc h
  · rw [ite_eq_right hth] at h
    cases t with
    | lam _ _ ty body mb =>
      obtain ⟨htyW, hbdW⟩ := hinv.tW.inv_lam
      have htC := hinv.tC
      simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at htC
      have hcl0 := allBVarClosed_of_fvarChain hinv.chain
      obtain ⟨htyOpenW, htyOpenE, hc0⟩ := CheckCache.instListClosedC_spec hc htyW
        (fun s hs => (hinv.fvsOk s hs).1) hcl0 0
      have htyOpenC : (c.instListClosedC ty fvsRev 0).val.toExpr.constsResolve env = true := by
        rw [htyOpenE]
        exact constsResolve_instantiateList _ ty.toExpr 0 htC.1 (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hinv.fvsOk s hs).2)
      cases hty' : annotateGoCached fuel ctx pre (d + k)
          (c.instListClosedC ty fvsRev 0).val (c.instListClosedC ty fvsRev 0).cache with
      | err => simp only [hty'] at h; exact nomatch h
      | ok ty' chTy c1 =>
        simp only [hty'] at h
        obtain ⟨hty'W, hty'C, htyA, hchTy, hc1⟩ := ih.annotateGo pre (d + k) _ _ ty' chTy c1 htyOpenW htyOpenC hc0 hty'
        obtain ⟨hfvEq, hc2⟩ := CheckCache.internFVarC_spec hc1 (d + k) hty'W
        have hfvW : (c1.internFVarC (d + k) ty').val.Wf := by rw [hfvEq]; exact .fvar (d + k) hty'W
        have hfvE : (c1.internFVarC (d + k) ty').val.toExpr = .fvar (d + k) ty'.toExpr := by
          rw [hfvEq, HExpr.toExpr_mkFVar]
        have hfvC : (c1.internFVarC (d + k) ty').val.toExpr.constsResolve env = true := by
          rw [hfvE]; exact hty'C
        have hinv' := hinv.step rfl hbdW htC.2 hty'W hty'C (htyOpenE ▸ htyA)
          (fun hf => by rw [hchTy hf, htyOpenE]) hfvW hfvE hfvC
        exact ih.annotateLams pre d (k + 1) orig (canReuse && !chTy) body _ _ _ out ch c' hinv' hc2 h
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      exact ih.annotateLamsLeaf pre d k orig canReuse _ fvsRev stk c out ch c' hinv hc h

private theorem step_annotateStepCached
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (ih : AnnotCachedSound env ctx fuel) :
    ∀ pre d e c out ch c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      annotateStepCached (fuel + 1) ctx pre d e c = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d e.toExpr out.toExpr ∧
      (ch = false → out = e) ∧ c'.Ok env := by
  intro pre d e c out ch c' heW heC hc h
  unfold annotateStepCached at h
  cases e with
  | app hh mm f a =>
    obtain ⟨hfW, haW⟩ := heW.inv_app
    have heC0 := heC
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases hf' : annotateGoCached fuel ctx pre d f c with
    | err => simp only [hf'] at h; exact nomatch h
    | ok f' chF c1 =>
      simp only [hf'] at h
      obtain ⟨hf'W, hf'C, hfA, hchF, hc1⟩ := ih.annotateGo pre d f c f' chF c1 hfW heC.1 hc hf'
      cases ha' : annotateGoCached fuel ctx pre d a c1 with
      | err => simp only [ha'] at h; exact nomatch h
      | ok a' chA c2 =>
        simp only [ha'] at h
        obtain ⟨ha'W, ha'C, haA, hchA, hc2⟩ := ih.annotateGo pre d a c1 a' chA c2 haW heC.2 hc1 ha'
        by_cases hnc : (!chF && !chA) = true
        · rw [ite_eq_left hnc] at h; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
          rw [hchF hnc.1] at hfA; rw [hchA hnc.2] at haA
          exact ⟨heW, heC0, .app hfA haA, fun _ => rfl, hc2⟩
        · rw [ite_eq_right hnc] at h
          obtain ⟨hresEq, hc3⟩ := CheckCache.internAppC_spec hc2 hf'W ha'W
          cases h
          refine ⟨by rw [hresEq]; exact .app hf'W ha'W, ?_, ?_, (fun hf => nomatch hf), hc3⟩
          · rw [hresEq, HExpr.toExpr_mkApp]; simp only [Expr.constsResolve, hf'C, ha'C, Bool.and_self]
          · rw [hresEq, HExpr.toExpr_mkApp]; exact .app hfA haA
  | forallE hh mm ty body mb =>
    dsimp only at h
    obtain ⟨htyW, hbdW⟩ := heW.inv_forallE
    have heC0 := heC
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    by_cases hbb : Nat.beq (HExpr.bvarBound (.forallE hh mm ty body mb)) 0 = true
    · rw [ite_eq_left hbb] at h
      cases hty' : annotateGoCached fuel ctx pre d ty c with
      | err => simp only [hty'] at h; exact nomatch h
      | ok ty' chTy c1 =>
        simp only [hty'] at h
        obtain ⟨hty'W, hty'C, htyA, hchTy, hc1⟩ := ih.annotateGo pre d ty c ty' chTy c1 htyW heC.1 hc hty'
        obtain ⟨hfvEq, hc2⟩ := CheckCache.internFVarC_spec hc1 d hty'W
        have hfvW : (c1.internFVarC d ty').val.Wf := by rw [hfvEq]; exact .fvar d hty'W
        have hfvE : (c1.internFVarC d ty').val.toExpr = .fvar d ty'.toExpr := by rw [hfvEq, HExpr.toExpr_mkFVar]
        have hfvC : (c1.internFVarC d ty').val.toExpr.constsResolve env = true := by rw [hfvE]; exact hty'C
        have hbb0 : (HExpr.forallE hh mm ty body mb).toExpr.bvarBound = 0 :=
          heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
        have hinv := HAnnotTeleInv.init (isForall := true) heW heC0 rfl hbb0 hbdW heC.2 hty'W hty'C htyA hchTy hfvW hfvE hfvC
        exact ih.annotatePis pre d 1 (.forallE hh mm ty body mb) _ body _ _ _ out ch c' hinv hc2 h
    · rw [ite_eq_right hbb] at h
      cases hty' : annotateGoCached fuel ctx pre d ty c with
      | err => simp only [hty'] at h; exact nomatch h
      | ok ty' chTy c1 =>
        simp only [hty'] at h
        obtain ⟨hty'W, hty'C, htyA, _, hc1⟩ := ih.annotateGo pre d ty c ty' chTy c1 htyW heC.1 hc hty'
        obtain ⟨hfvEq, hc10⟩ := CheckCache.internFVarC_spec hc1 d hty'W
        have hfvW : (c1.internFVarC d ty').val.Wf := by rw [hfvEq]; exact .fvar d hty'W
        have hfvE : (c1.internFVarC d ty').val.toExpr = .fvar d ty'.toExpr := by rw [hfvEq, HExpr.toExpr_mkFVar]
        obtain ⟨hboW, hboE, hc1a⟩ := CheckCache.inst1C_spec hc10 hbdW hfvW 0
        have hboC : ((c1.internFVarC d ty').cache.inst1C body (c1.internFVarC d ty').val 0).val.toExpr.constsResolve env = true := by
          rw [hboE, hfvE]
          have h1 := constsResolve_instantiateList [.fvar d ty'.toExpr] body.toExpr 0 heC.2
            (fun x hx => by simp at hx; subst hx; exact hty'C)
          simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
        cases hbd' : annotateGoCached fuel ctx pre (d + 1)
            ((c1.internFVarC d ty').cache.inst1C body (c1.internFVarC d ty').val 0).val
            ((c1.internFVarC d ty').cache.inst1C body (c1.internFVarC d ty').val 0).cache with
        | err => simp only [hbd'] at h; exact nomatch h
        | ok body' _ c2 =>
          simp only [hbd'] at h
          obtain ⟨hbd'W, hbd'C, hbdA, _, hc2⟩ := ih.annotateGo pre (d + 1) _ _ body' _ c2 hboW hboC hc1a hbd'
          rcases match_annotPW_eq h with ⟨_, h⟩ | ⟨pw, c3, hpwS, h⟩
          · exact nomatch h
          · have hc3 : c3.Ok env := by
              by_cases hskip : (pre || pwWritten mb.pw) = true
              · rw [ite_eq_left hskip] at hpwS; cases hpwS; exact hc2
              · rw [ite_eq_right hskip] at hpwS
                exact annot_pwStep_pi_ok hfa hwf hrc hnop hbd'W hbd'C hc2 hpwS
            obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstract1C_spec hc3 hbd'W d 0
            obtain ⟨hresEq, hc5⟩ := CheckCache.internForallEC_spec hc4 { mb with pw } hty'W habsW
            cases h
            have habsC : (c3.abstract1C body' d 0).val.toExpr.constsResolve env = true := by
              rw [habsE]; exact constsResolve_abstract1 d body'.toExpr 0 hbd'C
            refine ⟨by rw [hresEq]; exact .forallE _ hty'W habsW, ?_, ?_, (fun hf => nomatch hf), hc5⟩
            · rw [hresEq, HExpr.toExpr_mkForallE]; simp only [Expr.constsResolve, hty'C, habsC, Bool.and_self]
            · rw [hresEq, HExpr.toExpr_mkForallE, habsE]; rw [hboE, hfvE] at hbdA
              exact .forallE htyA hbdA
  | lam hh mm ty body mb =>
    dsimp only at h
    obtain ⟨htyW, hbdW⟩ := heW.inv_lam
    have heC0 := heC
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    by_cases hbb : Nat.beq (HExpr.bvarBound (.lam hh mm ty body mb)) 0 = true
    · rw [ite_eq_left hbb] at h
      cases hty' : annotateGoCached fuel ctx pre d ty c with
      | err => simp only [hty'] at h; exact nomatch h
      | ok ty' chTy c1 =>
        simp only [hty'] at h
        obtain ⟨hty'W, hty'C, htyA, hchTy, hc1⟩ := ih.annotateGo pre d ty c ty' chTy c1 htyW heC.1 hc hty'
        obtain ⟨hfvEq, hc2⟩ := CheckCache.internFVarC_spec hc1 d hty'W
        have hfvW : (c1.internFVarC d ty').val.Wf := by rw [hfvEq]; exact .fvar d hty'W
        have hfvE : (c1.internFVarC d ty').val.toExpr = .fvar d ty'.toExpr := by rw [hfvEq, HExpr.toExpr_mkFVar]
        have hfvC : (c1.internFVarC d ty').val.toExpr.constsResolve env = true := by rw [hfvE]; exact hty'C
        have hbb0 : (HExpr.lam hh mm ty body mb).toExpr.bvarBound = 0 :=
          heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
        have hinv := HAnnotTeleInv.init (isForall := false) heW heC0 rfl hbb0 hbdW heC.2 hty'W hty'C htyA hchTy hfvW hfvE hfvC
        exact ih.annotateLams pre d 1 (.lam hh mm ty body mb) _ body _ _ _ out ch c' hinv hc2 h
    · rw [ite_eq_right hbb] at h
      cases hty' : annotateGoCached fuel ctx pre d ty c with
      | err => simp only [hty'] at h; exact nomatch h
      | ok ty' chTy c1 =>
        simp only [hty'] at h
        obtain ⟨hty'W, hty'C, htyA, _, hc1⟩ := ih.annotateGo pre d ty c ty' chTy c1 htyW heC.1 hc hty'
        obtain ⟨hfvEq, hc10⟩ := CheckCache.internFVarC_spec hc1 d hty'W
        have hfvW : (c1.internFVarC d ty').val.Wf := by rw [hfvEq]; exact .fvar d hty'W
        have hfvE : (c1.internFVarC d ty').val.toExpr = .fvar d ty'.toExpr := by rw [hfvEq, HExpr.toExpr_mkFVar]
        obtain ⟨hboW, hboE, hc1a⟩ := CheckCache.inst1C_spec hc10 hbdW hfvW 0
        have hboC : ((c1.internFVarC d ty').cache.inst1C body (c1.internFVarC d ty').val 0).val.toExpr.constsResolve env = true := by
          rw [hboE, hfvE]
          have h1 := constsResolve_instantiateList [.fvar d ty'.toExpr] body.toExpr 0 heC.2
            (fun x hx => by simp at hx; subst hx; exact hty'C)
          simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
        cases hbd' : annotateGoCached fuel ctx pre (d + 1)
            ((c1.internFVarC d ty').cache.inst1C body (c1.internFVarC d ty').val 0).val
            ((c1.internFVarC d ty').cache.inst1C body (c1.internFVarC d ty').val 0).cache with
        | err => simp only [hbd'] at h; exact nomatch h
        | ok body' _ c2 =>
          simp only [hbd'] at h
          obtain ⟨hbd'W, hbd'C, hbdA, _, hc2⟩ := ih.annotateGo pre (d + 1) _ _ body' _ c2 hboW hboC hc1a hbd'
          rcases match_annotPW_eq h with ⟨_, h⟩ | ⟨pw, c3, hpwS, h⟩
          · exact nomatch h
          · have hc3 : c3.Ok env := by
              by_cases hskip : (pre || pwWritten mb.pw) = true
              · rw [ite_eq_left hskip] at hpwS; cases hpwS; exact hc2
              · rw [ite_eq_right hskip] at hpwS
                exact annot_pwStep_lam_ok hfa hwf hrc hnop hbd'W hbd'C hc2 hpwS
            obtain ⟨habsW, habsE, hc4⟩ := CheckCache.abstract1C_spec hc3 hbd'W d 0
            obtain ⟨hresEq, hc5⟩ := CheckCache.internLamC_spec hc4 { mb with pw } hty'W habsW
            cases h
            have habsC : (c3.abstract1C body' d 0).val.toExpr.constsResolve env = true := by
              rw [habsE]; exact constsResolve_abstract1 d body'.toExpr 0 hbd'C
            refine ⟨by rw [hresEq]; exact .lam _ hty'W habsW, ?_, ?_, (fun hf => nomatch hf), hc5⟩
            · rw [hresEq, HExpr.toExpr_mkLam]; simp only [Expr.constsResolve, hty'C, habsC, Bool.and_self]
            · rw [hresEq, HExpr.toExpr_mkLam, habsE]; rw [hboE, hfvE] at hbdA
              exact .lam htyA hbdA
  | letE _ _ ty v b _ =>
    obtain ⟨htyW, hvW, hbW⟩ := heW.inv_letE
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases hty' : annotateGoCached fuel ctx pre d ty c with
    | err => simp only [hty'] at h; exact nomatch h
    | ok ty' _ c1 =>
      simp only [hty'] at h
      obtain ⟨hty'W, hty'C, _, _, hc1⟩ := ih.annotateGo pre d ty c ty' _ c1 htyW heC.1.1 hc hty'
      cases hsty : inferCached fuel ctx d ty' c1 with
      | err => simp only [hsty] at h; exact nomatch h
      | ok sty c2 =>
        simp only [hsty] at h
        obtain ⟨hstyW, hstyC, _, hc2⟩ := inferCached_sound hfa hwf hrc hnop hty'W hty'C hc1 hsty
        cases hw : whnfCached fuel ctx d sty c2 with
        | err => simp only [hw] at h; exact nomatch h
        | ok w c3 =>
          simp only [hw] at h
          obtain ⟨_, _, _, _, hc3⟩ := whnfCached_sound hfa hwf hrc hnop hstyW hstyC hc2 hw
          cases hs : hExprAsSort? w with
          | none => simp only [hs] at h; exact nomatch h
          | some _ =>
            simp only [hs] at h
            cases hv' : annotateGoCached fuel ctx pre d v c3 with
            | err => simp only [hv'] at h; exact nomatch h
            | ok v' _ c4 =>
              simp only [hv'] at h
              obtain ⟨hv'W, hv'C, hvA, _, hc4⟩ := ih.annotateGo pre d v c3 v' _ c4 hvW heC.1.2 hc3 hv'
              cases htv : inferCached fuel ctx d v' c4 with
              | err => simp only [htv] at h; exact nomatch h
              | ok tv c5 =>
                simp only [htv] at h
                obtain ⟨htvW, htvC, _, hc5⟩ := inferCached_sound hfa hwf hrc hnop hv'W hv'C hc4 htv
                cases hde : defeqCached fuel ctx d true tv ty' c5 with
                | err => simp only [hde] at h; exact nomatch h
                | ok okd c6 =>
                  simp only [hde] at h
                  obtain ⟨hc6, _⟩ := defeqCached_sound hfa hwf hrc hnop htvW hty'W htvC hty'C hc5 hde
                  cases okd with
                  | false => exact nomatch h
                  | true =>
                    obtain ⟨hbSubW, hbSubE, hc7⟩ := CheckCache.inst1C_spec hc6 hbW hv'W 0
                    have hbSubC : (c6.inst1C b v' 0).val.toExpr.constsResolve env = true := by
                      rw [hbSubE]
                      have h1 := constsResolve_instantiateList [v'.toExpr] b.toExpr 0 heC.2
                        (fun x hx => by simp at hx; subst hx; exact hv'C)
                      simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h1
                    cases ho : annotateGoCached fuel ctx pre d (c6.inst1C b v' 0).val (c6.inst1C b v' 0).cache with
                    | err => simp only [ho] at h; exact nomatch h
                    | ok out0 _ c8 =>
                      simp only [ho] at h; cases h
                      obtain ⟨hoW, hoC, hbA, _, hc8⟩ := ih.annotateGo pre d _ _ out _ c' hbSubW hbSubC hc7 ho
                      rw [hbSubE] at hbA
                      exact ⟨hoW, hoC, .letE' hvA hbA, (fun hf => nomatch hf), hc8⟩
  | proj hh mm sn i pe =>
    have hpeW := heW.inv_proj
    have heC0 := heC
    simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at heC
    cases hpe' : annotateGoCached fuel ctx pre d pe c with
    | err => simp only [hpe'] at h; exact nomatch h
    | ok pe' chP c1 =>
      simp only [hpe'] at h
      obtain ⟨hpe'W, hpe'C, hpeA, hchP, hc1⟩ := ih.annotateGo pre d pe c pe' chP c1 hpeW heC.2 hc hpe'
      cases htpe : inferIOCached fuel ctx d pe' c1 with
      | err => simp only [htpe] at h; exact nomatch h
      | ok tpe c2 =>
        simp only [htpe] at h
        obtain ⟨htpeW, htpeC, _, hc2⟩ := inferIOCached_sound hfa hwf hrc hnop hpe'W hpe'C hc1 htpe
        cases hte : whnfCached fuel ctx d tpe c2 with
        | err => simp only [hte] at h; exact nomatch h
        | ok te c3 =>
          simp only [hte] at h
          obtain ⟨_, _, _, _, hc3⟩ := whnfCached_sound hfa hwf hrc hnop htpeW htpeC hc2 hte
          cases hhd : hExprAsConst? (hCollectAppSpineAcc te []).fn with
          | none => simp only [hhd] at h; exact nomatch h
          | some hd =>
            simp only [hhd] at h
            cases hfp : ctx.findProj? hd.name i with
            | none => simp only [hfp] at h; exact nomatch h
            | some entry =>
              simp only [hfp] at h
              by_cases hcond : (keyEqArr hd.name sn && Nat.beq (hCollectAppSpineAcc te []).args.length entry.numParams) = true
              · rw [ite_eq_left hcond] at h
                simp only [Bool.and_eq_true] at hcond
                have hsnEq : hd.name = sn := keyEqArr_sound hcond.1
                by_cases hnc : (!chP) = true
                · rw [ite_eq_left hnc] at h; cases h
                  simp only [Bool.not_eq_true'] at hnc
                  rw [hchP hnc] at hpeA
                  exact ⟨heW, heC0, .proj hpeA, fun _ => rfl, hc3⟩
                · rw [ite_eq_right hnc] at h
                  obtain ⟨hresEq, hc4⟩ := CheckCache.internProjC_spec hc3 hd.name i hpe'W
                  cases h
                  refine ⟨by rw [hresEq]; exact .proj _ _ hpe'W, ?_, ?_, (fun hf => nomatch hf), hc4⟩
                  · rw [hresEq, HExpr.toExpr_mkProj, hsnEq]; simp only [Expr.constsResolve, heC.1, hpe'C, Bool.and_self]
                  · rw [hresEq, HExpr.toExpr_mkProj]; exact .proj hpeA
              · rw [ite_eq_right hcond] at h; exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
    exact ih.annotateGo pre d _ c out ch c' heW heC hc h

private theorem step_annotateGoCached (ih : AnnotCachedSound env ctx fuel) :
    ∀ pre d e c out ch c', e.Wf → e.toExpr.constsResolve env = true → c.Ok env →
      annotateGoCached (fuel + 1) ctx pre d e c = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d e.toExpr out.toExpr ∧
      (ch = false → out = e) ∧ c'.Ok env := by
  intro pre d e c out ch c' heW heC hc h
  unfold annotateGoCached at h
  have hclamp : ∀ {e0 : HExpr md} {forceTrue : Bool},
      e0.Wf → e0.toExpr.constsResolve env = true →
      (if Nat.blt (HExpr.clampDepth d e0) d = true then
        match annotateStepCached fuel ctx pre (HExpr.clampDepth d e0) e0 c with
        | .ok out0 ch0 c1 =>
          if HExpr.fvarBoundLe (HExpr.clampDepth d e0) out0 then
            .ok out0 (if forceTrue then true else ch0) c1
          else .err
        | .err => .err
      else annotateStepCached fuel ctx pre d e0 c) = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d e0.toExpr out.toExpr ∧
      (ch = false → out = e0) ∧ c'.Ok env := by
    intro e0 forceTrue he0W he0C h0
    by_cases hlt : Nat.blt (HExpr.clampDepth d e0) d = true
    · rw [ite_eq_left hlt] at h0
      obtain ⟨hkLe, hkEq⟩ := clampDepth_lt_spec he0W hlt
      cases hs : annotateStepCached fuel ctx pre (HExpr.clampDepth d e0) e0 c with
      | err => simp only [hs] at h0; exact nomatch h0
      | ok out0 ch0 c1 =>
        simp only [hs] at h0
        obtain ⟨hoW, hoC, hanK, hch0, hc1⟩ := ih.annotateStep pre _ e0 c out0 ch0 c1 he0W he0C hc hs
        by_cases hfv : HExpr.fvarBoundLe (HExpr.clampDepth d e0) out0 = true
        · rw [ite_eq_left hfv] at h0; cases h0
          have hfvOutK : fvarBoundDeep out.toExpr ≤ HExpr.clampDepth d e0 := (hoW.fvarBoundLe_iff _).mp hfv
          have hanD := Annot.lift_fvarBound hkLe (by rw [hkEq]; exact Nat.le_refl _) hfvOutK hanK
          refine ⟨hoW, hoC, hanD, fun hcf => ?_, hc1⟩
          cases forceTrue with
          | true => exact nomatch hcf
          | false => exact hch0 hcf
        · rw [ite_eq_right hfv] at h0; exact nomatch h0
    · rw [ite_eq_right hlt] at h0
      exact ih.annotateStep pre d e0 c out ch c' he0W he0C hc h0
  have hcompound : ∀ {e0 : HExpr md}, e0.Wf → e0.toExpr.constsResolve env = true →
      (if !HExpr.hasBLP e0 && (!HExpr.hasLit e0 || (ctx.hasNat && ctx.hasStr)) &&
          Nat.ble (HExpr.fvarBound e0) d then .ok e0 false c
      else if pre && !HExpr.hasLet e0 && Nat.beq (HExpr.bvarBound e0) 0 &&
          Nat.ble (HExpr.fvarBound e0) d then .ok e0 false c
      else
        if !pre && Nat.ble (HExpr.fvarBound e0) d then
          match c.annotC.getHit e0 with
          | .hit val ch0 => .ok val ch0 c
          | .miss =>
            match annotateStepCached fuel ctx false (HExpr.fvarBound e0) e0 c with
            | .err => .err
            | .ok out0 ch0 c1 =>
              if HExpr.fvarBoundLe (HExpr.fvarBound e0) out0 then
                let c2 := c1.setAnnot e0 out0 ch0
                let c3 :=
                  if ch0 && !hIsSmallMeta out0.metaW && Nat.beq (HExpr.bvarBound out0) 0 then
                    c2.setAnnot out0 out0 false
                  else c2
                .ok out0 ch0 c3
              else .err
        else
          let kc := HExpr.clampDepth d e0
          if Nat.blt kc d then
            match annotateStepCached fuel ctx pre kc e0 c with
            | .ok out0 ch0 c1 => if HExpr.fvarBoundLe kc out0 then .ok out0 ch0 c1 else .err
            | .err => .err
          else annotateStepCached fuel ctx pre d e0 c) = .ok out ch c' →
      out.Wf ∧ out.toExpr.constsResolve env = true ∧ Annot d e0.toExpr out.toExpr ∧
      (ch = false → out = e0) ∧ c'.Ok env := by
    intro e0 he0W he0C h0
    by_cases hblpF : (!HExpr.hasBLP e0 && (!HExpr.hasLit e0 || (ctx.hasNat && ctx.hasStr)) &&
        Nat.ble (HExpr.fvarBound e0) d) = true
    · rw [ite_eq_left hblpF] at h0
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hblpF
      have hblp : exprHasBLP e0.toExpr = false := by rw [← he0W.hasBLP_eq]; exact hblpF.1.1
      have hfv : e0.toExpr.fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep _) (he0W.fvarBound_eq ▸ Nat.le_of_ble_eq_true hblpF.2)
      cases h0
      exact ⟨he0W, he0C, annot_refl_of_no_blp hblp hfv, fun _ => rfl, hc⟩
    · rw [ite_eq_right hblpF] at h0
      by_cases hskip : (pre && !HExpr.hasLet e0 && Nat.beq (HExpr.bvarBound e0) 0 &&
          Nat.ble (HExpr.fvarBound e0) d) = true
      · rw [ite_eq_left hskip] at h0
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip
        have hnl : hasLetFO e0.toExpr = false := by
          show (exprMetaFO e0.toExpr).hasLet = false
          rw [← he0W.hasLet_eq]; exact hskip.1.1.2
        have hbb : e0.toExpr.bvarBound = 0 := he0W.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hskip.1.2
        have hfv : e0.toExpr.fvarRange ≤ d :=
          Nat.le_trans (fvarRange_le_fvarBoundDeep _) (he0W.fvarBound_eq ▸ Nat.le_of_ble_eq_true hskip.2)
        cases h0
        exact ⟨he0W, he0C, annot_self_of_noLet hnl hbb hfv, fun _ => rfl, hc⟩
      · rw [ite_eq_right hskip] at h0
        by_cases hcache : (!pre && Nat.ble (HExpr.fvarBound e0) d) = true
        · rw [ite_eq_left hcache] at h0
          simp only [Bool.and_eq_true] at hcache
          have hfvLe : fvarBoundDeep e0.toExpr ≤ d := he0W.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcache.2
          cases hget : c.annotC.getHit e0 with
          | hit val ch0 =>
            simp only [hget] at h0; cases h0
            obtain ⟨hvW, han0, hfvV, hvC, hch0⟩ := AnnotCache.getHit_sound hc.annotOk he0W hget
            exact ⟨hvW, hvC, Annot.lift_fvarBound hfvLe (Nat.le_refl _) hfvV han0, hch0, hc⟩
          | miss =>
            simp only [hget] at h0
            cases hs : annotateStepCached fuel ctx false (HExpr.fvarBound e0) e0 c with
            | err => simp only [hs] at h0; exact nomatch h0
            | ok out0 ch0 c1 =>
              simp only [hs] at h0
              obtain ⟨hoW, hoC, han0, hch0, hc1⟩ := ih.annotateStep false _ e0 c out0 ch0 c1 he0W he0C hc hs
              by_cases hfv : HExpr.fvarBoundLe (HExpr.fvarBound e0) out0 = true
              · rw [ite_eq_left hfv] at h0; cases h0
                have hfvOut : fvarBoundDeep out.toExpr ≤ fvarBoundDeep e0.toExpr :=
                  he0W.fvarBound_eq ▸ (hoW.fvarBoundLe_iff _).mp hfv
                have hanK : Annot (fvarBoundDeep e0.toExpr) e0.toExpr out.toExpr := he0W.fvarBound_eq ▸ han0
                have hc2 : (c1.setAnnot e0 out ch).Ok env := hc1.setAnnot he0W hoW hanK hfvOut hoC hch0
                have hc3 : (if ch && !hIsSmallMeta out.metaW && Nat.beq (HExpr.bvarBound out) 0 then
                    (c1.setAnnot e0 out ch).setAnnot out out false
                  else c1.setAnnot e0 out ch).Ok env := by
                  by_cases hid : (ch && !hIsSmallMeta out.metaW && Nat.beq (HExpr.bvarBound out) 0) = true
                  · rw [ite_eq_left hid]
                    simp only [Bool.and_eq_true] at hid
                    have hbbOut : out.toExpr.bvarBound = 0 := hoW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hid.2
                    exact hc2.setAnnot hoW hoW (Annot.self_of_annot hanK hbbOut) (Nat.le_refl _) hoC (fun _ => rfl)
                  · rw [ite_eq_right hid]; exact hc2
                exact ⟨hoW, hoC, Annot.lift_fvarBound hfvLe (Nat.le_refl _) hfvOut hanK, hch0, hc3⟩
              · rw [ite_eq_right hfv] at h0; exact nomatch h0
        · rw [ite_eq_right hcache] at h0
          exact hclamp (forceTrue := false) he0W he0C h0
  cases e with
  | bvar _ _ _ => cases h; exact ⟨heW, heC, .bvar, fun _ => rfl, hc⟩
  | sort _ _ _ => cases h; exact ⟨heW, heC, .sort, fun _ => rfl, hc⟩
  | const _ _ _ _ => cases h; exact ⟨heW, heC, .const, fun _ => rfl, hc⟩
  | fvar _ _ idx ty =>
    dsimp only at h
    by_cases hlt : Nat.blt idx d = true
    · rw [ite_eq_left hlt] at h; cases h
      exact ⟨heW, heC, .fvar (Nat.le_of_ble_eq_true hlt), fun _ => rfl, hc⟩
    · rw [ite_eq_right hlt] at h; exact nomatch h
  | lit _ _ l =>
    dsimp only at h
    cases l with
    | natVal _ =>
      dsimp only at h
      by_cases hnat : ctx.hasNat = true
      · rw [ite_eq_left hnat] at h; cases h; exact ⟨heW, heC, .lit, fun _ => rfl, hc⟩
      · rw [ite_eq_right hnat] at h; exact nomatch h
    | strVal _ =>
      dsimp only at h
      by_cases hstr : ctx.hasStr = true
      · rw [ite_eq_left hstr] at h; cases h; exact ⟨heW, heC, .lit, fun _ => rfl, hc⟩
      · rw [ite_eq_right hstr] at h; exact nomatch h
  | app _ _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | proj _ _ _ _ _ =>
    exact hcompound heW heC h
  | letE hl ml tyl vl bl lml =>
    dsimp only at h
    by_cases hcache : (!pre && Nat.ble (HExpr.fvarBound (.letE hl ml tyl vl bl lml)) d) = true
    · rw [ite_eq_left hcache] at h
      simp only [Bool.and_eq_true] at hcache
      have hfvLe : fvarBoundDeep (HExpr.letE hl ml tyl vl bl lml).toExpr ≤ d :=
        heW.fvarBound_eq ▸ Nat.le_of_ble_eq_true hcache.2
      cases hget : c.annotC.getHit (.letE hl ml tyl vl bl lml) with
      | hit val ch0 =>
        simp only [hget] at h; cases h
        obtain ⟨hvW, han0, hfvV, hvC, hch0⟩ := AnnotCache.getHit_sound hc.annotOk heW hget
        exact ⟨hvW, hvC, Annot.lift_fvarBound hfvLe (Nat.le_refl _) hfvV han0, hch0, hc⟩
      | miss =>
        simp only [hget] at h
        cases hs : annotateStepCached fuel ctx false (HExpr.fvarBound (.letE hl ml tyl vl bl lml))
            (.letE hl ml tyl vl bl lml) c with
        | err => simp only [hs] at h; exact nomatch h
        | ok out0 _ c1 =>
          simp only [hs] at h
          obtain ⟨hoW, hoC, han0, _, hc1⟩ := ih.annotateStep false _ (.letE hl ml tyl vl bl lml) c out0 _ c1 heW heC hc hs
          by_cases hfv : HExpr.fvarBoundLe (HExpr.fvarBound (.letE hl ml tyl vl bl lml)) out0 = true
          · rw [ite_eq_left hfv] at h; cases h
            have hfvOut : fvarBoundDeep out.toExpr ≤ fvarBoundDeep (HExpr.letE hl ml tyl vl bl lml).toExpr :=
              heW.fvarBound_eq ▸ (hoW.fvarBoundLe_iff _).mp hfv
            have hanK : Annot (fvarBoundDeep (HExpr.letE hl ml tyl vl bl lml).toExpr)
                (HExpr.letE hl ml tyl vl bl lml).toExpr out.toExpr := heW.fvarBound_eq ▸ han0
            have hc2 : (c1.setAnnot (.letE hl ml tyl vl bl lml) out true).Ok env :=
              hc1.setAnnot heW hoW hanK hfvOut hoC (fun hf => nomatch hf)
            have hc3 : (if !hIsSmallMeta out.metaW && Nat.beq (HExpr.bvarBound out) 0 then
                (c1.setAnnot (.letE hl ml tyl vl bl lml) out true).setAnnot out out false
              else c1.setAnnot (.letE hl ml tyl vl bl lml) out true).Ok env := by
              by_cases hid : (!hIsSmallMeta out.metaW && Nat.beq (HExpr.bvarBound out) 0) = true
              · rw [ite_eq_left hid]
                simp only [Bool.and_eq_true] at hid
                have hbbOut : out.toExpr.bvarBound = 0 := hoW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hid.2
                exact hc2.setAnnot hoW hoW (Annot.self_of_annot hanK hbbOut) (Nat.le_refl _) hoC (fun _ => rfl)
              · rw [ite_eq_right hid]; exact hc2
            exact ⟨hoW, hoC, Annot.lift_fvarBound hfvLe (Nat.le_refl _) hfvOut hanK, (fun hf => nomatch hf), hc3⟩
          · rw [ite_eq_right hfv] at h; exact nomatch h
    · rw [ite_eq_right hcache] at h
      exact hclamp (forceTrue := true) heW heC h

private theorem annotCached_sound_aux (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env) :
    ∀ fuel, AnnotCachedSound env ctx fuel
  | 0 => annotCached_zero env ctx
  | fuel + 1 =>
    let ih := annotCached_sound_aux hfa hwf hrc hnop fuel
    { annotateGo := step_annotateGoCached ih
      annotatePisLeaf := step_annotatePisLeafCached hfa hwf hrc hnop ih
      annotatePis := step_annotatePisCached ih
      annotateLamsLeaf := step_annotateLamsLeafCached hfa hwf hrc hnop ih
      annotateLams := step_annotateLamsCached ih
      annotateStep := step_annotateStepCached hfa hwf hrc hnop ih }

end AnnotSteps

/-! ## Section 5: Public Annotation Soundness Theorems -/

theorem annotateGoCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {pre : Bool} {e out : HExpr md} {ch : Bool} {c c' : CheckCache md}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : annotateGoCached fuel ctx pre d e c = .ok out ch c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Rules.Annot d e.toExpr out.toExpr ∧ (ch = false → out = e) ∧ c'.Ok env :=
  (annotCached_sound_aux hfa hwf hrc hnop fuel).annotateGo pre d e c out ch c' heW heC hc h

theorem annotateCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel d : Nat} {pre : Bool} {e out : HExpr md} {c c' : CheckCache md}
    (heW : e.Wf) (heC : e.toExpr.constsResolve env = true) (hc : c.Ok env)
    (h : annotateCached fuel ctx pre d e c = .ok out c') :
    out.Wf ∧ out.toExpr.constsResolve env = true ∧
    Rules.Annot d e.toExpr out.toExpr ∧ c'.Ok env := by
  unfold annotateCached at h
  cases hgo : annotateGoCached fuel ctx pre d e c with
  | err => simp only [hgo] at h; exact nomatch h
  | ok val ch c1 =>
    simp only [hgo] at h; cases h
    obtain ⟨hw, hc', ha, _, hok⟩ := annotateGoCached_sound hfa hwf hrc hnop heW heC hc hgo
    exact ⟨hw, hc', ha, hok⟩

end Ix.Kernel
