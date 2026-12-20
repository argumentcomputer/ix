import IxCK.Kernel.Semantics.Inductives.DeclBlockJ
import IxCK.Kernel.Model.Inductives.OpsRules
import IxCK.Kernel.Audit.Axioms

/-! # Classical judged checker operations over `rulesJ`

For any partial choice tables whose outputs are certified by `rulesJ`,
`oracleOps` supplies a `CheckerOps .anon (CheckM .anon)` satisfying
`OpsJudged _ rulesJ`, while letting callers pin exact `annotate` / `whnf` /
`ensureSort` / `inferType` outputs observed from an IxVM-A run. -/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false

structure OracleTables where
  ann : Env .anon → Nat → Expr .anon → Option (Expr .anon)
  inf : Env .anon → Nat → Expr .anon → Option (Expr .anon)
  srt : Env .anon → Nat → Expr .anon → Option Level
  wh : Env .anon → Nat → Expr .anon → Option (Expr .anon)

structure OracleSound (T : OracleTables) : Prop where
  ann : ∀ env d e e', T.ann env d e = some e' → rulesJ.annot env d e e'
  inf : ∀ env d e t, T.inf env d e = some t → rulesJ.infer env d e t
  srt : ∀ env d t u, T.srt env d t = some u → rulesJ.sort env d t u
  wh : ∀ env d e w, T.wh env d e = some w → rulesJ.whnf env d e w

noncomputable def oracleOps (T : OracleTables) : CheckerOps .anon (CheckM .anon) where
  annotate env d e :=
    match T.ann env d e with
    | some e' => .ok e'
    | none =>
      open Classical in
      if h : ∃ e', rulesJ.annot env d e e' then .ok (Classical.choose h)
      else .error (.internal "oracle: annot")
  inferType env d e :=
    match T.inf env d e with
    | some t => .ok t
    | none =>
      open Classical in
      if h : ∃ t, rulesJ.infer env d e t then .ok (Classical.choose h)
      else .error (.internal "oracle: infer")
  isDefEq env d a b :=
    open Classical in
    .ok (decide (rulesJ.defeq env d a b))
  ensureSort env d t :=
    match T.srt env d t with
    | some u => .ok u
    | none =>
      open Classical in
      if h : ∃ u, rulesJ.sort env d t u then .ok (Classical.choose h)
      else .error (.internal "oracle: sort")
  whnf env d e :=
    match T.wh env d e with
    | some w => .ok w
    | none =>
      open Classical in
      if h : ∃ w, rulesJ.whnf env d e w then .ok (Classical.choose h)
      else .error (.internal "oracle: whnf")
  leqLevel l r :=
    open Classical in
    .ok (decide (∀ φ : LevelParam → Nat, Level.eval φ l ≤ Level.eval φ r))
  orElse first fallback :=
    match first with
    | .ok true => .ok ()
    | .ok false => fallback none
    | .error err => fallback (some err)

theorem opsJudged_oracleOps {T : OracleTables} (hT : OracleSound T) :
    OpsJudged (oracleOps T) rulesJ where
  annot env d e e' h := by
    unfold oracleOps at h
    dsimp only at h
    cases ha : T.ann env d e with
    | some a =>
      rw [ha] at h
      have heq := Except.ok.inj h
      subst heq
      exact hT.ann env d e a ha
    | none =>
      rw [ha] at h
      dsimp only at h
      split at h
      · rename_i hex
        have heq := Except.ok.inj h
        subst heq
        exact Classical.choose_spec hex
      · cases h
  infer env d e t h := by
    unfold oracleOps at h
    dsimp only at h
    cases hi : T.inf env d e with
    | some a =>
      rw [hi] at h
      have heq := Except.ok.inj h
      subst heq
      exact hT.inf env d e a hi
    | none =>
      rw [hi] at h
      dsimp only at h
      split at h
      · rename_i hex
        have heq := Except.ok.inj h
        subst heq
        exact Classical.choose_spec hex
      · cases h
  defeq env d a b h := by
    classical
    unfold oracleOps at h
    dsimp only at h
    exact of_decide_eq_true (Except.ok.inj h)
  sort env d t u h := by
    unfold oracleOps at h
    dsimp only at h
    cases hs : T.srt env d t with
    | some a =>
      rw [hs] at h
      have heq := Except.ok.inj h
      subst heq
      exact hT.srt env d t a hs
    | none =>
      rw [hs] at h
      dsimp only at h
      split at h
      · rename_i hex
        have heq := Except.ok.inj h
        subst heq
        exact Classical.choose_spec hex
      · cases h
  whnf env d e w h := by
    unfold oracleOps at h
    dsimp only at h
    cases hw : T.wh env d e with
    | some a =>
      rw [hw] at h
      have heq := Except.ok.inj h
      subst heq
      exact hT.wh env d e a hw
    | none =>
      rw [hw] at h
      dsimp only at h
      split at h
      · rename_i hex
        have heq := Except.ok.inj h
        subst heq
        exact Classical.choose_spec hex
      · cases h
  leq l r h := by
    classical
    unfold oracleOps at h
    dsimp only at h
    exact of_decide_eq_true (Except.ok.inj h)

theorem oracleOps_isDefEq_true {T : OracleTables} {env : Env .anon} {d : Nat} {a b : Expr .anon}
    (h : rulesJ.defeq env d a b) :
    (oracleOps T).isDefEq env d a b = .ok true := by
  classical
  unfold oracleOps
  dsimp only
  exact congrArg Except.ok (decide_eq_true h)

theorem oracleOps_leqLevel_true {T : OracleTables} {l r : Level}
    (h : ∀ φ : LevelParam → Nat, Level.eval φ l ≤ Level.eval φ r) :
    (oracleOps T).leqLevel l r = .ok true := by
  classical
  unfold oracleOps
  dsimp only
  exact congrArg Except.ok (decide_eq_true h)

theorem oracleOps_ann_of_some {T : OracleTables} {env : Env .anon} {d : Nat} {e e' : Expr .anon}
    (h : T.ann env d e = some e') :
    (oracleOps T).annotate env d e = .ok e' := by
  unfold oracleOps; dsimp only; rw [h]

theorem oracleOps_whnf_of_some {T : OracleTables} {env : Env .anon} {d : Nat} {e w : Expr .anon}
    (h : T.wh env d e = some w) :
    (oracleOps T).whnf env d e = .ok w := by
  unfold oracleOps; dsimp only; rw [h]

theorem oracleOps_sort_of_some {T : OracleTables} {env : Env .anon} {d : Nat} {t : Expr .anon}
    {u : Level} (h : T.srt env d t = some u) :
    (oracleOps T).ensureSort env d t = .ok u := by
  unfold oracleOps; dsimp only; rw [h]

#guard_kernel_axioms IxVM_A.Ordinary.opsJudged_oracleOps [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
