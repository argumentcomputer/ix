import IxVM_A_Refinement.Ordinary.ClassicalOps
import IxCK.Kernel.Model.Inductives.BlockRouteStoreInv
import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayAdded
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Ingress.HashedBlock

/-! # Oracle table union and staged `Core.ScopedCtx` lifting

Provides:
1. Left-biased `OracleTables.union` (and `empty`, `unionList`, `atEnv`, `Disjoint`) with
   `OracleSound.union` and lookup / `oracleOps` preservation lemmas.
2. Staged lifting of `Core.CoreEnvFacts`, `Core.ScopedLoadFacts`, `Core.CoreGood`, and
   `Core.ScopedCtx` across the three partial block environments:
   - `env` → `env₁ = consBlockInds p₁ isRec cvTas 0 env`
   - `env₁` → `env_ctors = consBlockCtors nP ctorsAs env₁`
   - `env_ctors` → `env_recs = consBlockRecsT ... env_ctors`
   both for prefix contexts (`Core.Ctx.stored`) and for general `Core.ScopedCtx`
   (including `TableKeyed` contexts). -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Refinement.Core
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! ## Section 1: `OracleTables` algebra and `OracleSound.union` -/

/-- The empty oracle table (every lookup returns `none`). -/
def OracleTables.empty : OracleTables where
  ann _ _ _ := none
  inf _ _ _ := none
  srt _ _ _ := none
  wh _ _ _ := none

theorem oracleSound_empty : OracleSound OracleTables.empty where
  ann _ _ _ _ h := nomatch h
  inf _ _ _ _ h := nomatch h
  srt _ _ _ _ h := nomatch h
  wh _ _ _ _ h := nomatch h

/-- Left-biased union of two `OracleTables`: uses `T₁` when present, falling back to `T₂`. -/
def OracleTables.union (T₁ T₂ : OracleTables) : OracleTables where
  ann env d e := T₁.ann env d e <|> T₂.ann env d e
  inf env d e := T₁.inf env d e <|> T₂.inf env d e
  srt env d t := T₁.srt env d t <|> T₂.srt env d t
  wh env d e := T₁.wh env d e <|> T₂.wh env d e

theorem OracleTables.union_assoc (T₁ T₂ T₃ : OracleTables) :
    (T₁.union T₂).union T₃ = T₁.union (T₂.union T₃) := by
  obtain ⟨a₁, i₁, s₁, w₁⟩ := T₁
  obtain ⟨a₂, i₂, s₂, w₂⟩ := T₂
  obtain ⟨a₃, i₃, s₃, w₃⟩ := T₃
  simp only [OracleTables.union, OracleTables.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext env d x; cases a₁ env d x <;> rfl
  · funext env d x; cases i₁ env d x <;> rfl
  · funext env d x; cases s₁ env d x <;> rfl
  · funext env d x; cases w₁ env d x <;> rfl

private theorem option_orElse_eq_some {α : Type _} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ (a = none ∧ b = some x) := by
  cases a with
  | some y =>
    exact Or.inl h
  | none =>
    exact Or.inr ⟨rfl, h⟩

theorem OracleSound.union {T₁ T₂ : OracleTables}
    (h₁ : OracleSound T₁) (h₂ : OracleSound T₂) :
    OracleSound (T₁.union T₂) where
  ann env d e e' h := by
    rcases option_orElse_eq_some h with hl | ⟨_, hr⟩
    · exact h₁.ann env d e e' hl
    · exact h₂.ann env d e e' hr
  inf env d e t h := by
    rcases option_orElse_eq_some h with hl | ⟨_, hr⟩
    · exact h₁.inf env d e t hl
    · exact h₂.inf env d e t hr
  srt env d t u h := by
    rcases option_orElse_eq_some h with hl | ⟨_, hr⟩
    · exact h₁.srt env d t u hl
    · exact h₂.srt env d t u hr
  wh env d e w h := by
    rcases option_orElse_eq_some h with hl | ⟨_, hr⟩
    · exact h₁.wh env d e w hl
    · exact h₂.wh env d e w hr

/-- Fold a list of `OracleTables` left-biasedly into a single `OracleTables`. -/
def OracleTables.unionList : List OracleTables → OracleTables
  | [] => OracleTables.empty
  | T :: Ts => T.union (OracleTables.unionList Ts)

theorem OracleSound.unionList {Ts : List OracleTables}
    (h : ∀ T ∈ Ts, OracleSound T) :
    OracleSound (OracleTables.unionList Ts) := by
  induction Ts with
  | nil => exact oracleSound_empty
  | cons T Ts ih =>
    exact OracleSound.union (h T List.mem_cons_self)
      (ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))

/-! ### Left-hit and right-hit lookup preservation -/

theorem OracleTables.union_ann_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e e' : Expr .anon} (h : T₁.ann env d e = some e') :
    (T₁.union T₂).ann env d e = some e' := by
  simp [OracleTables.union, h]

theorem OracleTables.union_inf_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e t : Expr .anon} (h : T₁.inf env d e = some t) :
    (T₁.union T₂).inf env d e = some t := by
  simp [OracleTables.union, h]

theorem OracleTables.union_srt_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {t : Expr .anon} {u : Level} (h : T₁.srt env d t = some u) :
    (T₁.union T₂).srt env d t = some u := by
  simp [OracleTables.union, h]

theorem OracleTables.union_wh_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e w : Expr .anon} (h : T₁.wh env d e = some w) :
    (T₁.union T₂).wh env d e = some w := by
  simp [OracleTables.union, h]

theorem OracleTables.union_ann_right {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e : Expr .anon} (h : T₁.ann env d e = none) :
    (T₁.union T₂).ann env d e = T₂.ann env d e := by
  simp [OracleTables.union, h]

theorem OracleTables.union_inf_right {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e : Expr .anon} (h : T₁.inf env d e = none) :
    (T₁.union T₂).inf env d e = T₂.inf env d e := by
  simp [OracleTables.union, h]

theorem OracleTables.union_srt_right {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {t : Expr .anon} (h : T₁.srt env d t = none) :
    (T₁.union T₂).srt env d t = T₂.srt env d t := by
  simp [OracleTables.union, h]

theorem OracleTables.union_wh_right {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e : Expr .anon} (h : T₁.wh env d e = none) :
    (T₁.union T₂).wh env d e = T₂.wh env d e := by
  simp [OracleTables.union, h]

theorem oracleOps_union_ann_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e e' : Expr .anon} (h : T₁.ann env d e = some e') :
    (oracleOps (T₁.union T₂)).annotate env d e = .ok e' :=
  oracleOps_ann_of_some (OracleTables.union_ann_left h)

theorem oracleOps_union_inf_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e t : Expr .anon} (h : T₁.inf env d e = some t) :
    (oracleOps (T₁.union T₂)).inferType env d e = .ok t := by
  unfold oracleOps; dsimp only; rw [OracleTables.union_inf_left h]

theorem oracleOps_union_srt_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {t : Expr .anon} {u : Level} (h : T₁.srt env d t = some u) :
    (oracleOps (T₁.union T₂)).ensureSort env d t = .ok u :=
  oracleOps_sort_of_some (OracleTables.union_srt_left h)

theorem oracleOps_union_wh_left {T₁ T₂ : OracleTables} {env : Env .anon} {d : Nat}
    {e w : Expr .anon} (h : T₁.wh env d e = some w) :
    (oracleOps (T₁.union T₂)).whnf env d e = .ok w :=
  oracleOps_whnf_of_some (OracleTables.union_wh_left h)

/-! ### Domain disjointness and environment restriction -/

/-- Two oracle tables have disjoint domains when no input hits both. -/
structure OracleTables.Disjoint (T₁ T₂ : OracleTables) : Prop where
  ann : ∀ env d e, T₁.ann env d e ≠ none → T₂.ann env d e = none
  inf : ∀ env d e, T₁.inf env d e ≠ none → T₂.inf env d e = none
  srt : ∀ env d t, T₁.srt env d t ≠ none → T₂.srt env d t = none
  wh : ∀ env d e, T₁.wh env d e ≠ none → T₂.wh env d e = none

theorem OracleTables.Disjoint.symm {T₁ T₂ : OracleTables} (h : T₁.Disjoint T₂) :
    T₂.Disjoint T₁ where
  ann env d e h₂ := by
    by_contra h₁
    exact h₂ (h.ann env d e h₁)
  inf env d e h₂ := by
    by_contra h₁
    exact h₂ (h.inf env d e h₁)
  srt env d t h₂ := by
    by_contra h₁
    exact h₂ (h.srt env d t h₁)
  wh env d e h₂ := by
    by_contra h₁
    exact h₂ (h.wh env d e h₁)

theorem OracleTables.union_ann_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {e e' : Expr .anon}
    (h : T₂.ann env d e = some e') :
    (T₁.union T₂).ann env d e = some e' := by
  have h1 : T₁.ann env d e = none := hd.symm.ann env d e (by simp [h])
  rw [OracleTables.union_ann_right h1, h]

theorem OracleTables.union_inf_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {e t : Expr .anon}
    (h : T₂.inf env d e = some t) :
    (T₁.union T₂).inf env d e = some t := by
  have h1 : T₁.inf env d e = none := hd.symm.inf env d e (by simp [h])
  rw [OracleTables.union_inf_right h1, h]

theorem OracleTables.union_srt_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {t : Expr .anon} {u : Level}
    (h : T₂.srt env d t = some u) :
    (T₁.union T₂).srt env d t = some u := by
  have h1 : T₁.srt env d t = none := hd.symm.srt env d t (by simp [h])
  rw [OracleTables.union_srt_right h1, h]

theorem OracleTables.union_wh_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {e w : Expr .anon}
    (h : T₂.wh env d e = some w) :
    (T₁.union T₂).wh env d e = some w := by
  have h1 : T₁.wh env d e = none := hd.symm.wh env d e (by simp [h])
  rw [OracleTables.union_wh_right h1, h]

theorem oracleOps_union_ann_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {e e' : Expr .anon}
    (h : T₂.ann env d e = some e') :
    (oracleOps (T₁.union T₂)).annotate env d e = .ok e' :=
  oracleOps_ann_of_some (OracleTables.union_ann_right_of_disjoint hd h)

theorem oracleOps_union_inf_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {e t : Expr .anon}
    (h : T₂.inf env d e = some t) :
    (oracleOps (T₁.union T₂)).inferType env d e = .ok t := by
  unfold oracleOps; dsimp only; rw [OracleTables.union_inf_right_of_disjoint hd h]

theorem oracleOps_union_srt_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {t : Expr .anon} {u : Level}
    (h : T₂.srt env d t = some u) :
    (oracleOps (T₁.union T₂)).ensureSort env d t = .ok u :=
  oracleOps_sort_of_some (OracleTables.union_srt_right_of_disjoint hd h)

theorem oracleOps_union_wh_right_of_disjoint {T₁ T₂ : OracleTables}
    (hd : T₁.Disjoint T₂) {env : Env .anon} {d : Nat} {e w : Expr .anon}
    (h : T₂.wh env d e = some w) :
    (oracleOps (T₁.union T₂)).whnf env d e = .ok w :=
  oracleOps_whnf_of_some (OracleTables.union_wh_right_of_disjoint hd h)

/-- Restrict an `OracleTables` to a single environment `env₀` (returning `none` elsewhere). -/
noncomputable def OracleTables.atEnv (env₀ : Env .anon) (T : OracleTables) : OracleTables where
  ann env d e := open Classical in if env = env₀ then T.ann env d e else none
  inf env d e := open Classical in if env = env₀ then T.inf env d e else none
  srt env d t := open Classical in if env = env₀ then T.srt env d t else none
  wh env d e := open Classical in if env = env₀ then T.wh env d e else none

theorem OracleSound.atEnv {T : OracleTables} (env₀ : Env .anon) (hT : OracleSound T) :
    OracleSound (T.atEnv env₀) where
  ann env d e e' h := by
    classical
    unfold OracleTables.atEnv at h; dsimp only at h
    split at h
    · exact hT.ann env d e e' h
    · cases h
  inf env d e t h := by
    classical
    unfold OracleTables.atEnv at h; dsimp only at h
    split at h
    · exact hT.inf env d e t h
    · cases h
  srt env d t u h := by
    classical
    unfold OracleTables.atEnv at h; dsimp only at h
    split at h
    · exact hT.srt env d t u h
    · cases h
  wh env d e w h := by
    classical
    unfold OracleTables.atEnv at h; dsimp only at h
    split at h
    · exact hT.wh env d e w h
    · cases h

theorem OracleTables.atEnv_ann_self (env₀ : Env .anon) (T : OracleTables) (d : Nat)
    (e : Expr .anon) : (T.atEnv env₀).ann env₀ d e = T.ann env₀ d e := by
  classical simp [OracleTables.atEnv]

theorem OracleTables.atEnv_inf_self (env₀ : Env .anon) (T : OracleTables) (d : Nat)
    (e : Expr .anon) : (T.atEnv env₀).inf env₀ d e = T.inf env₀ d e := by
  classical simp [OracleTables.atEnv]

theorem OracleTables.atEnv_srt_self (env₀ : Env .anon) (T : OracleTables) (d : Nat)
    (t : Expr .anon) : (T.atEnv env₀).srt env₀ d t = T.srt env₀ d t := by
  classical simp [OracleTables.atEnv]

theorem OracleTables.atEnv_wh_self (env₀ : Env .anon) (T : OracleTables) (d : Nat)
    (e : Expr .anon) : (T.atEnv env₀).wh env₀ d e = T.wh env₀ d e := by
  classical simp [OracleTables.atEnv]

theorem OracleTables.disjoint_atEnv {env₁ env₂ : Env .anon} (hne : env₁ ≠ env₂)
    (T₁ T₂ : OracleTables) : (T₁.atEnv env₁).Disjoint (T₂.atEnv env₂) where
  ann env d e h := by
    classical
    unfold OracleTables.atEnv at h ⊢; dsimp only at h ⊢
    by_cases h1 : env = env₁
    · subst h1; simp [hne]
    · simp [h1] at h
  inf env d e h := by
    classical
    unfold OracleTables.atEnv at h ⊢; dsimp only at h ⊢
    by_cases h1 : env = env₁
    · subst h1; simp [hne]
    · simp [h1] at h
  srt env d t h := by
    classical
    unfold OracleTables.atEnv at h ⊢; dsimp only at h ⊢
    by_cases h1 : env = env₁
    · subst h1; simp [hne]
    · simp [h1] at h
  wh env d e h := by
    classical
    unfold OracleTables.atEnv at h ⊢; dsimp only at h ⊢
    by_cases h1 : env = env₁
    · subst h1; simp [hne]
    · simp [h1] at h

/-! ## Section 2: `EnvExt` helpers for `consBlockInds`, `consBlockCtors`, `consBlockRecsT` -/

theorem envExt_append_of_fresh {env : Env .anon} {added : List (ConstantInfo .anon)}
    (hfresh : ∀ ci ∈ added, env.find? ci.name = none)
    (hnt : ∀ ci ∈ added, ∀ T : Key .anon, ci.name ≠ projTableName T) :
    EnvExt env ⟨added ++ env.consts⟩ :=
  EnvExt.append hfresh (fun ci hci _ _ _ _ => hnt ci hci _)

theorem envExt_consBlockInds_of_fresh {env : Env .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {i : Nat}
    (hfresh : ∀ cv ∈ cvTas, env.find? cv.name = none)
    (hnt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T) :
    EnvExt env (consBlockInds p₁ isRec cvTas i env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas i
  rw [heq]
  refine envExt_append_of_fresh ?_ ?_
  · intro ci hci
    obtain ⟨cv, hcv, _, rfl⟩ := hmem ci hci
    exact hfresh cv hcv
  · intro ci hci T
    obtain ⟨cv, hcv, _, rfl⟩ := hmem ci hci
    exact hnt cv hcv T

theorem envExt_consBlockCtors_of_fresh {env : Env .anon} {nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env.find? c.1.name = none)
    (hnt : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, ∀ T : Key .anon, c.1.name ≠ projTableName T) :
    EnvExt env (consBlockCtors nP ctorsAs env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockCtors_added nP ctorsAs
  rw [heq]
  refine envExt_append_of_fresh ?_ ?_
  · intro ci hci
    obtain ⟨cs, hcs, x, hx, rfl⟩ := hmem ci hci
    exact hfresh cs hcs x hx
  · intro ci hci T
    obtain ⟨cs, hcs, x, hx, rfl⟩ := hmem ci hci
    exact hnt cs hcs x hx T

theorem envExt_consBlockRecsT_of_fresh {env : Env .anon}
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon} {m : Nat}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hfresh : ∀ o ∈ out, env.find? o.1.name = none)
    (hnt : ∀ o ∈ out, ∀ T : Key .anon, o.1.name ≠ projTableName T) :
    EnvExt env (consBlockRecsT f res p m out env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockRecsT_added f res p m out
  rw [heq]
  refine envExt_append_of_fresh ?_ ?_
  · intro ci hci
    obtain ⟨o, ho, _, _, _, rfl⟩ := hmem ci hci
    exact hfresh o ho
  · intro ci hci T
    obtain ⟨o, ho, _, _, _, rfl⟩ := hmem ci hci
    exact hnt o ho T

/-! ## Section 3: `Core.CoreEnvFacts` lifting across prepended constants and the 3 stages -/

private theorem name_of_find_lift {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : env.find? k = some ci) : ci.name = k := by
  unfold Env.find? at hf
  have hp := List.find?_some hf
  simpa using hp

private theorem find?_append_cases_lift {env : Env .anon} {added : List (ConstantInfo .anon)}
    {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : (⟨added ++ env.consts⟩ : Env .anon).find? k = some ci) :
    ci ∈ added ∨ env.find? k = some ci := by
  unfold Env.find? at hf
  rw [List.find?_append] at hf
  cases h1 : added.find? (·.name == k) with
  | some x =>
    rw [h1] at hf
    have heq : x = ci := Option.some.inj hf
    subst heq
    exact Or.inl (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at hf
    exact Or.inr hf

/-- General `Core.CoreEnvFacts` lifting across `env' = ⟨added ++ c.env.consts⟩` when no
new theorem is added, parameterized by the five recursor clauses on newly added `.recInfo`
entries (all five are vacuous whenever `added` contains no `.recInfo`). -/
theorem coreEnvFacts_append {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (facts : Core.CoreEnvFacts c)
    (hext : EnvExt c.env ⟨added ++ c.env.consts⟩)
    (hstore' : Ix.Kernel.Open.StoreInv ⟨added ++ c.env.consts⟩)
    (hnoThm : ∀ ci ∈ added, ∀ cv value, ci ≠ .thmInfo cv value)
    (hnewRecRules : ∀ k cv mI rP rls,
      ConstantInfo.recInfo cv mI rP rls ∈ added →
      (⟨added ++ c.env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP rls) →
      (rls.map (·.ctor)).Nodup ∧
      (∀ rl ∈ rls, rl.fire ≠ .inert ∧
        ∃ cvj nF, (⟨added ++ c.env.consts⟩ : Env .anon).find? rl.ctor =
          some (.ctorInfo cvj rl.ctorParams nF)) ∧
      ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
        Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
        ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j))
    (hnewRecPlain : ∀ k cv mI rP rls rl cvj nP nF,
      ConstantInfo.recInfo cv mI rP rls ∈ added →
      (⟨added ++ c.env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP rls) →
      rl ∈ rls → rl.fire = .plain →
      (⟨added ++ c.env.consts⟩ : Env .anon).find? rl.ctor = some (.ctorInfo cvj nP nF) →
      ∃ D T, piDomAt mI cv.type = some D ∧
        D.getAppFn = .const T (cvj.levelParams.map .param) ∧
        D.getAppArgs.take nP = (List.range nP).map (fun i => .bvar (mI - 1 - i)) ∧
        D.getAppArgs.drop nP = (List.range (mI - rP)).map fun i => .bvar (mI - rP - 1 - i))
    (hnewRecMajor : ∀ k cv mI rP rls (p : _root_.Address) us,
      ConstantInfo.recInfo cv mI rP rls ∈ added →
      (⟨added ++ c.env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP rls) →
      rls ≠ [] →
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      ∃ cm, Ix.Cert.recordAt c.E p = some cm)
    (hnewRuleCtorHead : ∀ k cv mI rP rls,
      ConstantInfo.recInfo cv mI rP rls ∈ added →
      (⟨added ++ c.env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP rls) →
      (∀ rl cvj nP nF T us, rl ∈ rls →
        (⟨added ++ c.env.consts⟩ : Env .anon).find? rl.ctor = some (.ctorInfo cvj nP nF) →
        (piDomAt mI cv.type).map (·.getAppFn) = some (.const T us) →
        ∃ tus, (Ix.Kernel.Expr.piResult cvj.type).getAppFn = .const T tus) ∨
      RecNotKAt c.E k)
    (hnewRecEta : ∀ k cv mI rP rl,
      ConstantInfo.recInfo cv mI rP [rl] ∈ added →
      (⟨added ++ c.env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP [rl]) →
      rl.eta = Ix.Kernel.recRuleEtaOf (⟨added ++ c.env.consts⟩ : Env .anon).find? k rl.ctor) :
    Core.CoreEnvFacts { c with env := ⟨added ++ c.env.consts⟩ } := by
  let env' : Env .anon := ⟨added ++ c.env.consts⟩
  have oldCtorOfRec : ∀ {k cv mI rP rls rl cvj nP nF},
      c.env.find? k = some (.recInfo cv mI rP rls) → rl ∈ rls →
      env'.find? rl.ctor = some (.ctorInfo cvj nP nF) →
      c.env.find? rl.ctor = some (.ctorInfo cvj nP nF) := by
    intro k cv mI rP rls rl cvj nP nF hrec hrl hctor'
    obtain ⟨_, hfire, _⟩ := facts.recRules k cv mI rP rls hrec
    obtain ⟨_, cvj₀, nF₀, hctor₀⟩ := hfire rl hrl
    have hsame : env'.find? rl.ctor = some (.ctorInfo cvj₀ rl.ctorParams nF₀) :=
      hext.find hctor₀
    have heq := Option.some.inj (hsame.symm.trans hctor')
    obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj heq
    exact hctor₀
  refine {
    tableWf := facts.tableWf
    storeClosed := hstore'.storeClosed
    thmTyped := by
      intro n cv value hfind
      rcases find?_append_cases_lift hfind with hmem | hold
      · exact absurd rfl (hnoThm _ hmem cv value)
      · obtain ⟨hfv, hlb, vt, s, u, hinfV, hdef, hinfT, hred, hu⟩ :=
          facts.thmTyped n cv value hold
        exact ⟨hfv, hlb, vt, s, u,
          Infer.weaken hext hinfV, DefEq.weaken hext hdef,
          Infer.weaken hext hinfT, Red.weaken hext hred, hu⟩
    natLit := fun hn hz hs => hext.natLitSupported_mono (facts.natLit hn hz hs)
    strLit := fun hs => hext.strLitSupported_mono (facts.strLit hs)
    natOps := fun role force op => hext.natOpStored_mono (facts.natOps role force op)
    natAdd := fun force => hext.opt_mono (p := Ix.Kernel.Rules.natAddTyOk) (facts.natAdd force) rfl
    eqStored := fun force =>
      let ⟨ci, hci⟩ := facts.eqStored force
      ⟨ci, hext.find hci⟩
    primEqn := fun h1 => (facts.primEqn h1).weaken hext
    recRules := by
      intro k cv mI rP rls hfind
      rcases find?_append_cases_lift hfind with hmem | hold
      · exact hnewRecRules k cv mI rP rls hmem hfind
      · obtain ⟨hnd, hfire, hproj⟩ := facts.recRules k cv mI rP rls hold
        refine ⟨hnd, ?_, hproj⟩
        intro rl hrl
        obtain ⟨hf, cvj, nF, hctor⟩ := hfire rl hrl
        exact ⟨hf, cvj, nF, hext.find hctor⟩
    recPlain := by
      intro k cv mI rP rls rl cvj nP nF hfind hrl hpl hctor
      rcases find?_append_cases_lift hfind with hmem | hold
      · exact hnewRecPlain k cv mI rP rls rl cvj nP nF hmem hfind hrl hpl hctor
      · exact facts.recPlain k cv mI rP rls rl cvj nP nF hold hrl hpl
          (oldCtorOfRec hold hrl hctor)
    store := hstore'
    recMajorRecord := by
      intro k cv mI rP rls p us hfind hne hdom
      rcases find?_append_cases_lift hfind with hmem | hold
      · exact hnewRecMajor k cv mI rP rls p us hmem hfind hne hdom
      · exact facts.recMajorRecord k cv mI rP rls p us hold hne hdom
    ruleCtorHead := by
      intro k cv mI rP rls hfind
      rcases find?_append_cases_lift hfind with hmem | hold
      · exact hnewRuleCtorHead k cv mI rP rls hmem hfind
      · exact (facts.ruleCtorHead k cv mI rP rls hold).imp
          (fun hhead rl cvj nP nF T us hrl hctor hdom =>
            hhead rl cvj nP nF T us hrl (oldCtorOfRec hold hrl hctor) hdom) id
    quotBasis := fun force ci hci => hext.find (facts.quotBasis force ci hci)
    recEta := by
      intro k cv mI rP rl hfind
      rcases find?_append_cases_lift hfind with hmem | hold
      · exact hnewRecEta k cv mI rP rl hmem hfind
      · exact (facts.recEta k cv mI rP rl hold).trans
          (Ix.Kernel.Model.recRuleEtaOf_stable facts.store hext.find hold (by simp) k)
    recArity := fun _ _ _ _ _ found rl hrl => hstore'.recArity found hrl
    ruleCtorArity := fun _ _ _ _ _ found rl hrl _ _ _ hc =>
      hstore'.ruleCtor_arity found hrl hc
    tableCtorArity := fun _ _ _ found _ _ _ hc => hstore'.tableCtor_arity found hc
    familyArity := fun _ _ _ found => hstore'.familyArity found }

/-- `Core.CoreEnvFacts` lifting when `added` contains neither theorems nor recursors
(covers both `consBlockInds` and `consBlockCtors` with zero extra side conditions). -/
theorem coreEnvFacts_append_noRec {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (facts : Core.CoreEnvFacts c)
    (hext : EnvExt c.env ⟨added ++ c.env.consts⟩)
    (hstore' : Ix.Kernel.Open.StoreInv ⟨added ++ c.env.consts⟩)
    (hnoThm : ∀ ci ∈ added, ∀ cv value, ci ≠ .thmInfo cv value)
    (hnoRec : ∀ ci ∈ added, ∀ cv mI rP rls, ci ≠ .recInfo cv mI rP rls) :
    Core.CoreEnvFacts { c with env := ⟨added ++ c.env.consts⟩ } :=
  coreEnvFacts_append facts hext hstore' hnoThm
    (fun _ cv mI rP rls hm _ => absurd rfl (hnoRec _ hm cv mI rP rls))
    (fun _ cv mI rP rls _ _ _ _ hm _ _ _ _ => absurd rfl (hnoRec _ hm cv mI rP rls))
    (fun _ cv mI rP rls _ _ hm _ _ _ => absurd rfl (hnoRec _ hm cv mI rP rls))
    (fun _ cv mI rP rls hm _ => absurd rfl (hnoRec _ hm cv mI rP rls))
    (fun _ cv mI rP rl hm _ => absurd rfl (hnoRec _ hm cv mI rP [rl]))

/-- Stage 1 (`env` → `consBlockInds p₁ isRec cvTas 0 env`): preserves `Core.CoreEnvFacts`
and `EnvExt`. -/
theorem coreEnvFacts_consBlockInds {c : Core.Ctx} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)}
    (facts : Core.CoreEnvFacts c)
    (hnd : (cvTas.map (·.name)).Nodup)
    (hfresh : ∀ cv ∈ cvTas, c.env.find? cv.name = none)
    (hnt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T)
    (hwf : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve c.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true) :
    Core.CoreEnvFacts { c with env := consBlockInds p₁ isRec cvTas 0 c.env } ∧
    EnvExt c.env (consBlockInds p₁ isRec cvTas 0 c.env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas 0
  have hstore' : Ix.Kernel.Open.StoreInv (consBlockInds p₁ isRec cvTas 0 c.env) :=
    front_storeInv_consBlockInds facts.store hnd hfresh hwf
  have hext : EnvExt c.env (consBlockInds p₁ isRec cvTas 0 c.env) :=
    envExt_consBlockInds_of_fresh hfresh hnt
  rw [heq] at hstore' hext ⊢
  refine ⟨coreEnvFacts_append_noRec facts hext hstore' ?_ ?_, hext⟩
  · intro ci hci cv val he
    obtain ⟨_, _, _, rfl⟩ := hmem ci hci
    cases he
  · intro ci hci cv mI rP rls he
    obtain ⟨_, _, _, rfl⟩ := hmem ci hci
    cases he

/-- Stage 2 (`env₁` → `consBlockCtors nP ctorsAs env₁`): preserves `Core.CoreEnvFacts`
and `EnvExt`. -/
theorem coreEnvFacts_consBlockCtors {c : Core.Ctx} {nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    (facts : Core.CoreEnvFacts c)
    (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, c.env.find? x.1.name = none)
    (hnt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T)
    (hwf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve c.env = true ∧ x.1.type.looseBVarsBounded 0 = true) :
    Core.CoreEnvFacts { c with env := consBlockCtors nP ctorsAs c.env } ∧
    EnvExt c.env (consBlockCtors nP ctorsAs c.env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockCtors_added nP ctorsAs
  have hstore' : Ix.Kernel.Open.StoreInv (consBlockCtors nP ctorsAs c.env) :=
    front_storeInv_consBlockCtors facts.store hnd hfresh hwf
  have hext : EnvExt c.env (consBlockCtors nP ctorsAs c.env) :=
    envExt_consBlockCtors_of_fresh hfresh hnt
  rw [heq] at hstore' hext ⊢
  refine ⟨coreEnvFacts_append_noRec facts hext hstore' ?_ ?_, hext⟩
  · intro ci hci cv val he
    obtain ⟨_, _, _, _, rfl⟩ := hmem ci hci
    cases he
  · intro ci hci cv mI rP rls he
    obtain ⟨_, _, _, _, rfl⟩ := hmem ci hci
    cases he

/-- Recursor-specific `CoreEnvFacts` obligations for the new recursors installed by
`consBlockRecsT`. -/
structure NewRecEnvFacts (c : Core.Ctx) (env' : Env .anon)
    (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))) : Prop where
  recRules : ∀ k cv mI rP rls,
    (∃ o ∈ out, o.1 = cv) →
    env'.find? k = some (.recInfo cv mI rP rls) →
    (rls.map (·.ctor)).Nodup ∧
    (∀ rl ∈ rls, rl.fire ≠ .inert ∧
      ∃ cvj nF, env'.find? rl.ctor = some (.ctorInfo cvj rl.ctorParams nF)) ∧
    ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
      ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j)
  recPlain : ∀ k cv mI rP rls rl cvj nP nF,
    (∃ o ∈ out, o.1 = cv) →
    env'.find? k = some (.recInfo cv mI rP rls) →
    rl ∈ rls → rl.fire = .plain →
    env'.find? rl.ctor = some (.ctorInfo cvj nP nF) →
    ∃ D T, piDomAt mI cv.type = some D ∧
      D.getAppFn = .const T (cvj.levelParams.map .param) ∧
      D.getAppArgs.take nP = (List.range nP).map (fun i => .bvar (mI - 1 - i)) ∧
      D.getAppArgs.drop nP = (List.range (mI - rP)).map fun i => .bvar (mI - rP - 1 - i)
  recMajorRecord : ∀ k cv mI rP rls (p : _root_.Address) us,
    (∃ o ∈ out, o.1 = cv) →
    env'.find? k = some (.recInfo cv mI rP rls) →
    rls ≠ [] →
    (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
    ∃ cm, Ix.Cert.recordAt c.E p = some cm
  ruleCtorHead : ∀ k cv mI rP rls,
    (∃ o ∈ out, o.1 = cv) →
    env'.find? k = some (.recInfo cv mI rP rls) →
    (∀ rl cvj nP nF T us, rl ∈ rls →
      env'.find? rl.ctor = some (.ctorInfo cvj nP nF) →
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const T us) →
      ∃ tus, (Ix.Kernel.Expr.piResult cvj.type).getAppFn = .const T tus) ∨
    RecNotKAt c.E k
  recEta : ∀ k cv mI rP rl,
    (∃ o ∈ out, o.1 = cv) →
    env'.find? k = some (.recInfo cv mI rP [rl]) →
    rl.eta = Ix.Kernel.recRuleEtaOf env'.find? k rl.ctor

/-- Stage 3 (`env_ctors` → `consBlockRecsT ... env_ctors`): preserves `Core.CoreEnvFacts`
and `EnvExt`. -/
theorem coreEnvFacts_consBlockRecsT {c : Core.Ctx}
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (facts : Core.CoreEnvFacts c)
    (hfresh : ∀ o ∈ out, c.env.find? o.1.name = none)
    (hnt : ∀ o ∈ out, ∀ T : Key .anon, o.1.name ≠ projTableName T)
    (hstore' : Ix.Kernel.Open.StoreInv (consBlockRecsT f res p 0 out c.env))
    (hnewRec : NewRecEnvFacts c (consBlockRecsT f res p 0 out c.env) out) :
    Core.CoreEnvFacts { c with env := consBlockRecsT f res p 0 out c.env } ∧
    EnvExt c.env (consBlockRecsT f res p 0 out c.env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockRecsT_added f res p 0 out
  have hext : EnvExt c.env (consBlockRecsT f res p 0 out c.env) :=
    envExt_consBlockRecsT_of_fresh hfresh hnt
  rw [heq] at hstore' hext hnewRec ⊢
  have hrecOfMem : ∀ {cv mI rP rls}, ConstantInfo.recInfo cv mI rP rls ∈ added →
      ∃ o ∈ out, o.1 = cv := by
    intro cv mI rP rls hm
    obtain ⟨o, ho, _, _, _, he⟩ := hmem _ hm
    exact ⟨o, ho, (ConstantInfo.recInfo.inj he).1.symm⟩
  refine ⟨coreEnvFacts_append facts hext hstore' ?_ ?_ ?_ ?_ ?_ ?_, hext⟩
  · intro ci hci cv val he
    obtain ⟨_, _, _, _, _, rfl⟩ := hmem ci hci
    cases he
  · intro k cv mI rP rls hm hf
    exact hnewRec.recRules k cv mI rP rls (hrecOfMem hm) hf
  · intro k cv mI rP rls rl cvj nP nF hm hf hrl hpl hctor
    exact hnewRec.recPlain k cv mI rP rls rl cvj nP nF (hrecOfMem hm) hf hrl hpl hctor
  · intro k cv mI rP rls p' us hm hf hne hdom
    exact hnewRec.recMajorRecord k cv mI rP rls p' us (hrecOfMem hm) hf hne hdom
  · intro k cv mI rP rls hm hf
    exact hnewRec.ruleCtorHead k cv mI rP rls (hrecOfMem hm) hf
  · intro k cv mI rP rl hm hf
    exact hnewRec.recEta k cv mI rP rl (hrecOfMem hm) hf

/-! ## Section 4: `Core.ScopedCtx`, `CoreGood`, and `ScopedLoadFacts` lifting -/

/-- η typing stability across environment extensions (same predicate as
`IxVM.Refinement.Decl.EtaStable`). -/
def EtaStable (env : Env .anon) : Prop :=
  ∀ (T kc : KKey) (cvT cvc : ConstantVal .anon) (caps : IndCaps .anon) (nP nF : Nat),
    env.find? T = some (.indInfo cvT caps) → caps.eta = true → caps.etaCtor = some kc →
    env.find? kc = some (.ctorInfo cvc nP nF) →
    ∀ env' : Env .anon, EnvExt env env' →
      ∀ (d : Nat) (us : List KLevel) (args : List KExpr) (ty : KExpr),
        args.length = nP + nF → (∀ s ∈ args.take nP, s.looseBVarsBounded 0 = true) →
        Infer env' .io d (Expr.mkAppN (.const kc us) args) ty →
          Red env' d ty (Expr.mkAppN (.const T us) (args.take nP))

/-- The context after constants `added` are prepended to `c.env`. -/
abbrev appCtx (c : Core.Ctx) (added : List (ConstantInfo .anon)) : Core.Ctx :=
  { c with env := ⟨added ++ c.env.consts⟩ }

/-- Lift a `Core.ScopedCtx` to a new environment `env'` while keeping its `E`, `t`, `lim`,
`allowed` predicate, and `key` function unchanged. -/
def liftScopedCtx (cS : Core.ScopedCtx) (env' : Env .anon) : Core.ScopedCtx where
  toCtx := { cS.toCtx with env := env' }
  allowed := cS.allowed
  key := cS.key
  key_spec := cS.key_spec

instance liftScopedCtx_tableKeyed {cS : Core.ScopedCtx} [h : cS.TableKeyed] (env' : Env .anon) :
    (liftScopedCtx cS env').TableKeyed :=
  ⟨h.key_eq⟩

theorem coreGood_liftScopedCtx {cS : Core.ScopedCtx} {env' : Env .anon} {calls : List (Call F)}
    (hgood : Core.CoreGood cS calls) :
    Core.CoreGood (liftScopedCtx cS env') calls :=
  ⟨hgood.noCollision, hgood.bounded, hgood.allAllowed⟩

theorem coreGood_stored_lift {c : Core.Ctx} {env' : Env .anon} {calls : List (Call F)}
    (hgood : Core.CoreGood c.stored calls) :
    Core.CoreGood ({ c with env := env' } : Core.Ctx).stored calls :=
  ⟨hgood.noCollision, hgood.bounded, fun _ _ => trivial⟩

/-! ### Keying monotonicity for `Tm` and `CIPtrRep` -/

private theorem tm_rekey_mono {κ₁ κ₂ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x) :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F}, Tm κ₁ d Γ h k E p → Tm κ₂ d Γ h k E p
  | _, _, _, .bvarLocal cell hsmall hi => .bvarLocal cell hsmall hi
  | _, _, _, .bvarFree cell hsmall hk hd => .bvarFree cell hsmall hk hd
  | _, _, _, .sort cell rl hu => .sort cell rl hu
  | _, _, _, @Tm.const _ _ _ _ _ _ _ _ a _ _ res cell ra rls hus => by
    have heq : κ₂ (ixAddr a) = κ₁ (ixAddr a) := keep _ res.ne
    have : Resolved (κ₂ (ixAddr a)) := ⟨by rw [heq]; exact res.ne⟩
    rw [← heq]
    exact .const cell ra rls hus
  | _, _, _, .app cell rf ra => .app cell (tm_rekey_mono keep rf) (tm_rekey_mono keep ra)
  | _, _, _, .lam cell rt rb rl => .lam cell (tm_rekey_mono keep rt) (tm_rekey_mono keep rb) rl
  | _, _, _, .forallE cell rt rb rl =>
    .forallE cell (tm_rekey_mono keep rt) (tm_rekey_mono keep rb) rl
  | _, _, _, .letE cell rt rv rb =>
    .letE cell (tm_rekey_mono keep rt) (tm_rekey_mono keep rv) (tm_rekey_mono keep rb)
  | _, _, _, .litNat cell rl hc => .litNat cell rl hc
  | _, _, _, .litStr cell rb hs => .litStr cell rb hs
  | _, _, _, @Tm.proj _ _ _ _ _ _ _ _ a _ _ res perm cell ra re => by
    have heq : κ₂ (ixAddr a) = κ₁ (ixAddr a) := keep _ res.ne
    have : Resolved (κ₂ (ixAddr a)) := ⟨by rw [heq]; exact res.ne⟩
    have : ProjPermitted κ₂ (ixAddr a) := ProjPermitted.of_keep keep perm
    rw [← heq]
    exact .proj cell ra (tm_rekey_mono keep re)

private theorem tmC_rekey_mono {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {E : KExpr} {p : SourceValue F}
    (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x) (r : TmC κ₁ h E p) :
    TmC κ₂ h E p :=
  fun d Γ => tm_rekey_mono keep (r d Γ)

private theorem valRep_rekey_mono {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {nl ty : SourceValue F} {cv : ConstantVal .anon}
    (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x) (r : ValRep κ₁ h nl ty cv) :
    ValRep κ₂ h nl ty cv :=
  ⟨r.1, r.2.1, r.2.2.1, tmC_rekey_mono keep r.2.2.2⟩

private theorem rulesRep_rekey_mono {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {ps : List LevelParam} (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x) :
    ∀ {j : Nat} {v : SourceValue F} {rls : List (RecRule .anon)},
      RulesRep κ₁ h ps j v rls → RulesRep κ₂ h ps j v rls
  | _, _, _, .nil cell => .nil cell
  | _, _, _, .cons cell ⟨rhs, hv, hn, hrhs⟩ rest =>
    .cons cell ⟨rhs, hv, hn, tmC_rekey_mono keep hrhs⟩ (rulesRep_rekey_mono keep rest)

private theorem ciRep_rekey_mono {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {v : SourceValue F} {ci : ConstantInfo .anon}
    (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x)
    (hne : ci.name ≠ unresolvedKey) (r : CIRep κ₁ h v ci) :
    CIRep κ₂ h v ci := by
  cases r with
  | axio hv => exact .axio (valRep_rekey_mono keep hv)
  | opaq hv => exact .opaq (valRep_rekey_mono keep hv)
  | defn hv hV => exact .defn (valRep_rekey_mono keep hv) (tmC_rekey_mono keep hV)
  | thm hv hV => exact .thm (valRep_rekey_mono keep hv) (tmC_rekey_mono keep hV)
  | quot hv hk => exact .quot (valRep_rekey_mono keep hv) hk
  | induct hv hcounts hkey =>
    obtain ⟨b, i, hb, hi, hn⟩ := hkey
    have hne' : κ₁ (iprjAddr (ixAddr b) (ZMod.val i)) ≠ unresolvedKey := by
      rw [← hn]; exact hne
    exact .induct (valRep_rekey_mono keep hv) hcounts
      ⟨b, i, hb, hi, hn.trans (keep _ hne').symm⟩
  | ctor hv hnp hnf hcounts hkey =>
    obtain ⟨b, i, j, hb, hi, hj, hn⟩ := hkey
    have hne' : κ₁ (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)) ≠ unresolvedKey := by
      rw [← hn]; exact hne
    exact .ctor (valRep_rekey_mono keep hv) hnp hnf hcounts
      ⟨b, i, j, hb, hi, hj, hn.trans (keep _ hne').symm⟩
  | recr hv hnp hni hnm hnmi hrP hmI hcounts hrules hk hkey =>
    obtain ⟨b, i, hb, hi, hn⟩ := hkey
    refine .recr (valRep_rekey_mono keep hv) hnp hni hnm hnmi hrP hmI hcounts
      (rulesRep_rekey_mono keep hrules) hk ⟨b, i, hb, hi, ?_⟩
    rcases hn with h1 | h2
    · have hne' : κ₁ (ixAddr b) ≠ unresolvedKey := by rw [← h1]; exact hne
      exact Or.inl (h1.trans (keep _ hne').symm)
    · have hne' : κ₁ (rprjAddr (ixAddr b) (ZMod.val i)) ≠ unresolvedKey := by rw [← h2]; exact hne
      exact Or.inr (h2.trans (keep _ hne').symm)

private theorem ciPtrRep_rekey_mono {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {p : SourceValue F} {ci : ConstantInfo .anon}
    (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x)
    (hne : ci.name ≠ unresolvedKey) (r : CIPtrRep κ₁ h p ci) :
    CIPtrRep κ₂ h p ci :=
  let ⟨v, hl, hr⟩ := r; ⟨v, hl, ciRep_rekey_mono keep hne hr⟩

private theorem ciRep_rekey_exists {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {v : SourceValue F} {ci : ConstantInfo .anon}
    (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x) (r : CIRep κ₁ h v ci) :
    ∃ ci', CIRep κ₂ h v ci' := by
  match ci, r with
  | _, .axio hv => exact ⟨_, .axio (valRep_rekey_mono keep hv)⟩
  | _, .opaq hv => exact ⟨_, .opaq (valRep_rekey_mono keep hv)⟩
  | .defnInfo cv V hn, .defn hv hV =>
    exact ⟨.defnInfo cv V hn, .defn (valRep_rekey_mono keep hv) (tmC_rekey_mono keep hV)⟩
  | _, .thm hv hV => exact ⟨_, .thm (valRep_rekey_mono keep hv) (tmC_rekey_mono keep hV)⟩
  | _, .quot hv hk => exact ⟨_, .quot (valRep_rekey_mono keep hv) hk⟩
  | .indInfo cv caps, .induct hv hcounts hkey =>
    obtain ⟨b, i, hb, hi, _⟩ := hkey
    exact ⟨.indInfo { cv with name := κ₂ (iprjAddr (ixAddr b) (ZMod.val i)) } caps,
      .induct (valRep_rekey_mono keep hv) hcounts ⟨b, i, hb, hi, rfl⟩⟩
  | .ctorInfo cv nP nF, .ctor hv hnp hnf hcounts hkey =>
    obtain ⟨b, i, j, hb, hi, hj, _⟩ := hkey
    exact ⟨.ctorInfo { cv with name := κ₂ (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)) } nP nF,
      .ctor (valRep_rekey_mono keep hv) hnp hnf hcounts ⟨b, i, j, hb, hi, hj, rfl⟩⟩
  | .recInfo cv mI rP rls, .recr hv hnp hni hnm hnmi hrP hmI hcounts hrules hk hkey =>
    obtain ⟨b, i, hb, hi, hn⟩ := hkey
    rcases hn with _ | _
    · exact ⟨.recInfo { cv with name := κ₂ (ixAddr b) } mI rP rls,
        .recr (valRep_rekey_mono keep hv) hnp hni hnm hnmi hrP hmI hcounts
          (rulesRep_rekey_mono keep hrules) hk ⟨b, i, hb, hi, Or.inl rfl⟩⟩
    · exact ⟨.recInfo { cv with name := κ₂ (rprjAddr (ixAddr b) (ZMod.val i)) } mI rP rls,
        .recr (valRep_rekey_mono keep hv) hnp hni hnm hnmi hrP hmI hcounts
          (rulesRep_rekey_mono keep hrules) hk ⟨b, i, hb, hi, Or.inr rfl⟩⟩

private theorem ciPtrRep_rekey_exists {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F}
    {p : SourceValue F} {ci : ConstantInfo .anon}
    (keep : ∀ x, κ₁ x ≠ unresolvedKey → κ₂ x = κ₁ x) (r : CIPtrRep κ₁ h p ci) :
    ∃ ci', CIPtrRep κ₂ h p ci' :=
  let ⟨v, hl, hr⟩ := r
  let ⟨ci', hr'⟩ := ciRep_rekey_exists keep hr
  ⟨ci', v, hl, hr'⟩

/-! ### `NewLoads` and `NewRecLoads` for newly prepended constants -/

/-- The family at `(b, i)` is witnessed by a newly prepended constant in `added`. -/
def FamNew (c : Core.ScopedCtx) (added : List (ConstantInfo .anon)) (b : _root_.Address)
    (i : Nat) : Prop :=
  (∃ cv caps, c.env.find? (c.κ (iprjAddr b i)) = some (.indInfo cv caps) ∧
      ConstantInfo.indInfo cv caps ∈ added) ∨
    ∃ j cv nP nF, c.env.find? (c.κ (cprjAddr b i j)) = some (.ctorInfo cv nP nF) ∧
      ConstantInfo.ctorInfo cv nP nF ∈ added

/-- The load facts that reach a newly prepended constant in `added`. -/
structure NewLoads (c : Core.ScopedCtx) (added : List (ConstantInfo .anon)) : Prop where
  getCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr → (∃ cn ∈ added, cn.name = keyOf c.t (ixAddr a)) →
      ∃ ci, c.env.find? (c.κ (ixAddr a)) = some ci ∧ CIPtrRep c.κ h' ptr ci
  getCprj : ∀ (bp ptr : SourceValue F) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
    ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      FamNew c added (ixAddr b) (ZMod.val i) → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp →
      (∃ ci₀, CIPtrRep c.κ h' ptr ci₀) ∧
      ∀ cv nP nF, c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j))) =
          some (.ctorInfo cv nP nF) → CIPtrRep c.κ h' ptr (.ctorInfo cv nP nF)
  getIprj : ∀ (bp ptr : SourceValue F) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
      FamNew c added (ixAddr b) (ZMod.val i) → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp →
      ∃ ci, c.env.find? (c.κ (iprjAddr (ixAddr b) (ZMod.val i))) = some ci ∧ CIPtrRep c.κ h' ptr ci
  inductRecord : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = keyOf c.t (ixAddr a)) → Good c.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
    ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
      Ix.Cert.recordAt c.E (ixAddr a) = some cm ∧ Bytes.RepAddressRef addrTy h' b blk ∧
      idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩
  projTables : ∀ (bp ip ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp → ip = .field i →
    FamNew c added (ixAddr b) (ZMod.val i) →
    ProjPermitted c.κ (iprjAddr (ixAddr b) (ZMod.val i)) →
    (∃ ci, c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) = some ci ∧
      CIPtrRep c.κ h' ptr ci) ∧
    ∀ (sap sptr nl ty np u blk : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F))
      (s : Bytes.Address),
    ObsFn W "Ingress::get_ci" [sap] h1 sptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 s sap →
    loadValue h2 sptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      (cvC.type.stripPis 1).isSome = true →
      ∃ tbl : ProjTable .anon,
        c.env.find? (projTableName (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
          some (.projInfo tbl) ∧
        tbl.structName = c.κ (iprjAddr (ixAddr b) (ZMod.val i)) ∧
        tbl.ctor = c.κ (cprjAddr (ixAddr b) (ZMod.val i) j) ∧ tbl.numParams = nP ∧
        tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
        (∀ cb xs ind, Ix.Cert.recordAt c.E (ixAddr b) = some cb → cb.info = .muts xs →
          xs[ZMod.val i]? = some (.indc ind) → nP = ind.params.toNat) ∧
        (∀ f, f < nF → c.env.findProj? tbl.structName f = some (tbl.entry f) ∧
          TowerHead c.env (tbl.entry f)) ∧
        structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
        (∃ sorts : List Level, sorts.length = nF ∧
          tbl.guards = structProjGuards cvC.type nP nF sorts) ∧
        ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
          ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf tbl.structSort
  projTablesAt : ∀ (bp sap ptr nl ty np u blk : SourceValue F) (h h' h1 h2 : Heap F)
      (cs cs1 : List (Call F)) (b s : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
    c.allowedTop "KernelModeled::proj_allowed_at" [bp, .field i] h → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp →
    ObsFn W "Ingress::get_ci" [sap] h1 ptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 s sap →
    loadValue h2 ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      ConstantInfo.ctorInfo cvC nP nF ∈ added → 0 < nF →
      ∃ tbl : ProjTable .anon,
        c.env.find? (projTableName (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
          some (.projInfo tbl) ∧
        tbl.structName = c.κ (iprjAddr (ixAddr b) (ZMod.val i)) ∧
        tbl.ctor = c.κ (cprjAddr (ixAddr b) (ZMod.val i) j) ∧ tbl.numParams = nP ∧
        tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
        (∀ cb xs ind, Ix.Cert.recordAt c.E (ixAddr b) = some cb → cb.info = .muts xs →
          xs[ZMod.val i]? = some (.indc ind) → nP = ind.params.toNat) ∧
        (∀ f, f < nF → c.env.findProj? tbl.structName f = some (tbl.entry f) ∧
          TowerHead c.env (tbl.entry f)) ∧
        structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
        (∃ sorts : List Level, sorts.length = nF ∧
          tbl.guards = structProjGuards cvC.type nP nF sorts) ∧
        ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
          ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf tbl.structSort
  unitLike : ∀ (ap ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (nl ty u blk : SourceValue F) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon)
      (cvC : ConstantVal .anon) (nPc : Nat),
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → Good c.toCtx cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c.env.find? (c.κ (ixAddr a)) = some (.indInfo cvT caps) →
    FewInductives c.toCtx (ixAddr b) →
    c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvC nPc 0) →
    (ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvC nPc 0 ∈ added) →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains (c.κ (ixAddr a)) = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy c.env (.const (c.κ (ixAddr a)) us) = true))
  unitLikeRaw : ∀ (ap ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SourceValue F) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon),
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
    Good c.toCtx cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c.env.find? (c.κ (ixAddr a)) = some (.indInfo cvT caps) →
    ConstantInfo.indInfo cvT caps ∈ added → FewInductives c.toCtx (ixAddr b) →
    ZeroFieldCtorLoad c b i → NonrecursiveLoad c a →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains (c.κ (ixAddr a)) = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy c.env (.const (c.κ (ixAddr a)) us) = true))
  eta : ∀ (ac b sa : Bytes.Address) (i : F) (j : Nat) (cvc cvT : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel)
      (bp ptr nl ty np u blk idx : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F)),
    c.env.find? (c.κ (ixAddr ac)) = some (.ctorInfo cvc cnP cnF) →
    cvc.name = c.κ (cprjAddr (ixAddr b) (ZMod.val i) j) → 0 < cnF →
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h1 ptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 b bp →
    loadValue h2 ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, idx]) →
    c.env.find? (c.κ (iprjAddr (ixAddr b) (ZMod.val i))) = some (.indInfo cvT caps) →
    (∃ (bq : SourceValue F) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_modeled" [bq] h3 (.field 0) h4 cs3 ∧ Good c.toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    piSortAt cnP (posOf cvT.levelParams cvT.type) = some l →
    (¬ ∀ φ, Level.eval φ (Level.subst (List.range us.length) us l) = 0) →
    (∃ (sp v : SourceValue F) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Good c.toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 sa sp) →
    ixAddr sa = iprjAddr (ixAddr b) (ZMod.val i) →
    (ConstantInfo.ctorInfo cvc cnP cnF ∈ added ∨ ConstantInfo.indInfo cvT caps ∈ added) →
    (caps.eta = true ∧ caps.etaCtor = some (c.κ (ixAddr ac)) ∧ caps.etaFields = cnF ∧
      caps.etaParams = cnP ∧ cvc.levelParams = cvT.levelParams) ∧
      EtaUseFacts c.env (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))
      (c.κ (ixAddr ac)) cvT caps cnP cnF
  etaIota : ∀ (pp ptr nl ty u blk : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F))
      (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
    ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 pa pp →
    loadValue h2 ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    c.env.find? (c.κ (ixAddr pa)) = some (.indInfo cvT caps) →
    c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvc cnP cnF) →
    (∃ (bq : SourceValue F) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧ Good c.toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    (∃ (sp v : SourceValue F) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Good c.toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 pa sp) →
    piSortAt (ZMod.val m) (posOf cvT.levelParams cvT.type) = some l →
    (Level.subst (List.range us.length) us l).isNeverZero = true →
    (ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvc cnP cnF ∈ added) →
    (caps.eta = true ∧
      caps.etaCtor = some (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧ caps.etaFields = cnF ∧
      caps.etaParams = cnP ∧ cnP = ZMod.val m ∧ cvc.levelParams = cvT.levelParams) ∧
      EtaUseFacts c.env (c.κ (ixAddr pa))
      (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF
  inductBlock : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SourceValue F) (i : F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = keyOf c.t (ixAddr a)) → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst) (ind : Ixon.Inductive),
      Ix.Cert.recordAt c.E (ixAddr b) = some cb ∧ cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind)
  projCtorTele : ∀ (bp ip ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp → ip = .field i →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat) (tbl : ProjTable .anon),
      c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      c.env.find? (projTableName (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
        some (.projInfo tbl) →
      (ConstantInfo.ctorInfo cvC nP nF ∈ added ∨ ConstantInfo.projInfo tbl ∈ added) →
      Expr.ctorTeleOk cvC.type (nP + nF) = true
  projFire : ∀ (k : KKey) (tbl : ProjTable .anon),
    ConstantInfo.projInfo tbl ∈ added →
    c.env.find? (projTableName k) = some (.projInfo tbl) →
    Level.isEquiv tbl.structSort .zero = some true →
    ∃ (kc : KKey) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? kc = some (.ctorInfo cvC nP nF) ∧ ProjTableFires c.t c.E k tbl kc cvC
  ctorIndRes : ∀ (b : _root_.Address) (i j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
    HashedBlockAt c.E b →
    c.env.find? (c.κ (cprjAddr b i j)) = some (.ctorInfo cv nP nF) →
    ConstantInfo.ctorInfo cv nP nF ∈ added → c.κ (iprjAddr b i) ≠ unresolvedKey

/-- Non-vacuous `NewLoads` obligations when `added` contains only `.recInfo` entries
(as in `consBlockRecsT`): all constructor, inductive, and projection-table clauses are
discharged vacuously. -/
structure NewRecLoads (c : Core.ScopedCtx) (added : List (ConstantInfo .anon)) : Prop where
  getCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr → (∃ cn ∈ added, cn.name = keyOf c.t (ixAddr a)) →
      ∃ ci, c.env.find? (c.κ (ixAddr a)) = some ci ∧ CIPtrRep c.κ h' ptr ci
  inductRecord : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = keyOf c.t (ixAddr a)) → Good c.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
    ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
      Ix.Cert.recordAt c.E (ixAddr a) = some cm ∧ Bytes.RepAddressRef addrTy h' b blk ∧
      idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩
  inductBlock : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SourceValue F) (i : F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = keyOf c.t (ixAddr a)) → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst) (ind : Ixon.Inductive),
      Ix.Cert.recordAt c.E (ixAddr b) = some cb ∧ cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind)

theorem NewRecLoads.toNewLoads {c : Core.ScopedCtx} {added : List (ConstantInfo .anon)}
    (honlyRec : ∀ ci ∈ added, ∃ cv mI rP rules, ci = .recInfo cv mI rP rules)
    (hrec : NewRecLoads c added) :
    NewLoads c added := by
  have noInd : ∀ cv caps, ConstantInfo.indInfo cv caps ∉ added := fun cv caps hm => by
    obtain ⟨_, _, _, _, he⟩ := honlyRec _ hm; cases he
  have noCtor : ∀ cv nP nF, ConstantInfo.ctorInfo cv nP nF ∉ added := fun cv nP nF hm => by
    obtain ⟨_, _, _, _, he⟩ := honlyRec _ hm; cases he
  have noProj : ∀ tbl, ConstantInfo.projInfo tbl ∉ added := fun tbl hm => by
    obtain ⟨_, _, _, _, he⟩ := honlyRec _ hm; cases he
  have noFam : ∀ b i, ¬ FamNew c added b i := by
    intro b i hfam
    rcases hfam with ⟨cv, caps, _, hm⟩ | ⟨_, cv, nP, nF, _, hm⟩
    · exact noInd cv caps hm
    · exact noCtor cv nP nF hm
  refine {
    getCI := hrec.getCI
    getCprj := by intro _ _ _ _ _ _ _ _ _ hfam; exact (noFam _ _ hfam).elim
    getIprj := by intro _ _ _ _ _ _ _ _ hfam; exact (noFam _ _ hfam).elim
    inductRecord := hrec.inductRecord
    projTables := by intro _ _ _ _ _ _ _ _ _ _ _ _ hfam; exact (noFam _ _ hfam).elim
    projTablesAt := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      exact (noCtor _ _ _ hm).elim
    unitLike := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      rcases hm with h1 | h2
      · exact (noInd _ _ h1).elim
      · exact (noCtor _ _ _ h2).elim
    unitLikeRaw := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      exact (noInd _ _ hm).elim
    eta := by
      intros
      rename_i hm
      rcases hm with h1 | h2
      · exact (noCtor _ _ _ h1).elim
      · exact (noInd _ _ h2).elim
    etaIota := by
      intros
      rename_i hm
      rcases hm with h1 | h2
      · exact (noInd _ _ h1).elim
      · exact (noCtor _ _ _ h2).elim
    inductBlock := hrec.inductBlock
    projCtorTele := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      rcases hm with h1 | h2
      · exact (noCtor _ _ _ h1).elim
      · exact (noProj _ h2).elim
    projFire := by intro _ _ hm; exact (noProj _ hm).elim
    ctorIndRes := by intro _ _ _ _ _ _ _ _ hm; exact (noCtor _ _ _ hm).elim }

/-! ### Prefix-context (`Ctx.stored`) load-contract lifting -/

private theorem appCtx_keep {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (hext : EnvExt c.env (appCtx c added).env) (x : _root_.Address)
    (h : c.stored.κ x ≠ unresolvedKey) : (appCtx c added).stored.κ x = c.stored.κ x := by
  have hr : c.resolvesOver c.env x := res_of_resKey_ne h
  have hr' : (appCtx c added).resolvesOver (appCtx c added).env x := by
    rcases hr with ⟨ci, hci⟩ | ⟨y, hy, ci, hci⟩
    · exact Or.inl ⟨ci, hext.find hci⟩
    · exact Or.inr ⟨y, hy, ci, hext.find hci⟩
  rw [Ctx.stored_κ, Ctx.stored_κ, resKey_of_res hr, resKey_of_res hr']

private theorem appCtx_split {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (x : _root_.Address) (hm : ¬ IsProjMarker x)
    (h : (appCtx c added).stored.κ x ≠ unresolvedKey) :
    (∃ cn ∈ added, cn.name = keyOf c.t x) ∨ c.stored.κ x ≠ unresolvedKey := by
  obtain ⟨ci, hci⟩ := Ctx.stored_key_ne h hm
  rcases find?_append_cases_lift hci with hm' | ho
  · exact Or.inl ⟨ci, hm', name_of_find_lift hci⟩
  · refine Or.inr ?_
    rw [Ctx.stored_key_of_find ho]
    exact Resolved.ne

private theorem appCtx_old {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (h₁ : Core.ScopedLoadFacts c.stored) (hext : EnvExt c.env (appCtx c added).env)
    {x : _root_.Address} {y : ConstantInfo .anon}
    (hf : (appCtx c added).env.find? ((appCtx c added).stored.κ x) = some y) (hne : y ∉ added) :
    c.env.find? (c.stored.κ x) = some y ∧ (appCtx c added).stored.κ x = c.stored.κ x := by
  have hfo : c.env.find? ((appCtx c added).stored.κ x) = some y := by
    rcases find?_append_cases_lift hf with hm | ho
    · exact absurd hm hne
    · exact ho
  by_cases hr₂ : (appCtx c added).stored.κ x = unresolvedKey
  · exfalso
    have hr₁ : c.stored.κ x = unresolvedKey := by
      by_contra hr
      exact hr ((appCtx_keep hext x hr).symm.trans hr₂)
    rw [hr₂, ← hr₁] at hfo
    exact h₁.findRes x y hfo hr₁
  · have e₂ : (appCtx c added).stored.κ x = keyOf c.t x := (appCtx c added).stored.key_eq hr₂
    rw [e₂] at hfo
    have e₁ : c.stored.κ x = keyOf c.t x := Ctx.stored_key_of_find hfo
    exact ⟨by rw [e₁]; exact hfo, e₂.trans e₁.symm⟩

private theorem appCtx_fam {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (h₁ : Core.ScopedLoadFacts c.stored) (hext : EnvExt c.env (appCtx c added).env)
    {b : _root_.Address} {i : Nat} (hfam : (appCtx c added).stored.FamAt b i) :
    c.stored.FamAt b i ∨ FamNew (appCtx c added).stored added b i := by
  rcases hfam with ⟨cv, caps, hf⟩ | ⟨j, cv, nP, nF, hf⟩
  · by_cases hm : ConstantInfo.indInfo cv caps ∈ added
    · exact Or.inr (Or.inl ⟨cv, caps, hf, hm⟩)
    · exact Or.inl (Or.inl ⟨cv, caps, (appCtx_old h₁ hext hf hm).1⟩)
  · by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
    · exact Or.inr (Or.inr ⟨j, cv, nP, nF, hf, hm⟩)
    · exact Or.inl (Or.inr ⟨j, cv, nP, nF, (appCtx_old h₁ hext hf hm).1⟩)

/-- Lift `Core.ScopedLoadFacts` for `c.stored` across `appCtx c added`. -/
theorem storedLoads_append {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (h₁ : Core.ScopedLoadFacts c.stored)
    (hext : EnvExt c.env (appCtx c added).env)
    (hnres : ∀ cn ∈ added, cn.name ≠ unresolvedKey)
    (heta : EtaStable c.env)
    (hnew : NewLoads (appCtx c added).stored added) :
    Core.ScopedLoadFacts (appCtx c added).stored := by
  have keep : ∀ x, c.stored.κ x ≠ unresolvedKey → (appCtx c added).stored.κ x = c.stored.κ x :=
    appCtx_keep hext
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      (appCtx c added).env.find? ((appCtx c added).stored.κ x) = some y → y ∉ added →
        c.env.find? (c.stored.κ x) = some y ∧ (appCtx c added).stored.κ x = c.stored.κ x :=
    fun hf hne => appCtx_old h₁ hext hf hne
  have storedNameNe : ∀ {a : _root_.Address} {ci : ConstantInfo .anon},
      c.env.find? (c.stored.κ a) = some ci → ci.name ≠ unresolvedKey := by
    intro a ci hf
    rw [name_of_find_lift hf]
    exact h₁.findRes a ci hf
  have famPerm : ∀ {b : _root_.Address} {i : Nat}, HashedBlockAt c.E b → c.stored.FamAt b i →
      ProjPermitted c.stored.κ (iprjAddr b i) := by
    intro b i hbh hfam
    have hr : c.stored.κ (iprjAddr b i) ≠ unresolvedKey := by
      rcases hfam with ⟨cv, caps, hf⟩ | ⟨j, cv, nP, nF, hf⟩
      · exact h₁.findRes _ _ hf
      · exact h₁.ctorIndRes _ _ _ _ _ _ hbh hf
    obtain ⟨ci, hci⟩ := Ctx.stored_key_ne hr (iprjAddr_not_marker _ _)
    exact Ctx.stored_projPermitted_of_find hci
  have good₁ : ∀ {cs : List (Call F)},
      CoreGood (appCtx c added).stored cs → CoreGood c.stored cs :=
    fun g => ⟨g.noCollision, g.bounded, fun _ _ => trivial⟩
  have findRes₂ : ∀ (a : _root_.Address) (ci : ConstantInfo .anon),
      (appCtx c added).env.find? ((appCtx c added).stored.κ a) = some ci →
        (appCtx c added).stored.κ a ≠ unresolvedKey := by
    intro a ci hf
    by_cases e : ci ∈ added
    · rw [← name_of_find_lift hf]
      exact hnres ci e
    · rw [(old hf e).2]
      exact h₁.findRes a ci (old hf e).1
  exact {
    getCI := by
      intro addr ptr h h' cs a ev _ res good ha
      rcases appCtx_split (c := c) (added := added) (ixAddr a) (ixAddr_not_marker a) res with
        hn | hold
      · exact hnew.getCI addr ptr h h' cs a ev good.raw ha hn
      · obtain ⟨ci, hf, hrep⟩ := h₁.getCI addr ptr h h' cs a ev trivial hold (good₁ good) ha
        refine ⟨ci, ?_, ciPtrRep_rekey_mono keep (storedNameNe hf) hrep⟩
        rw [keep _ hold]
        exact hext.find hf
    getCprj := by
      intro bp ptr i j h h' cs b ev _ hfam good hb
      rcases appCtx_fam h₁ hext hfam with hold | hn
      · obtain ⟨⟨ci₀, hrep₀⟩, hall⟩ :=
          h₁.getCprj bp ptr i j h h' cs b ev trivial hold (good₁ good) hb
        refine ⟨ciPtrRep_rekey_exists keep hrep₀, fun cv nP nF hf => ?_⟩
        by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
        · exact (hnew.getCprj bp ptr i j h h' cs b ev
            (Or.inr ⟨_, cv, nP, nF, hf, hm⟩) good.raw hb).2 cv nP nF hf
        · obtain ⟨hf₁, -⟩ := old hf hm
          exact ciPtrRep_rekey_mono keep (storedNameNe hf₁) (hall cv nP nF hf₁)
      · exact hnew.getCprj bp ptr i j h h' cs b ev hn good.raw hb
    getIprj := by
      intro bp ptr i h h' cs b ev _ hfam good hb
      rcases appCtx_fam h₁ hext hfam with hold | hn
      · obtain ⟨ci, hf, hrep⟩ :=
          h₁.getIprj bp ptr i h h' cs b ev trivial hold (good₁ good) hb
        refine ⟨ci, ?_, ciPtrRep_rekey_mono keep (storedNameNe hf) hrep⟩
        rw [keep _ (h₁.findRes _ _ hf)]
        exact hext.find hf
      · exact hnew.getIprj bp ptr i h h' cs b ev hn good.raw hb
    indRecord := h₁.indRecord
    inductRecord := by
      intro addr ptr h h' cs a nl ty np ni nc u blk idx ev _ res good ha hld
      rcases appCtx_split (c := c) (added := added) (ixAddr a) (ixAddr_not_marker a) res with
        hn | hold
      · exact hnew.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld
      · exact h₁.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev trivial hold good
          ha hld
    projTables := by
      intro bp ip ptr h h' cs b i ev _ good hb hip hfam hperm
      rcases appCtx_fam h₁ hext hfam with hold | hn
      · obtain ⟨⟨ci, hf, hrep⟩, htab⟩ :=
          h₁.projTables bp ip ptr h h' cs b i ev trivial good hb hip hold
            (famPerm (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hold)
        refine ⟨⟨ci, ?_, ciPtrRep_rekey_mono keep (storedNameNe hf) hrep⟩, ?_⟩
        · rw [keep _ (h₁.findRes _ _ hf)]
          exact hext.find hf
        · intro sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hctor' hbind
          by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added
          · exact (hnew.projTables bp ip ptr h h' cs b i ev good hb hip
              (Or.inr ⟨j, cvC, nP, nF, hctor', hm⟩) hperm).2 sap sptr nl ty np u blk h1 h2 cs1 s
              evS gS hsS hldS hbS j cvC nP nF hctor' hbind
          · obtain ⟨hc₁, ek⟩ := old hctor' hm
            obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
              htab sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hc₁ hbind
            have ei := keep _
              (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
            refine ⟨tbl, ?_, ?_, ?_, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
            · rw [ei]
              exact hext.find ht1
            · rw [ei]
              exact ht2
            · rw [ek]
              exact ht3
            · intro f hf'
              obtain ⟨hp, hth⟩ := ht8 f hf'
              exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      · exact hnew.projTables bp ip ptr h h' cs b i ev good hb hip hn hperm
    projTablesAt := by
      intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb _ evG hgG hs hld hblk
        j cvC nP nF hctor' hnF
      by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added
      · exact hnew.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb
          evG hgG hs hld hblk j cvC nP nF hctor' hm hnF
      · obtain ⟨hc₁, ek⟩ := old hctor' hm
        have hrI := h₁.ctorIndRes _ _ _ _ _ _
          (Ingress.hashedBlockAt_of_get_ci_induct hgG evG hs hld hblk) hc₁
        obtain ⟨ciI, hciI⟩ := Ctx.stored_key_ne hrI (iprjAddr_not_marker _ _)
        obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
          h₁.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb
            (Ctx.stored_projPermitted_of_find hciI) evG hgG hs hld hblk j cvC nP nF hc₁ hnF
        have ei := keep _ hrI
        refine ⟨tbl, ?_, ?_, ?_, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
        · rw [ei]
          exact hext.find ht1
        · rw [ei]
          exact ht2
        · rw [ek]
          exact ht3
        · intro f hf'
          obtain ⟨hp, hth⟩ := ht8 f hf'
          exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
    unitLike := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT hfew hfC
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvC nPc 0 ∈ added
      · exact hnew.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld
          hb hfT hfew hfC hm
      · obtain ⟨hT₁, eT⟩ := old hfT (fun e => hm (Or.inl e))
        obtain ⟨hC₁, -⟩ := old hfC (fun e => hm (Or.inr e))
        obtain ⟨hu1, hu2, hu3⟩ := h₁.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps cvC
          nPc ev good ha hld hb hT₁ hfew hC₁
        refine ⟨hu1, hu2, ?_⟩
        rw [eT]
        exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)
    unitLikeRaw := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps ev _ _ good ha hld hb hfT hfew hz hn
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added
      · exact hnew.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev good ha hld hb
          hfT hm hfew hz hn
      · obtain ⟨hT₁, eT⟩ := old hfT hm
        obtain ⟨hu1, hu2, hu3⟩ := h₁.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev
          trivial (h₁.findRes _ _ hT₁) good ha hld hb hT₁ hfew
          ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, trivial, hz.good,
            hz.blockRep, hz.zeroFields⟩
          ⟨hn.ap, hn.before, hn.after, hn.calls, hn.observed, trivial, hn.good, hn.parentRep⟩
        refine ⟨hu1, hu2, ?_⟩
        rw [eT]
        exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)
    eta := by
      intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
        hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa
      by_cases hm : ConstantInfo.ctorInfo cvc cnP cnF ∈ added ∨ ConstantInfo.indInfo cvT caps ∈ added
      · exact hnew.eta ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
          hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa hm
      · obtain ⟨hC₁, eC⟩ := old hfC (fun e => hm (Or.inl e))
        obtain ⟨hT₁, eT⟩ := old hfT (fun e => hm (Or.inr e))
        have hnC : cvc.name = (appCtx c added).stored.κ (ixAddr ac) := name_of_find_lift hfC
        have hfC' : (appCtx c added).env.find?
            ((appCtx c added).stored.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) =
              some (.ctorInfo cvc cnP cnF) := by
          rw [← hnm, hnC]
          exact hfC
        obtain ⟨-, eN⟩ := old hfC' (fun e => hm (Or.inl e))
        obtain ⟨⟨he1, he2, he3, he4, he5⟩, huse⟩ := h₁.eta ac b sa i j cvc cvT caps cnP cnF us
          l bp ptr nl ty np u blk idx h1 h2 cs1 hC₁ (hnm.trans eN) hpos ev good hb hld hT₁ hmod
          hsort hnz hrec hsa
        refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5⟩, ?_⟩
        rw [eT, eC]
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
    etaIota := by
      intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb
        hfT hfC hmul hrec hsort hnz
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvc cnP cnF ∈ added
      · exact hnew.etaIota pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev
          good hpa hld hb hfT hfC hmul hrec hsort hnz hm
      · obtain ⟨hT₁, eT⟩ := old hfT (fun e => hm (Or.inl e))
        obtain ⟨hC₁, eC⟩ := old hfC (fun e => hm (Or.inr e))
        obtain ⟨⟨he1, he2, he3, he4, he5, he6⟩, huse⟩ := h₁.etaIota pp ptr nl ty u blk h1 h2
          cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb hT₁ hC₁ hmul hrec hsort hnz
        refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5, he6⟩, ?_⟩
        rw [eT, eC]
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
    recordShape := h₁.recordShape
    inductBlock := by
      intro addr ptr h h' cs a b nl ty np ni nc u blk i ev _ res good ha hld hblk
      rcases appCtx_split (c := c) (added := added) (ixAddr a) (ixAddr_not_marker a) res with
        hn | hold
      · exact hnew.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev hn good ha hld hblk
      · exact h₁.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev trivial hold good
          ha hld hblk
    projCtorTele := by
      intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl
      by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added ∨ ConstantInfo.projInfo tbl ∈ added
      · exact hnew.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl hm
      · obtain ⟨hc₁, -⟩ := old hctor' (fun e => hm (Or.inl e))
        have ei := keep _
          (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
        rw [ei] at htbl
        have htbl₁ : c.env.find? (projTableName
            (c.stored.κ (iprjAddr (ixAddr b) (ZMod.val i)))) = some (.projInfo tbl) := by
          rcases find?_append_cases_lift htbl with hm' | ho
          · exact absurd hm' (fun e => hm (Or.inr e))
          · exact ho
        exact h₁.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hc₁ htbl₁
    projFire := by
      refine h₁.projFire.step (fun _ _ hf => hext.find hf) (fun k tbl htbl hprop => ?_)
      by_cases hm : ConstantInfo.projInfo tbl ∈ added
      · exact Or.inr (hnew.projFire k tbl hm htbl hprop)
      · rcases find?_append_cases_lift htbl with hm' | ho
        · exact absurd hm' hm
        · exact Or.inl ho
    canonical := h₁.canonical
    storedRes := by
      intro a ci hf
      rw [Ctx.stored_key_of_find (c := appCtx c added) hf]
      exact Resolved.ne
    findRes := findRes₂
    ctorIndRes := by
      intro b i j cv nP nF hbh hf
      by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
      · exact hnew.ctorIndRes b i j cv nP nF hbh hf hm
      · obtain ⟨hf₁, -⟩ := old hf hm
        have hr := h₁.ctorIndRes b i j cv nP nF hbh hf₁
        rw [keep _ hr]
        exact hr
    ctorIndPerm := by
      intro a b i j cvT caps cv nP nF _ hf _ _ _
      have hr := findRes₂ a _ hf
      have e₂ : (appCtx c added).stored.κ a = keyOf c.t a := (appCtx c added).stored.key_eq hr
      rw [e₂] at hf
      exact Ctx.stored_projPermitted_of_find (c := appCtx c added) hf
    roleRes := by
      intro r a hf hi hb
      have hr := h₁.roleRes r a hf hi hb
      rw [keep _ hr]
      exact hr }

/-! ### Prefix-context (`Ctx.stored`) staged lift theorems -/

/-- **Stage 1 full `ScopedCtx` lift** (`env` → `env₁ = consBlockInds p₁ isRec cvTas 0 env`):
lifts `CoreEnvFacts`, `ScopedLoadFacts`, `CoreGood`, and `EnvExt` for `c.stored`. -/
theorem scopedCtx_lift_consBlockInds {c : Core.Ctx} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {calls : List (Call F)}
    (hef : Core.CoreEnvFacts c)
    (hlf : Core.ScopedLoadFacts c.stored)
    (hgood : Core.CoreGood c.stored calls)
    (heta : EtaStable c.env)
    (hnd : (cvTas.map (·.name)).Nodup)
    (hfresh : ∀ cv ∈ cvTas, c.env.find? cv.name = none)
    (hnt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T)
    (hnres : ∀ cv ∈ cvTas, cv.name ≠ unresolvedKey)
    (hwf : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve c.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true)
    (hnew : ∀ added : List (ConstantInfo .anon),
      consBlockInds p₁ isRec cvTas 0 c.env = ⟨added ++ c.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (appCtx c added).stored added) :
    let env₁ := consBlockInds p₁ isRec cvTas 0 c.env
    let c₁ : Core.Ctx := { c with env := env₁ }
    EnvExt c.env env₁ ∧
    Core.CoreEnvFacts c₁ ∧
    Core.ScopedLoadFacts c₁.stored ∧
    Core.CoreGood c₁.stored calls := by
  obtain ⟨hef₁, hext₁⟩ := coreEnvFacts_consBlockInds (isRec := isRec) hef hnd hfresh hnt hwf
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas 0
  have hloads₁ : Core.ScopedLoadFacts
      ({ c with env := consBlockInds p₁ isRec cvTas 0 c.env } : Core.Ctx).stored := by
    have hnl := hnew added (heq c.env) hmem
    have hextA : EnvExt c.env (appCtx c added).env := by
      simpa [appCtx, heq] using hext₁
    have hnresA : ∀ cn ∈ added, cn.name ≠ unresolvedKey := by
      intro cn hcn
      obtain ⟨cv, hcv, _, rfl⟩ := hmem cn hcn
      exact hnres cv hcv
    have hres := storedLoads_append hlf hextA hnresA heta hnl
    simpa [appCtx, heq] using hres
  exact ⟨hext₁, hef₁, hloads₁, coreGood_stored_lift hgood⟩

/-- **Stage 2 full `ScopedCtx` lift** (`env₁` → `env_ctors = consBlockCtors nP ctorsAs env₁`):
lifts `CoreEnvFacts`, `ScopedLoadFacts`, `CoreGood`, and `EnvExt` for `c₁.stored`. -/
theorem scopedCtx_lift_consBlockCtors {c₁ : Core.Ctx} {nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {calls : List (Call F)}
    (hef : Core.CoreEnvFacts c₁)
    (hlf : Core.ScopedLoadFacts c₁.stored)
    (hgood : Core.CoreGood c₁.stored calls)
    (heta : EtaStable c₁.env)
    (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, c₁.env.find? x.1.name = none)
    (hnt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T)
    (hnres : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.name ≠ unresolvedKey)
    (hwf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve c₁.env = true ∧ x.1.type.looseBVarsBounded 0 = true)
    (hnew : ∀ added : List (ConstantInfo .anon),
      consBlockCtors nP ctorsAs c₁.env = ⟨added ++ c₁.env.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 nP x.2) →
      NewLoads (appCtx c₁ added).stored added) :
    let env_ctors := consBlockCtors nP ctorsAs c₁.env
    let c₂ : Core.Ctx := { c₁ with env := env_ctors }
    EnvExt c₁.env env_ctors ∧
    Core.CoreEnvFacts c₂ ∧
    Core.ScopedLoadFacts c₂.stored ∧
    Core.CoreGood c₂.stored calls := by
  obtain ⟨hef₂, hext₂⟩ := coreEnvFacts_consBlockCtors (nP := nP) hef hnd hfresh hnt hwf
  obtain ⟨added, heq, hmem⟩ := consBlockCtors_added nP ctorsAs
  have hloads₂ : Core.ScopedLoadFacts
      ({ c₁ with env := consBlockCtors nP ctorsAs c₁.env } : Core.Ctx).stored := by
    have hnl := hnew added (heq c₁.env) hmem
    have hextA : EnvExt c₁.env (appCtx c₁ added).env := by
      simpa [appCtx, heq] using hext₂
    have hnresA : ∀ cn ∈ added, cn.name ≠ unresolvedKey := by
      intro cn hcn
      obtain ⟨cs, hcs, x, hx, rfl⟩ := hmem cn hcn
      exact hnres cs hcs x hx
    have hres := storedLoads_append hlf hextA hnresA heta hnl
    simpa [appCtx, heq] using hres
  exact ⟨hext₂, hef₂, hloads₂, coreGood_stored_lift hgood⟩

/-- **Stage 3 full `ScopedCtx` lift** (`env_ctors` → `env_recs = consBlockRecsT ... env_ctors`):
lifts `CoreEnvFacts`, `ScopedLoadFacts`, `CoreGood`, and `EnvExt` for `c₂.stored`, requiring
only `NewRecLoads` (the 3 non-vacuous recursor load clauses) and `NewRecEnvFacts`. -/
theorem scopedCtx_lift_consBlockRecsT {c₂ : Core.Ctx}
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    {calls : List (Call F)}
    (hef : Core.CoreEnvFacts c₂)
    (hlf : Core.ScopedLoadFacts c₂.stored)
    (hgood : Core.CoreGood c₂.stored calls)
    (heta : EtaStable c₂.env)
    (hfresh : ∀ o ∈ out, c₂.env.find? o.1.name = none)
    (hnt : ∀ o ∈ out, ∀ T : Key .anon, o.1.name ≠ projTableName T)
    (hnres : ∀ o ∈ out, o.1.name ≠ unresolvedKey)
    (hstore' : Ix.Kernel.Open.StoreInv (consBlockRecsT f res p 0 out c₂.env))
    (hnewRecEnv : NewRecEnvFacts c₂ (consBlockRecsT f res p 0 out c₂.env) out)
    (hnewRecLoads : ∀ added : List (ConstantInfo .anon),
      consBlockRecsT f res p 0 out c₂.env = ⟨added ++ c₂.env.consts⟩ →
      (∀ ci ∈ added, ∃ o ∈ out, ∃ mI rP rules, ci = .recInfo o.1 mI rP rules) →
      NewRecLoads (appCtx c₂ added).stored added) :
    let env_recs := consBlockRecsT f res p 0 out c₂.env
    let c₃ : Core.Ctx := { c₂ with env := env_recs }
    EnvExt c₂.env env_recs ∧
    Core.CoreEnvFacts c₃ ∧
    Core.ScopedLoadFacts c₃.stored ∧
    Core.CoreGood c₃.stored calls := by
  obtain ⟨hef₃, hext₃⟩ := coreEnvFacts_consBlockRecsT hef hfresh hnt hstore' hnewRecEnv
  obtain ⟨added, heq, hmem⟩ := consBlockRecsT_added f res p 0 out
  have hloads₃ : Core.ScopedLoadFacts
      ({ c₂ with env := consBlockRecsT f res p 0 out c₂.env } : Core.Ctx).stored := by
    have hnrl := hnewRecLoads added (heq c₂.env) hmem
    have hnl : NewLoads (appCtx c₂ added).stored added :=
      hnrl.toNewLoads (fun ci hci =>
        let ⟨o, _, mI, rP, rules, hci'⟩ := hmem ci hci
        ⟨o.1, mI, rP, rules, hci'⟩)
    have hextA : EnvExt c₂.env (appCtx c₂ added).env := by
      simpa [appCtx, heq] using hext₃
    have hnresA : ∀ cn ∈ added, cn.name ≠ unresolvedKey := by
      intro cn hcn
      obtain ⟨o, ho, _, _, _, rfl⟩ := hmem cn hcn
      exact hnres o ho
    have hres := storedLoads_append hlf hextA hnresA heta hnl
    simpa [appCtx, heq] using hres
  exact ⟨hext₃, hef₃, hloads₃, coreGood_stored_lift hgood⟩

/-! ### General `TableKeyed` `ScopedCtx` lifting -/

/-- Lift `ScopedLoadFacts` for any `TableKeyed` `ScopedCtx` across `env' = ⟨added ++ cS.env.consts⟩`
while keeping `cS.allowed` and `cS.key = keyOf cS.t` unchanged. -/
theorem scopedLoadFacts_lift_tableKeyed {cS : Core.ScopedCtx} [cS.TableKeyed]
    {added : List (ConstantInfo .anon)}
    (hlf : Core.ScopedLoadFacts cS)
    (hext : EnvExt cS.env ⟨added ++ cS.env.consts⟩)
    (heta : EtaStable cS.env)
    (hnew : NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added) :
    Core.ScopedLoadFacts (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) := by
  let env' : Env .anon := ⟨added ++ cS.env.consts⟩
  let cS' : Core.ScopedCtx := liftScopedCtx cS env'
  have hκeq : cS'.κ = cS.κ := rfl
  have hκtab : cS.κ = keyOf cS.t := cS.κ_eq
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      env'.find? (cS'.κ x) = some y → y ∉ added → cS.env.find? (cS.κ x) = some y := by
    intro x y hf hne
    rcases find?_append_cases_lift hf with hm | ho
    · exact absurd hm hne
    · exact ho
  have fam : ∀ {b : _root_.Address} {i : Nat},
      cS'.FamAt b i → cS.FamAt b i ∨ FamNew cS' added b i := by
    intro b i hfam
    rcases hfam with ⟨cv, caps, hf⟩ | ⟨j, cv, nP, nF, hf⟩
    · by_cases hm : ConstantInfo.indInfo cv caps ∈ added
      · exact Or.inr (Or.inl ⟨cv, caps, hf, hm⟩)
      · exact Or.inl (Or.inl ⟨cv, caps, old hf hm⟩)
    · by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
      · exact Or.inr (Or.inr ⟨j, cv, nP, nF, hf, hm⟩)
      · exact Or.inl (Or.inr ⟨j, cv, nP, nF, old hf hm⟩)
  have goodOld : ∀ {cs : List (Call F)}, CoreGood cS' cs → CoreGood cS cs :=
    fun g => ⟨g.noCollision, g.bounded, g.allAllowed⟩
  refine {
    getCI := by
      intro addr ptr h h' cs a ev hal _ good ha
      by_cases hhit : ∃ cn ∈ added, cn.name = keyOf cS.t (ixAddr a)
      · exact hnew.getCI addr ptr h h' cs a ev good.raw ha hhit
      · obtain ⟨ci, hf, hrep⟩ := hlf.getCI addr ptr h h' cs a ev hal
          (by rw [hκtab]; exact Resolved.ne) (goodOld good) ha
        exact ⟨ci, hext.find hf, hrep⟩
    getCprj := by
      intro bp ptr i j h h' cs b ev hal hfam good hb
      rcases fam hfam with hold | hn
      · obtain ⟨h0, hall⟩ := hlf.getCprj bp ptr i j h h' cs b ev hal hold (goodOld good) hb
        refine ⟨h0, fun cv nP nF hf => ?_⟩
        by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
        · exact (hnew.getCprj bp ptr i j h h' cs b ev
            (Or.inr ⟨_, cv, nP, nF, hf, hm⟩) good.raw hb).2 cv nP nF hf
        · exact hall cv nP nF (old hf hm)
      · exact hnew.getCprj bp ptr i j h h' cs b ev hn good.raw hb
    getIprj := by
      intro bp ptr i h h' cs b ev hal hfam good hb
      rcases fam hfam with hold | hn
      · obtain ⟨ci, hf, hrep⟩ := hlf.getIprj bp ptr i h h' cs b ev hal hold (goodOld good) hb
        exact ⟨ci, hext.find hf, hrep⟩
      · exact hnew.getIprj bp ptr i h h' cs b ev hn good.raw hb
    indRecord := hlf.indRecord
    inductRecord := by
      intro addr ptr h h' cs a nl ty np ni nc u blk idx ev hal _ good ha hld
      by_cases hhit : ∃ cn ∈ added, cn.name = keyOf cS.t (ixAddr a)
      · exact hnew.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev hhit good ha hld
      · exact hlf.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev hal
          (by rw [hκtab]; exact Resolved.ne) good ha hld
    projTables := by
      intro bp ip ptr h h' cs b i ev hal good hb hip hfam hperm
      rcases fam hfam with hold | hn
      · obtain ⟨⟨ci, hf, hrep⟩, htab⟩ :=
          hlf.projTables bp ip ptr h h' cs b i ev hal good hb hip hold
            (cS.projPermitted_of_tableKeyed _)
        refine ⟨⟨ci, hext.find hf, hrep⟩, ?_⟩
        intro sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hctor' hbind
        by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added
        · exact (hnew.projTables bp ip ptr h h' cs b i ev good hb hip
            (Or.inr ⟨j, cvC, nP, nF, hctor', hm⟩) hperm).2 sap sptr nl ty np u blk h1 h2 cs1 s
            evS gS hsS hldS hbS j cvC nP nF hctor' hbind
        · obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
            htab sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF
              (old hctor' hm) hbind
          refine ⟨tbl, hext.find ht1, ht2, ht3, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
          intro f hf'
          obtain ⟨hp, hth⟩ := ht8 f hf'
          exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      · exact hnew.projTables bp ip ptr h h' cs b i ev good hb hip hn hperm
    projTablesAt := by
      intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb hperm evG hgG hs hld hblk
        j cvC nP nF hctor' hnF
      by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added
      · exact hnew.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb
          evG hgG hs hld hblk j cvC nP nF hctor' hm hnF
      · obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
          hlf.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb hperm evG hgG
            hs hld hblk j cvC nP nF (old hctor' hm) hnF
        refine ⟨tbl, hext.find ht1, ht2, ht3, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
        intro f hf'
        obtain ⟨hp, hth⟩ := ht8 f hf'
        exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
    unitLike := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT hfew hfC
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvC nPc 0 ∈ added
      · exact hnew.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld
          hb hfT hfew hfC hm
      · obtain ⟨hu1, hu2, hu3⟩ := hlf.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc
          ev good ha hld hb (old hfT (fun e => hm (Or.inl e))) hfew
          (old hfC (fun e => hm (Or.inr e)))
        exact ⟨hu1, hu2, hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)⟩
    unitLikeRaw := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps ev hal _ good ha hld hb hfT hfew hz hn
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added
      · exact hnew.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev good ha hld hb
          hfT hm hfew hz hn
      · obtain ⟨hu1, hu2, hu3⟩ := hlf.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev
          hal (by rw [hκtab]; exact Resolved.ne) good ha hld hb (old hfT hm) hfew
          ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, hz.allowed, hz.good,
            hz.blockRep, hz.zeroFields⟩
          ⟨hn.ap, hn.before, hn.after, hn.calls, hn.observed, hn.allowed, hn.good, hn.parentRep⟩
        exact ⟨hu1, hu2, hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)⟩
    eta := by
      intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
        hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa
      by_cases hm : ConstantInfo.ctorInfo cvc cnP cnF ∈ added ∨ ConstantInfo.indInfo cvT caps ∈ added
      · exact hnew.eta ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
          hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa hm
      · have hC₁ := old hfC (fun e => hm (Or.inl e))
        have hT₁ := old hfT (fun e => hm (Or.inr e))
        obtain ⟨⟨he1, he2, he3, he4, he5⟩, huse⟩ := hlf.eta ac b sa i j cvc cvT caps cnP cnF us l
          bp ptr nl ty np u blk idx h1 h2 cs1 hC₁ hnm hpos ev good hb hld hT₁ hmod hsort hnz hrec
          hsa
        exact ⟨⟨he1, he2, he3, he4, he5⟩,
          ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
            heta _ _ cvT cvc caps cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩⟩
    etaIota := by
      intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb
        hfT hfC hmul hrec hsort hnz
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvc cnP cnF ∈ added
      · exact hnew.etaIota pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev
          good hpa hld hb hfT hfC hmul hrec hsort hnz hm
      · have hT₁ := old hfT (fun e => hm (Or.inl e))
        have hC₁ := old hfC (fun e => hm (Or.inr e))
        obtain ⟨⟨he1, he2, he3, he4, he5, he6⟩, huse⟩ := hlf.etaIota pp ptr nl ty u blk h1 h2 cs1
          pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb hT₁ hC₁ hmul hrec hsort hnz
        exact ⟨⟨he1, he2, he3, he4, he5, he6⟩,
          ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
            heta _ _ cvT cvc caps cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩⟩
    recordShape := hlf.recordShape
    inductBlock := by
      intro addr ptr h h' cs a b nl ty np ni nc u blk i ev hal _ good ha hld hblk
      by_cases hhit : ∃ cn ∈ added, cn.name = keyOf cS.t (ixAddr a)
      · exact hnew.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev hhit good ha hld
          hblk
      · exact hlf.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev hal
          (by rw [hκtab]; exact Resolved.ne) good ha hld hblk
    projCtorTele := by
      intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl
      by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added ∨ ConstantInfo.projInfo tbl ∈ added
      · exact hnew.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl hm
      · have hc₁ := old hctor' (fun e => hm (Or.inl e))
        have htbl₁ : cS.env.find? (projTableName
            (cS.κ (iprjAddr (ixAddr b) (ZMod.val i)))) = some (.projInfo tbl) := by
          rcases find?_append_cases_lift htbl with hm' | ho
          · exact absurd hm' (fun e => hm (Or.inr e))
          · exact ho
        exact hlf.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hc₁ htbl₁
    projFire := by
      refine hlf.projFire.step (fun _ _ hf => hext.find hf) (fun k tbl htbl hprop => ?_)
      by_cases hm : ConstantInfo.projInfo tbl ∈ added
      · exact Or.inr (hnew.projFire k tbl hm htbl hprop)
      · rcases find?_append_cases_lift htbl with hm' | ho
        · exact absurd hm' hm
        · exact Or.inl ho
    canonical := hlf.canonical
    storedRes := fun a _ _ => by rw [hκeq, hκtab]; exact Resolved.ne
    findRes := fun a _ _ => by rw [hκeq, hκtab]; exact Resolved.ne
    ctorIndRes := fun _ _ _ _ _ _ _ _ => by rw [hκeq, hκtab]; exact Resolved.ne
    ctorIndPerm := fun a _ _ _ _ _ _ _ _ _ _ _ _ _ => cS'.projPermitted_of_tableKeyed a
    roleRes := fun _ a _ _ _ => by rw [hκeq, hκtab]; exact Resolved.ne }

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_assoc [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleSound.union [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleSound.unionList [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_ann_left [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_inf_left [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_srt_left [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_wh_left [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_ann_right [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_inf_right [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_srt_right [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_wh_right [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_ann_left [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_inf_left [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_srt_left [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_wh_left [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.Disjoint.symm []
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_ann_right_of_disjoint [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_inf_right_of_disjoint [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_srt_right_of_disjoint [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.union_wh_right_of_disjoint [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_ann_right_of_disjoint [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_inf_right_of_disjoint [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_srt_right_of_disjoint [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_union_wh_right_of_disjoint [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleSound.atEnv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.atEnv_ann_self [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.atEnv_inf_self [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.atEnv_srt_self [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.atEnv_wh_self [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OracleTables.disjoint_atEnv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.envExt_append_of_fresh [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.envExt_consBlockInds_of_fresh [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.envExt_consBlockCtors_of_fresh [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.envExt_consBlockRecsT_of_fresh [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreEnvFacts_append [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreEnvFacts_append_noRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreEnvFacts_consBlockInds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreEnvFacts_consBlockCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreEnvFacts_consBlockRecsT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreGood_liftScopedCtx [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreGood_stored_lift [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.NewRecLoads.toNewLoads [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedLoads_append [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedCtx_lift_consBlockInds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedCtx_lift_consBlockCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedCtx_lift_consBlockRecsT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedLoadFacts_lift_tableKeyed [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
