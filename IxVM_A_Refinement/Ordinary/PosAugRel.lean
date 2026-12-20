import IxVM_A_Refinement.Ordinary.BridgePositivity

/-! # Concrete `PosRel` instantiation for `BridgePositivity.ScopedPosAugBridge`

Instantiates the abstract relation `Rel : Nat → Nat → KExpr → KExpr → Prop` and
`ScopedPosAugBridge T cS ctx [] [] rc blocks Rel` required by
`BridgePositivity.positivity_and_classes_of_scoped`.

`PosRel ctx d_circ dep e_raw e_nest` relates a circuit-level expression `e_raw` at opening depth
`d_circ` (where `fvar 0 .. ctx.nP - 1` are parameters and `fvar ctx.nP .. d_circ - 1` are opened
binder variables) to a `nestCrest`-rewritten expression `e_nest` at `NestCtx` depth
`dep = d_circ + ctx.names.length` (where `fvar ctx.nP .. ctx.hiAt 0 - 1` are member holes standing
for `M.{ctx.lps} (fvar 0) .. (fvar (ctx.nP - 1))` and `fvar (ctx.hiAt 0) .. dep - 1` are the
corresponding opened binder variables shifted by `ctx.names.length`).

Discharged unconditionally in this module:
- `PosRel.hrelPi`, `PosRel.hrelForall`
- `PosRelExpr.nestOcc_eq_mentionsAny`, `PosRelExpr.instantiate1`,
  `PosRelExpr.inv_forallE_left`, `PosRelExpr.inv_mkAppN_const_member`,
  `PosRelExpr.inv_mkAppN_const_nonMember`
- `collect_spine_tm_uncond` (no `Bounded` needed)
- `expr_mentions_block_zero_any`, `list_any_mentions_block_zero_any` (given `caddr_is_peer = 0`)
- `check_valid_ind_app_arity_and_idxFree` (unpacking `Obs.«KernelCheck::check_valid_ind_app».obs`)
- `posRel_hletTm` (via `Core.SubstAux.gall` + `Core.instShift_eq_instantiate1`, given `Bounded`)

Remaining narrow hypotheses are isolated in `PosAugRelHyps`:
1. `whnfGood`: `CoreGood cS` on observed `KernelWhnf::whnf` calls.
2. `whnfTransport`: transporting `rulesJ.whnf cS.env d_circ e_raw w_raw` across `PosRel ctx` to
   `(oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧ PosRel ctx d_circ dep w_raw w_nest`.
3. `caddrNotMem`: `caddr_is_peer [ca, blocks] = 0 → ctx.names.contains (cS.κ (ixAddr a)) = false`.
4. `mentionsOne`: `expr_mentions_block [p, blocks] = v ≠ 0 → exprMentionsAny ctx.names E = true`
   (sound for `Let`-free terms; a `Let` node's unused value or type could otherwise trigger `1`).
5. `memBlockInfo`: `Ingress::get_ci` + `addr_list_contains [blocks, cblk]` member/arity agreement
   and `args.length` field bound `< 18446744069414584321`.
6. `contKeyBridge`: container auxiliary-class obligations (`nestContainer`, `nestCtorsResolved`,
   `n ≠ quotName`, parameter scoping, `nestInstType`, full arity, `ContKeyOk`) checked by
   `AuxClassesTrace` rather than `PosAugTrace.contApp`.
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement
open IxVM.Refinement.Core (KExpr KKey KLevel bmeta ixAddr addrTy kexprEnum kexprListEnum addrListEnum)
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000

/-! ## Section 1: `exprMentionsAny` and `PosRelExpr` / `PosRel` -/

/-- Whether any constant in `names` appears in `e`, matching both `KernelCheck::expr_mentions_block`
and `Expr.nestOcc` (ignoring `.fvar` annotations and `.proj` structure keys). -/
def exprMentionsAny (names : List (Key .anon)) : KExpr → Bool
  | .bvar _ => false
  | .fvar _ _ => false
  | .sort _ => false
  | .lit _ => false
  | .const n _ => names.contains n
  | .app f a => exprMentionsAny names f || exprMentionsAny names a
  | .lam t b _ => exprMentionsAny names t || exprMentionsAny names b
  | .forallE t b _ => exprMentionsAny names t || exprMentionsAny names b
  | .letE t v b _ => exprMentionsAny names t || exprMentionsAny names v || exprMentionsAny names b
  | .proj _ _ s => exprMentionsAny names s

theorem exprMentionsAny_mkAppN (names : List (Key .anon)) (f : KExpr) :
    ∀ (args : List KExpr),
      exprMentionsAny names (Expr.mkAppN f args) =
        (exprMentionsAny names f || args.any (exprMentionsAny names))
  | [] => by simp [Expr.mkAppN]
  | a :: as => by
    simp only [Expr.mkAppN, List.any_cons]
    rw [exprMentionsAny_mkAppN names (.app f a) as]
    simp only [exprMentionsAny, Bool.or_assoc]

private theorem exprMentionsAny_liftLooseBVars (names : List (Key .anon)) (n : Nat) :
    ∀ (c : Nat) (e : KExpr),
      exprMentionsAny names (Expr.liftLooseBVars n c e) = exprMentionsAny names e
  | c, .bvar i => by
    simp only [Expr.liftLooseBVars]
    split <;> rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names n c f,
      exprMentionsAny_liftLooseBVars names n c a]
  | c, .lam t b _ => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names n c t,
      exprMentionsAny_liftLooseBVars names n (c + 1) b]
  | c, .forallE t b _ => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names n c t,
      exprMentionsAny_liftLooseBVars names n (c + 1) b]
  | c, .letE t v b _ => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names n c t,
      exprMentionsAny_liftLooseBVars names n c v, exprMentionsAny_liftLooseBVars names n (c + 1) b]
  | c, .proj _ _ s => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names n c s]

private theorem exprMentionsAny_instShift_false (names : List (Key .anon)) (V : KExpr)
    (hV : exprMentionsAny names V = false) :
    ∀ (B : KExpr) (j : Nat),
      exprMentionsAny names B = false →
      exprMentionsAny names (Core.instShift V j B) = false
  | .bvar i, j, _ => by
    simp only [Core.instShift, Expr.instantiate1Lift]
    split
    · rw [exprMentionsAny_liftLooseBVars]; exact hV
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const _ _, _, hB => hB
  | .app f a, j, hB => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨exprMentionsAny_instShift_false names V hV f j hB.1,
      exprMentionsAny_instShift_false names V hV a j hB.2⟩
  | .lam t b _, j, hB => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨exprMentionsAny_instShift_false names V hV t j hB.1,
      exprMentionsAny_instShift_false names V hV b (j + 1) hB.2⟩
  | .forallE t b _, j, hB => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨exprMentionsAny_instShift_false names V hV t j hB.1,
      exprMentionsAny_instShift_false names V hV b (j + 1) hB.2⟩
  | .letE t v b _, j, hB => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨⟨exprMentionsAny_instShift_false names V hV t j hB.1.1,
      exprMentionsAny_instShift_false names V hV v j hB.1.2⟩,
      exprMentionsAny_instShift_false names V hV b (j + 1) hB.2⟩
  | .proj _ _ s, j, hB => by
    simp only [exprMentionsAny] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny]
    exact exprMentionsAny_instShift_false names V hV s j hB

/-- Structural relation between a raw circuit-side expression `e_raw` and a `nestCrest`-rewritten
expression `e_nest`:
- Parameter variables `fvar i` (`i < ctx.nP`) match `fvar i`.
- Member hole variables `fvar (ctx.nP + m)` (`m < ctx.names.length`) match full parameter
  applications `Expr.mkAppN (.const ctx.names[m] us) ps` with `ps = [fvar 0, …, fvar (ctx.nP - 1)]`.
- Opened binder variables `fvar i` (`ctx.hiAt 0 ≤ i`) match `fvar (i - ctx.names.length)`.
- Non-member constants match identically (with `ctx.names.contains n = false`). -/
inductive PosRelExpr (ctx : NestCtx .anon) : KExpr → KExpr → Prop where
  | bvar {i : Nat} : PosRelExpr ctx (.bvar i) (.bvar i)
  | fvarParam {i : Nat} {ty₁ ty₂ : KExpr} (hi : i < ctx.nP) :
      PosRelExpr ctx (.fvar i ty₁) (.fvar i ty₂)
  | fvarHole {m : Nat} {us : List Level} {ps : List KExpr} {ty : KExpr}
      (hm : m < ctx.names.length)
      (hus : us = ctx.lps.map .param)
      (hps : ps.length = ctx.nP)
      (hps_fvar : ∀ j (hj : j < ctx.nP), ∃ t, ps[j]'(hps.symm ▸ hj) = .fvar j t) :
      PosRelExpr ctx (Expr.mkAppN (.const (ctx.names[m]'hm) us) ps) (.fvar (ctx.nP + m) ty)
  | fvarBinder {i : Nat} {ty₁ ty₂ : KExpr} (hi : ctx.hiAt 0 ≤ i) :
      PosRelExpr ctx (.fvar (i - ctx.names.length) ty₁) (.fvar i ty₂)
  | sort {u₁ u₂ : Level} : PosRelExpr ctx (.sort u₁) (.sort u₂)
  | const {n : KKey} {us : List Level} (hnotMem : ctx.names.contains n = false) :
      PosRelExpr ctx (.const n us) (.const n us)
  | app {f₁ f₂ a₁ a₂ : KExpr} :
      PosRelExpr ctx f₁ f₂ → PosRelExpr ctx a₁ a₂ → PosRelExpr ctx (.app f₁ a₁) (.app f₂ a₂)
  | lam {t₁ t₂ b₁ b₂ : KExpr} {bm₁ bm₂ : BinderMeta} :
      PosRelExpr ctx t₁ t₂ → PosRelExpr ctx b₁ b₂ →
      PosRelExpr ctx (.lam t₁ b₁ bm₁) (.lam t₂ b₂ bm₂)
  | forallE {t₁ t₂ b₁ b₂ : KExpr} {bm₁ bm₂ : BinderMeta} :
      PosRelExpr ctx t₁ t₂ → PosRelExpr ctx b₁ b₂ →
      PosRelExpr ctx (.forallE t₁ b₁ bm₁) (.forallE t₂ b₂ bm₂)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂ : KExpr} {l₁ l₂ : LetMeta} :
      PosRelExpr ctx t₁ t₂ → PosRelExpr ctx v₁ v₂ → PosRelExpr ctx b₁ b₂ →
      PosRelExpr ctx (.letE t₁ v₁ b₁ l₁) (.letE t₂ v₂ b₂ l₂)
  | lit {l : Literal} : PosRelExpr ctx (.lit l) (.lit l)
  | proj {c : KKey} {i : Nat} {s₁ s₂ : KExpr} :
      PosRelExpr ctx s₁ s₂ → PosRelExpr ctx (.proj c i s₁) (.proj c i s₂)

/-- Concrete `Rel` for `BridgePositivity.ScopedPosAugBridge`: locks `d_circ` and `dep` at
`ctx.nP ≤ d_circ` and `dep = d_circ + ctx.names.length`, and relates `e_raw` and `e_nest` by
`PosRelExpr ctx`. -/
def PosRel (ctx : NestCtx .anon) (d_circ dep : Nat) (e_raw e_nest : KExpr) : Prop :=
  ctx.nP ≤ d_circ ∧ d_circ + ctx.names.length = dep ∧ PosRelExpr ctx e_raw e_nest

theorem PosRelExpr.nestOcc_eq_mentionsAny {ctx : NestCtx .anon} {e_raw e_nest : KExpr}
    (hr : PosRelExpr ctx e_raw e_nest) :
    e_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = exprMentionsAny ctx.names e_raw := by
  induction hr with
  | bvar => rfl
  | fvarParam hi =>
    simp only [Expr.nestOcc, exprMentionsAny, decide_eq_false_iff_not]
    omega
  | @fvarHole m _ _ _ hm _ _ _ =>
    have hhi : ctx.nP + m < ctx.hiAt 0 := by simp [NestCtx.hiAt]; omega
    rw [exprMentionsAny_mkAppN]
    simp [Expr.nestOcc, exprMentionsAny, hhi, List.getElem_mem hm]
  | fvarBinder hi =>
    simp only [Expr.nestOcc, exprMentionsAny, decide_eq_false_iff_not]
    omega
  | sort | lit => rfl
  | const _ => simp [Expr.nestOcc, exprMentionsAny]
  | app _ _ ihf iha => simp [Expr.nestOcc, exprMentionsAny, ihf, iha]
  | lam _ _ iht ihb => simp [Expr.nestOcc, exprMentionsAny, iht, ihb]
  | forallE _ _ iht ihb => simp [Expr.nestOcc, exprMentionsAny, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp [Expr.nestOcc, exprMentionsAny, iht, ihv, ihb]
  | proj _ ihs => simp [Expr.nestOcc, exprMentionsAny, ihs]

private theorem instantiate1_mkAppN (v : KExpr) (k : Nat) :
    ∀ (f : KExpr) (args : List KExpr),
      (Expr.mkAppN f args).instantiate1 v k =
        Expr.mkAppN (f.instantiate1 v k) (args.map (·.instantiate1 v k))
  | _, [] => rfl
  | f, a :: as => by
    simp only [Expr.mkAppN, List.map_cons]
    rw [instantiate1_mkAppN v k (.app f a) as]
    rfl

theorem PosRelExpr.instantiate1 {ctx : NestCtx .anon} {e₁ e₂ v₁ v₂ : KExpr}
    (he : PosRelExpr ctx e₁ e₂) (hv : PosRelExpr ctx v₁ v₂) :
    ∀ (k : Nat), PosRelExpr ctx (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  induction he with
  | bvar =>
    intro k
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar
  | fvarParam hi =>
    intro k; exact .fvarParam hi
  | @fvarHole m us ps ty hm hus hps hps_fvar =>
    intro k
    rw [instantiate1_mkAppN]
    have hmap : ps.map (·.instantiate1 v₁ k) = ps := by
      apply List.ext_getElem (by simp)
      intro j hj₁ hj₂
      simp only [List.getElem_map]
      obtain ⟨t, ht⟩ := hps_fvar j (hps ▸ hj₂)
      rw [ht]
      rfl
    rw [hmap]
    exact .fvarHole hm hus hps hps_fvar
  | fvarBinder hi =>
    intro k; exact .fvarBinder hi
  | sort =>
    intro k; exact .sort
  | const hnotMem =>
    intro k; exact .const hnotMem
  | app _ _ ihf iha =>
    intro k; exact .app (ihf k) (iha k)
  | lam _ _ iht ihb =>
    intro k; exact .lam (iht k) (ihb (k + 1))
  | forallE _ _ iht ihb =>
    intro k; exact .forallE (iht k) (ihb (k + 1))
  | letE _ _ _ iht ihv ihb =>
    intro k; exact .letE (iht k) (ihv k) (ihb (k + 1))
  | lit =>
    intro k; exact .lit
  | proj _ ihs =>
    intro k; exact .proj (ihs k)

private theorem mkAppN_snoc_local : ∀ (As : List KExpr) (H A : KExpr),
    Expr.mkAppN H (As ++ [A]) = .app (Expr.mkAppN H As) A
  | [], _, _ => rfl
  | B :: As, H, A => mkAppN_snoc_local As (.app H B) A

private theorem mkAppN_const_ne_forallE (c : KKey) (us : List Level) (ps : List KExpr)
    (a b : KExpr) (bm : BinderMeta) :
    Expr.mkAppN (.const c us) ps ≠ .forallE a b bm := by
  cases ps using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x =>
    rw [mkAppN_snoc_local]
    intro h; cases h

private theorem mkAppN_fvar_ne_forallE (i : Nat) (ty : KExpr) (args : List KExpr)
    (a b : KExpr) (bm : BinderMeta) :
    Expr.mkAppN (.fvar i ty) args ≠ .forallE a b bm := by
  cases args using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x =>
    rw [mkAppN_snoc_local]
    intro h; cases h

private theorem mkAppN_const_inj {c₁ c₂ : KKey} {us₁ us₂ : List Level} {ps₁ ps₂ : List KExpr}
    (h : Expr.mkAppN (.const c₁ us₁) ps₁ = Expr.mkAppN (.const c₂ us₂) ps₂) :
    c₁ = c₂ ∧ us₁ = us₂ ∧ ps₁ = ps₂ := by
  have hfn := congrArg Expr.getAppFn h
  have hargs := congrArg Expr.getAppArgs h
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at hfn
  rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at hargs
  simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, Expr.const.injEq] at hfn hargs
  exact ⟨hfn.1, hfn.2, hargs⟩

theorem PosRelExpr.inv_forallE_left {ctx : NestCtx .anon} {a_raw b_raw w_nest : KExpr}
    {bm₁ : BinderMeta}
    (hr : PosRelExpr ctx (.forallE a_raw b_raw bm₁) w_nest) :
    ∃ a_nest b_nest bm₂, w_nest = .forallE a_nest b_nest bm₂ ∧
      PosRelExpr ctx a_raw a_nest ∧ PosRelExpr ctx b_raw b_nest := by
  generalize he : Expr.forallE a_raw b_raw bm₁ = e_raw at hr
  cases hr with
  | fvarHole => exact absurd he.symm (mkAppN_const_ne_forallE _ _ _ _ _ _)
  | forallE ha hb =>
    cases he
    exact ⟨_, _, _, rfl, ha, hb⟩
  | bvar | fvarParam _ | fvarBinder _ | sort | const _ | app _ _ | lam _ _ | letE _ _ _
  | lit | proj _ => cases he

/-- Unconditional `hrelPi` for `PosRel ctx`. -/
theorem PosRel.hrelPi {ctx : NestCtx .anon} {d_circ dep : Nat}
    {ty_raw a_nest b_nest : KExpr} {bm : BinderMeta}
    (hr : PosRel ctx d_circ dep ty_raw (.forallE a_nest b_nest bm)) :
    ∃ a_raw b_raw bm_raw, ty_raw = .forallE a_raw b_raw bm_raw := by
  rcases hr with ⟨_, _, hre⟩
  cases hre with
  | forallE _ _ => exact ⟨_, _, _, rfl⟩

/-- Unconditional `hrelForall` for `PosRel ctx`. -/
theorem PosRel.hrelForall {ctx : NestCtx .anon} {d_circ dep : Nat}
    {a_raw b_raw a_nest b_nest : KExpr} {ℓ : KLevel} {bm : BinderMeta}
    (hr : PosRel ctx d_circ dep (.forallE a_raw b_raw (bmeta ℓ)) (.forallE a_nest b_nest bm)) :
    PosRel ctx d_circ dep a_raw a_nest ∧
    PosRel ctx (d_circ + 1) (dep + 1)
      (b_raw.instantiate1 (.fvar d_circ a_raw))
      (b_nest.instantiate1 (.fvar dep a_nest)) := by
  rcases hr with ⟨hnp, hdep, hre⟩
  obtain ⟨a_nest', b_nest', bm', hEq, ha, hb⟩ := hre.inv_forallE_left
  injection hEq with h1 h2 _
  subst h1 h2
  refine ⟨⟨hnp, hdep, ha⟩, by omega, by omega, ?_⟩
  have hhi : ctx.hiAt 0 ≤ dep := by simp [NestCtx.hiAt]; omega
  have hv : PosRelExpr ctx (.fvar d_circ a_raw) (.fvar dep a_nest) := by
    have hsub : dep - ctx.names.length = d_circ := by omega
    simpa [hsub] using (PosRelExpr.fvarBinder (ctx := ctx) (ty₁ := a_raw) (ty₂ := a_nest) hhi)
  exact hb.instantiate1 hv 0

private theorem forall₂_append_local {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

theorem PosRelExpr.inv_mkAppN_const_member {ctx : NestCtx .anon}
    (hnd : ctx.names.Nodup) {m : Nat} {c : KKey} {us_raw : List Level}
    (hm : m < ctx.names.length) (hc : ctx.names[m]'hm = c) :
    ∀ (args_raw : List KExpr) {w_nest : KExpr},
      PosRelExpr ctx (Expr.mkAppN (.const c us_raw) args_raw) w_nest →
      ctx.nP ≤ args_raw.length ∧
      ∃ ty idx_args_nest,
        w_nest = Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest ∧
        List.Forall₂ (PosRelExpr ctx) (args_raw.drop ctx.nP) idx_args_nest := by
  intro args_raw
  induction args_raw using List.reverseRecOn with
  | nil =>
    intro w_nest hr
    simp only [Expr.mkAppN] at hr
    generalize he : Expr.const c us_raw = e_raw at hr
    cases hr with
    | const hnotMem =>
      cases he
      have hmem : ctx.names.contains c = true :=
        List.contains_iff_mem.mpr (hc ▸ List.getElem_mem hm)
      rw [hmem] at hnotMem
      cases hnotMem
    | @fvarHole m' us' ps' ty hm' _ hps _ =>
      have ⟨hcEq, _, hpsEq⟩ := mkAppN_const_inj (ps₂ := []) he.symm
      have hmn : m' = m := by
        have hget : ctx.names[m']'hm' = ctx.names[m]'hm := hcEq.trans hc.symm
        exact (List.Nodup.getElem_inj_iff hnd).mp hget
      subst hmn
      have hnp0 : ctx.nP = 0 := by rw [← hps, hpsEq]; rfl
      refine ⟨by omega, ty, [], rfl, ?_⟩
      simp [hnp0]
    | bvar | fvarParam _ | fvarBinder _ | sort | app _ _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | append_singleton xs a ih =>
    intro w_nest hr
    rw [mkAppN_snoc_local] at hr
    generalize he : Expr.app (Expr.mkAppN (.const c us_raw) xs) a = e_raw at hr
    cases hr with
    | @fvarHole m' us' ps' ty hm' _ hps _ =>
      rw [← mkAppN_snoc_local] at he
      have ⟨hcEq, _, hpsEq⟩ := mkAppN_const_inj he.symm
      have hmn : m' = m := by
        have hget : ctx.names[m']'hm' = ctx.names[m]'hm := hcEq.trans hc.symm
        exact (List.Nodup.getElem_inj_iff hnd).mp hget
      subst hmn
      have hlen : (xs ++ [a]).length = ctx.nP := by rw [← hpsEq, hps]
      refine ⟨by omega, ty, [], rfl, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      exact .nil
    | app hf ha =>
      cases he
      obtain ⟨hge, ty, idx_xs, rfl, hfor⟩ := ih hf
      refine ⟨by simp; omega, ty, idx_xs ++ [_], (mkAppN_snoc_local idx_xs _ _).symm, ?_⟩
      rw [List.drop_append_of_le_length hge]
      exact forall₂_append_local hfor (.cons ha .nil)
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he

theorem PosRelExpr.inv_mkAppN_const_nonMember {ctx : NestCtx .anon}
    {n : KKey} {us_raw : List Level} (hnotMem : ctx.names.contains n = false) :
    ∀ (args_raw : List KExpr) {w_nest : KExpr},
      PosRelExpr ctx (Expr.mkAppN (.const n us_raw) args_raw) w_nest →
      ∃ args_nest,
        w_nest = Expr.mkAppN (.const n us_raw) args_nest ∧
        List.Forall₂ (PosRelExpr ctx) args_raw args_nest := by
  intro args_raw
  induction args_raw using List.reverseRecOn with
  | nil =>
    intro w_nest hr
    simp only [Expr.mkAppN] at hr
    generalize he : Expr.const n us_raw = e_raw at hr
    cases hr with
    | const _ =>
      cases he
      exact ⟨[], rfl, .nil⟩
    | @fvarHole m' _ _ _ hm' _ _ _ =>
      have ⟨hcEq, _, _⟩ := mkAppN_const_inj (ps₂ := []) he.symm
      have hmem : ctx.names.contains n = true :=
        List.contains_iff_mem.mpr (hcEq ▸ List.getElem_mem hm')
      rw [hmem] at hnotMem
      cases hnotMem
    | bvar | fvarParam _ | fvarBinder _ | sort | app _ _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | append_singleton xs a ih =>
    intro w_nest hr
    rw [mkAppN_snoc_local] at hr
    generalize he : Expr.app (Expr.mkAppN (.const n us_raw) xs) a = e_raw at hr
    cases hr with
    | @fvarHole m' _ _ _ hm' _ _ _ =>
      rw [← mkAppN_snoc_local] at he
      have ⟨hcEq, _, _⟩ := mkAppN_const_inj he.symm
      have hmem : ctx.names.contains n = true :=
        List.contains_iff_mem.mpr (hcEq ▸ List.getElem_mem hm')
      rw [hmem] at hnotMem
      cases hnotMem
    | app hf ha =>
      cases he
      obtain ⟨xs_nest, rfl, hfor⟩ := ih hf
      exact ⟨xs_nest ++ [_], (mkAppN_snoc_local xs_nest _ _).symm,
        forall₂_append_local hfor (.cons ha .nil)⟩
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he

/-! ## Section 2: Circuit-level helpers (`expr_inst1`, `collect_spine`, `expr_mentions_block`,
`list_any_mentions_block`, `check_valid_ind_app`) -/

/-- Discharges `hletTm` for `BridgePositivity.positivity_and_classes_of_scoped` from
`Core.SubstAux.gall` and `Core.instShift_eq_instantiate1`, given `Bounded` on the observed
`KernelSubst::expr_inst1` call. -/
theorem posRel_hletTm {cS : Core.ScopedCtx} {calls : List (Call F)}
    (hinstBd : ∀ {b v b' : SV} {h h₁ : Heap F},
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      ∃ cs, ObsFn W "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ cs ∧
        IxVM.Consistency.Bounded cs)
    {d_circ : Nat} {Γ : Nat → KExpr} {v b b' : SV} {h h₁ : Heap F} {v_raw b_raw : KExpr}
    (hv : Core.Tm cS.κ d_circ Γ h 0 v_raw v)
    (hb : Core.Tm cS.κ d_circ Γ h 1 b_raw b)
    (hobs : ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁) :
    Core.Tm cS.κ d_circ Γ h₁ 0 (Core.instShift v_raw 0 b_raw) b' := by
  obtain ⟨cs, ev, hbd⟩ := hinstBd hobs
  have hinst := Core.SubstAux.gall cS.κ .expr_inst1 [b, v, .field 0] h b' h₁ cs ev
    b v (0 : F) rfl hbd d_circ Γ b_raw v_raw
    (by simpa using hb) hv
  rw [Core.instShift_eq_instantiate1 (Core.Tm.looseBVarsBounded hv) 0 b_raw]
  simpa using hinst

private theorem spineChain_tm_local {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {k : Nat} {h : Heap F} {e hd : SV} {ps : List SV}
    (sc : Core.SpineChain h e hd ps) :
    ∀ {E : KExpr}, Core.Tm κ d Γ h k E e →
      ∃ H As, Core.Tm κ d Γ h k H hd ∧
        List.Forall₂ (fun A p => Core.Tm κ d Γ h k A p) As ps ∧
        E = Expr.mkAppN H As := by
  induction sc with
  | head _ _ =>
    intro E hE
    exact ⟨E, [], hE, .nil, rfl⟩
  | app ld _ ih =>
    intro E hE
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hE.app_of_load ld
    obtain ⟨H, As, hH, hAs, rfl⟩ := ih hf
    exact ⟨H, As ++ [Ea], hH, forall₂_append_local hAs (.cons ha .nil), (mkAppN_snoc_local As H Ea).symm⟩

/-- Unconditional `KernelTypes::collect_spine` soundness on `Core.Tm` (no `Bounded` needed). -/
theorem collect_spine_tm_uncond {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
    {e hd sp : SV} {h h' : Heap F} {E : KExpr}
    (hobs : Observed "KernelTypes::collect_spine" [e] h (.tuple [hd, sp]) h')
    (hE : Core.Tm κ d Γ h k E e) :
    ∃ H As, Core.Tm κ d Γ h' k H hd ∧
      RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h' As sp ∧
      E = Expr.mkAppN H As := by
  obtain ⟨cs, ev⟩ := hobs
  obtain ⟨ps, hch, -, hrep⟩ := Core.collect_spine_chain_tup ev
  obtain ⟨H, As, hH, hAs, hmk⟩ :=
    spineChain_tm_local (hch.mono ev.heap_extends) (hE.mono ev.heap_extends)
  exact ⟨H, As, hH, Core.repList_of_eq_forall₂ hrep hAs, hmk⟩

private theorem tm_const_of_load_local {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p ap lsp : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Const" [ap, lsp])) :
    ∃ a us ls, E = .const (κ (ixAddr a)) us ∧
      Bytes.RepAddressRef addrTy h a ap ∧
      KernelLevels.RepKLevelList h ls lsp ∧
      Core.LvEqList us ls := by
  cases hE with
  | const cell ra rls hus =>
    rw [Core.loadValue_enum_cell cell] at ld
    injection ld with hval
    injection hval with _ _ hargs
    injection hargs with ha hargs
    injection hargs with hl _
    subst ha hl
    exact ⟨_, _, _, rfl, ra, rls, hus⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld
    simp at ld

private theorem tm_bvar_of_load_local {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p iv : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "BVar" [iv])) :
    (∃ j, E = .bvar j) ∨ (∃ j t, E = .fvar j t) := by
  cases hE with
  | bvarLocal _ _ _ => exact Or.inl ⟨_, rfl⟩
  | bvarFree _ _ _ _ => exact Or.inr ⟨_, _, rfl⟩
  | sort cell _ _ | const cell _ _ _ | app cell _ _ | lam cell _ _ _
  | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _ | litStr cell _ _
  | proj cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld
    simp at ld

private theorem tm_sort_of_load_local {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p lp : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Srt" [lp])) :
    ∃ u, E = .sort u := by
  cases hE with
  | sort _ _ _ => exact ⟨_, rfl⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | const cell _ _ _ | app cell _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld
    simp at ld

private theorem tm_lit_of_load_local {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p lv : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Lit" [lv])) :
    ∃ l, E = .lit l := by
  cases hE with
  | litNat _ _ _ => exact ⟨_, rfl⟩
  | litStr _ _ _ => exact ⟨_, rfl⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | proj cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld
    simp at ld

private theorem tm_proj_of_load_local {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p ap iv ep : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Proj" [ap, iv, ep])) :
    ∃ c i Es, E = .proj c i Es ∧ Core.Tm κ d Γ h k Es ep := by
  cases hE with
  | proj cell _ re =>
    rw [Core.loadValue_enum_cell cell] at ld
    injection ld with hval
    injection hval with _ _ hargs
    injection hargs with _ hargs
    injection hargs with _ hargs
    injection hargs with he _
    subst he
    exact ⟨_, _, _, rfl, re⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld
    simp at ld

private theorem loadValue_mono_local {h₁ h₂ : Heap F} {p v : SV}
    (ext : Heap.Extends h₁ h₂) (ld : loadValue h₁ p = .ok v) :
    loadValue h₂ p = .ok v := by
  cases p with
  | ptr t addr =>
    simp only [loadValue] at ld ⊢
    cases hget : h₁[addr]? with
    | none => rw [hget] at ld; cases ld
    | some val =>
      rw [hget] at ld
      rw [ext.getElem?_eq hget]
      exact ld
  | field _ | tuple _ | construct _ _ _ =>
    simp only [loadValue] at ld ⊢; exact ld

private theorem expr_mentions_block_zero_any_go {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h h' : Heap F},
      Heap.Extends hStart h →
      Bytes.RepAddressRef addrTy h a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h (.field 0) h' →
      names.contains (cS.κ (ixAddr a)) = false)
    {d k : Nat} {Γ : Nat → KExpr} {E : KExpr} {pe : SV} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hext : Heap.Extends hStart h)
    (hE : Core.Tm cS.κ d Γ h k E pe)
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [pe, blocks] h (.field 0) h' cs) :
    exprMentionsAny names E = false := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .BVar (ld12 := ld) .. =>
    rcases tm_bvar_of_load_local hE ld with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | .Srt (ld12 := ld) .. =>
    obtain ⟨_, rfl⟩ := tm_sort_of_load_local hE ld; rfl
  | .Lit (ld12 := ld) .. =>
    obtain ⟨_, rfl⟩ := tm_lit_of_load_local hE ld; rfl
  | .Const (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
    obtain ⟨a, _, _, rfl, ha, _, _⟩ := tm_const_of_load_local hE ld
    exact hcaddrNotMem hext ha
      ⟨_, ev_peer, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
  | .App_n1 (he138 := hr) .. | .Lam_n1 (he226 := hr) .. | .Forall_n1 (he314 := hr) ..
  | .Let_n1 (he401 := hr) .. | .Let_other_n1 (he443 := hr) .. =>
    exact nomatch hr
  | .App_other (cs115 := cs1) (cs148 := cs2) (ld12 := ld) (ev117 := ev1) (hne141 := hne1)
      (ev150 := ev2) (hc167 := hc) .. =>
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hE.app_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hmf := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext hf ev1
      have hma := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (ha.mono ev1.heap_extends) ev2
      simp [exprMentionsAny, hmf, hma]
    · exact absurd hv1 hne1
  | .Lam_other (cs203 := cs1) (cs236 := cs2) (ld12 := ld) (ev205 := ev1) (hne229 := hne1)
      (ev238 := ev2) (hc255 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, ht, hb, _⟩ := hE.lam_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hmt := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext ht ev1
      have hmb := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (hb.mono ev1.heap_extends) ev2
      simp [exprMentionsAny, hmt, hmb]
    · exact absurd hv1 hne1
  | .Forall_other (cs291 := cs1) (cs324 := cs2) (ld12 := ld) (ev293 := ev1) (hne317 := hne1)
      (ev326 := ev2) (hc343 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, ht, hb, _⟩ := hE.forallE_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hmt := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext ht ev1
      have hmb := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (hb.mono ev1.heap_extends) ev2
      simp [exprMentionsAny, hmt, hmb]
    · exact absurd hv1 hne1
  | .Let_other_other (cs420 := cs2) (cs453 := cs3) (ld12 := ld) (ev380 := ev1) (ev422 := ev2)
      (hne446 := hne2) (ev455 := ev3) (hc472 := hc) .. =>
    obtain ⟨_, Ev, Eb, rfl, _, hv, hb⟩ := hE.letE_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev2 with hv2_0 | hv2_1
    · rw [hv2_0] at ev2
      have hmv := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (hv.mono ev1.heap_extends) ev2
      have hmb := expr_mentions_block_zero_any_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx]))
        (hext.trans (ev1.heap_extends.trans ev2.heap_extends))
        (hb.mono (ev1.heap_extends.trans ev2.heap_extends)) ev3
      exact exprMentionsAny_instShift_false names Ev hmv Eb 0 hmb
    · exact absurd hv2_1 hne2
  | .Proj (cs516 := cs1) (ld12 := ld) (ev518 := ev1) (hc535 := hc) .. =>
    obtain ⟨_, _, Es, rfl, hes⟩ := tm_proj_of_load_local hE ld
    simp only [exprMentionsAny]
    exact expr_mentions_block_zero_any_go hcaddrNotMem
      (fun _ hx => hsub _ (by simp [hc, hx])) hext hes ev1
termination_by cs.length
decreasing_by all_goals (subst hc; simp <;> omega)

/-- Multi-member `KernelCheck::expr_mentions_block = 0` soundness on `Core.Tm` at any `(d, k, Γ)`. -/
theorem expr_mentions_block_zero_any {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks pe : SV} {d k : Nat} {Γ : Nat → KExpr} {E : KExpr}
    {hStart h h' : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      names.contains (cS.κ (ixAddr a)) = false)
    (hext : Heap.Extends hStart h)
    (hE : Core.Tm cS.κ d Γ h k E pe)
    (hobs : ObservedIn calls "KernelCheck::expr_mentions_block" [pe, blocks] h (.field 0) h') :
    exprMentionsAny names E = false := by
  obtain ⟨cs, ev, _, hsub⟩ := hobs
  exact expr_mentions_block_zero_any_go hcaddrNotMem hsub hext hE ev

private theorem list_any_mentions_block_zero_any_go {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      names.contains (cS.κ (ixAddr a)) = false)
    {d : Nat} {Γ : Nat → KExpr} :
    ∀ {es : List KExpr} {pes : SV} {h h' : Heap F} {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ calls) →
      Heap.Extends hStart h →
      RepList kexprListEnum (fun h₀ X p₀ => Core.Tm cS.κ d Γ h₀ 0 X p₀) h es pes →
      ObsFn W "KernelCheck::list_any_mentions_block" [pes, blocks] h (.field 0) h' cs →
      ∀ x ∈ es, exprMentionsAny names x = false := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ _ _ x hx; cases hx
  | cons e rest ih =>
    intro pes h h' cs hsub hext hrep ev
    cases hrep with
    | cons hcell he hrest =>
      match Obs.«KernelCheck::list_any_mentions_block».obs ev with
      | .Nil (ld12 := ld) .. =>
        rw [Core.loadValue_enum_cell hcell] at ld; simp at ld
      | .Cons_n1 (he75 := hr) .. => exact nomatch hr
      | .Cons_other (ld12 := ld) (ev54 := ev1) (hne78 := hne1) (ev87 := ev2) (hc104 := hc) .. =>
        rw [Core.loadValue_enum_cell hcell] at ld
        injection ld with hval
        injection hval with _ _ hargs
        injection hargs with hx hargs
        injection hargs with htl _
        subst hx htl
        rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
        · rw [hv0] at ev1
          have hhd := expr_mentions_block_zero_any_go hcaddrNotMem
            (fun _ hx => hsub _ (by simp [hc, hx])) hext he ev1
          have htl' := ih (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
            (hrest.mono (fun _ _ _ _ ext r => r.mono ext) ev1.heap_extends) ev2
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hhd
          · exact htl' x hmem
        · exact absurd hv1 hne1

/-- Multi-member `KernelCheck::list_any_mentions_block = 0` soundness on `Core.Tm` lists. -/
theorem list_any_mentions_block_zero_any {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks pes : SV} {d : Nat} {Γ : Nat → KExpr} {es : List KExpr}
    {hStart h h' : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      names.contains (cS.κ (ixAddr a)) = false)
    (hext : Heap.Extends hStart h)
    (hrep : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm cS.κ d Γ h₀ 0 X p₀) h es pes)
    (hobs : ObservedIn calls "KernelCheck::list_any_mentions_block" [pes, blocks] h (.field 0) h') :
    ∀ x ∈ es, exprMentionsAny names x = false := by
  obtain ⟨cs, ev, _, hsub⟩ := hobs
  exact list_any_mentions_block_zero_any_go hcaddrNotMem hsub hext hrep ev

private theorem klength_tm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
    {xs : List KExpr} {l r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [l] h r h' cs)
    (hl : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h xs l) :
    r = .field (xs.length : F) ∧ h' = h := by
  have ev' : ObsFn W (Instance.mk "Lists::length" [(.ptr (.named "KernelTypes::KExprNode" []))]).symbol
      [l] h r h' cs := by
    rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev
  have hl' : RepList (Instance.mk "Lists::Node" [(.ptr (.named "KernelTypes::KExprNode" []))]).symbol
      (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h xs l := by
    rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl
  exact Lib.Lists.length_spec ev' hl'

private theorem kdrop_tm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
    {xs : List KExpr} {l r : SV} {cnt : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hcnt : cnt < 18446744069414584321)
    (ev : ObsFn W Obs.Names.«Lists::drop<&KernelTypes::KExprNode>» [l, .field (cnt : F)] h r h' cs)
    (hl : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h xs l) :
    cnt ≤ xs.length ∧
      RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h (xs.drop cnt) r ∧
      h' = h := by
  have hval : ZMod.val (cnt : F) = cnt := ZMod.val_natCast_of_lt hcnt
  have hres := Lib.Lists.drop_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
    (R := fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) cnt hval
    (by rw [Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)
  rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, hval] at hres
  exact hres

/-- Unpacks `KernelCheck::check_valid_ind_app` directly on `Core.Tm` lists to extract
`args_raw.length = ctx.nP + nIdx` and `∀ x ∈ args_raw.drop ctx.nP, exprMentionsAny ctx.names x = false`. -/
theorem check_valid_ind_app_arity_and_idxFree {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {calls : List (Call F)} {d : Nat} {Γ : Nat → KExpr} {a : Bytes.Address} {args_raw : List KExpr}
    {caddr us pargs blocks tlen r : SV} {hStart h h' : Heap F} {nIdx : Nat}
    (hcaddrNotMem : ∀ {a₀ : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a₀ ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a₀)) = false)
    (hgetCi : ∀ {ptr : SV} {h₀ h₁ : Heap F} {cnl cty cnp cni cnc cuns cblk cidx : SV},
      Bytes.RepAddressRef addrTy h₀ a caddr →
      ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
      loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
      cnp = .field (ctx.nP : F) ∧ cni = .field (nIdx : F))
    (hext : Heap.Extends hStart h)
    (hca : Bytes.RepAddressRef addrTy h a caddr)
    (hargs : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm cS.κ d Γ h₀ 0 X p₀) h args_raw pargs)
    (hargs_lt : args_raw.length < 18446744069414584321)
    (hsum_lt : ctx.nP + nIdx < 18446744069414584321)
    (hvalid : ObservedIn calls "KernelCheck::check_valid_ind_app" [caddr, us, pargs, blocks, tlen] h r h') :
    args_raw.length = ctx.nP + nIdx ∧
      ∀ x ∈ args_raw.drop ctx.nP, exprMentionsAny ctx.names x = false := by
  obtain ⟨cs, ev, _, hsub⟩ := hvalid
  match Obs.«KernelCheck::check_valid_ind_app».obs ev with
  | .run (ev17 := ev_ci) (ld11 := ld_ci) (ev100 := ev_lvls) (ev148 := ev_len)
      (op170 := op_add) (heq173 := heq_len) (ev187 := ev_bvars) (ev257 := ev_drop)
      (ev243 := ev_any) (heq287 := hvany) (hc292 := hc) .. =>
    obtain ⟨hcnp, hcni⟩ := hgetCi hca
      ⟨_, ev_ci, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩ ld_ci
    subst hcnp hcni
    have e1 := ev_ci.heap_extends.trans ev_lvls.heap_extends
    have hargs1 := hargs.mono (fun _ _ _ _ ext r => r.mono ext) e1
    obtain ⟨hvlen, hm138⟩ := klength_tm ev_len hargs1
    subst hm138
    rw [Decl.evalBinOp_add_nat ctx.nP nIdx op_add, hvlen] at heq_len
    have hlenEq : args_raw.length = ctx.nP + nIdx := by
      have hcast : ((args_raw.length : Nat) : F) = ((ctx.nP + nIdx : Nat) : F) := by
        simpa [Nat.cast_add] using Aiur.Value.field.inj heq_len
      have h1 : ZMod.val (args_raw.length : F) = args_raw.length :=
        ZMod.val_natCast_of_lt hargs_lt
      have h2 : ZMod.val ((ctx.nP + nIdx : Nat) : F) = ctx.nP + nIdx :=
        ZMod.val_natCast_of_lt hsum_lt
      have := congrArg ZMod.val hcast
      omega
    have e2 := ev_bvars.heap_extends
    have hargs2 := hargs1.mono (fun _ _ _ _ ext r => r.mono ext) e2
    obtain ⟨_, hdropRep, hm247⟩ := kdrop_tm (by omega) ev_drop hargs2
    subst hm247
    rw [hvany] at ev_any
    exact ⟨hlenEq, list_any_mentions_block_zero_any hcaddrNotMem
      (hext.trans (e1.trans e2)) hdropRep
      ⟨_, ev_any, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩⟩

/-! ## Section 3: Narrow hypotheses and `ScopedPosAugBridge` instantiation -/

/-- Narrow remaining hypotheses needed to instantiate `ScopedPosAugBridge T cS ctx [] [] calls rc blocks
hStart (PosRel ctx)` for `BridgePositivity.positivity_and_classes_of_scoped`. -/
structure PosAugRelHyps (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (cS : Core.ScopedCtx) (ctx : NestCtx .anon)
    (calls : List (Call F)) (rc blocks : SV) (hStart : Heap F) : Prop where
  /-- Observed `KernelWhnf::whnf` calls satisfy `ObsCoreGood cS`. -/
  whnfGood : ∀ {dom types w h₁ h₂},
    ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂ →
    ObsCoreGood cS "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂
  /-- WHNF transport across `PosRel ctx` into `oracleOps T`. -/
  whnfTransport : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
    rulesJ.whnf cS.env d_circ e_raw w_raw →
    PosRel ctx d_circ dep e_raw e_nest →
    ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest
  /-- `KernelCheck::caddr_is_peer = 0` means the constant is not a block member. -/
  caddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
    Heap.Extends hStart h₀ →
    Bytes.RepAddressRef addrTy h₀ a ca →
    ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
    ctx.names.contains (cS.κ (ixAddr a)) = false
  /-- `KernelCheck::expr_mentions_block ≠ 0` implies `exprMentionsAny ctx.names E = true`
  (holds unconditionally on `Let`-free terms when `caddr_is_peer = 1` implies membership). -/
  mentionsOne : ∀ {d_circ k : Nat} {Γ : Nat → KExpr} {p v : SV} {h₀ h₁ : Heap F} {e : KExpr},
    Heap.Extends hStart h₀ →
    Core.Tm cS.κ d_circ Γ h₁ k e p →
    ObservedIn calls "KernelCheck::expr_mentions_block" [p, blocks] h₀ v h₁ →
    v ≠ .field 0 →
    exprMentionsAny ctx.names e = true
  /-- Member-block metadata agreement on `Ingress::get_ci` + `addr_list_contains [blocks, cblk]`:
  membership matches `ctx.names`, parameter/index counts match `ctx.nP` and `nestArity ctx c`,
  and the spine length is below the Goldilocks field modulus. -/
  memBlockPos : ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx : SV}
      {h₀ h₁ h₂ : Heap F},
    Heap.Extends hStart h₀ →
    Bytes.RepAddressRef addrTy h₀ a caddr →
    ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
    loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
    ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₁ (.field 1) h₂ →
    ∃ (m nIdx : Nat) (hm : m < ctx.names.length),
      ctx.names[m]'hm = cS.κ (ixAddr a) ∧
      ctx.nP + nIdx = nestArity ctx (cS.κ (ixAddr a)) ∧
      ctx.nP + nIdx < 18446744069414584321 ∧
      (∀ {ptr' cnl' cty' cnp' cni' cnc' cuns' cblk' cidx' : SV} {h₃ h₄ : Heap F},
        Bytes.RepAddressRef addrTy h₃ a caddr →
        ObservedIn calls "Ingress::get_ci" [caddr] h₃ ptr' h₄ →
        loadValue h₄ ptr' = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
          [cnl', cty', cnp', cni', cnc', cuns', cblk', cidx']) →
        cnp' = .field (ctx.nP : F) ∧ cni' = .field (nIdx : F))
  /-- Non-member-block metadata agreement on `Ingress::get_ci` + `addr_list_contains ≠ 1`. -/
  memBlockNeg : ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx vmem : SV}
      {h₀ h₁ h₂ : Heap F},
    Heap.Extends hStart h₀ →
    Bytes.RepAddressRef addrTy h₀ a caddr →
    ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
    loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
    ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₁ vmem h₂ →
    vmem ≠ .field 1 →
    ctx.names.contains (cS.κ (ixAddr a)) = false ∧
      ∃ nPc : Nat, cnp = .field (nPc : F) ∧ nPc < 18446744069414584321
  /-- Observed application spines have length below the Goldilocks modulus. -/
  argsBound : ∀ {d_circ : Nat} {Γ : Nat → KExpr} {wv head args : SV} {h₀ h₁ : Heap F}
      {H : KExpr} {As : List KExpr},
    ObservedIn calls "KernelTypes::collect_spine" [wv] h₀ (.tuple [head, args]) h₁ →
    Core.Tm cS.κ d_circ Γ h₀ 0 (Expr.mkAppN H As) wv →
    As.length < 18446744069414584321
  /-- Auxiliary-class container obligations for `contAppBridge` (checked by `AuxClassesTrace`). -/
  contKeyBridge : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
    ctx.names.contains n = false →
    nPc ≤ args_nest.length →
    (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
    (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
    ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
      nestContainer ctx n = some (nPc, ctors) ∧
      nestCtorsResolved ctx.find? n = true ∧
      n ≠ quotName ∧
      (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
      nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
        .ok (nIdx, ctyE) ∧
      args_nest.length = nPc + nIdx ∧
      ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE

private theorem forall₂_all_neg_nestOcc {ctx : NestCtx .anon} :
    ∀ {xs ys : List KExpr},
      List.Forall₂ (PosRelExpr ctx) xs ys →
      (∀ x ∈ xs, exprMentionsAny ctx.names x = false) →
      ys.all (fun y => !y.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true
  | [], [], .nil, _ => rfl
  | x :: xs, y :: ys, .cons hxy hrest, hall => by
    have hx : exprMentionsAny ctx.names x = false := hall x (by simp)
    have hy : y.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
      rw [hxy.nestOcc_eq_mentionsAny, hx]
    have htl := forall₂_all_neg_nestOcc hrest (fun z hz => hall z (by simp [hz]))
    simp [hy, htl]

private theorem forall₂_drop_local {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons _ h => forall₂_drop_local n h

/-- Concrete instantiation of `ScopedPosAugBridge` for `PosRel ctx`. -/
theorem scopedPosAugBridge_posRel {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {calls : List (Call F)} {rc blocks : SV} {hStart : Heap F}
    (hnd : ctx.names.Nodup)
    (hparamsLen : ctx.params.length = ctx.nP)
    (hh : PosAugRelHyps eqLvl T cS ctx calls rc blocks hStart) :
    ScopedPosAugBridge eqLvl T cS ctx [] [] calls rc blocks hStart (PosRel ctx) where
  whnfGood := hh.whnfGood
  freeBridge := by
    intro d_circ dep Γ dom h h' e_raw e_nest hext htm hzero hrel
    obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hh.whnfTransport .refl hrel
    have hfree_raw := expr_mentions_block_zero_any hh.caddrNotMem hext htm hzero
    exact ⟨w_nest, hwhnf, by simp only [List.length_nil]; rw [hre.nestOcc_eq_mentionsAny, hfree_raw]⟩
  whnfFreeBridge := by
    intro d_circ dep Γ wv h₂ h' e_raw w_raw e_nest hext hred hw_tm hw_zero hrel
    obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hh.whnfTransport hred hrel
    have hfree_raw := expr_mentions_block_zero_any hh.caddrNotMem hext hw_tm hw_zero
    exact ⟨w_nest, hwhnf, by simp only [List.length_nil]; rw [hre.nestOcc_eq_mentionsAny, hfree_raw]⟩
  piBridge := by
    intro d_circ dep Γ wv v₂ idom ibody bi h₂ h₃ h₄ e_raw a_raw b_raw e_nest ℓ
      hext hred hw hne₂ hload ha_tm hb_tm hidom hrel
    obtain ⟨w_nest, hwhnf, hnp, hdep, hre⟩ := hh.whnfTransport hred hrel
    obtain ⟨a_nest, b_nest, bm, rfl, ha_rel, hb_rel⟩ := hre.inv_forallE_left
    have ha_free_raw := expr_mentions_block_zero_any hh.caddrNotMem (hext.trans hw.heap_extends) ha_tm hidom
    have ha_free_nest : a_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
      rw [ha_rel.nestOcc_eq_mentionsAny, ha_free_raw]
    have hocc_raw : exprMentionsAny ctx.names (.forallE a_raw b_raw (bmeta ℓ)) = true := by
      obtain ⟨cs, ev, _, hsub⟩ := hw
      have e23 := ev.heap_extends
      match Obs.«KernelCheck::expr_mentions_block».obs ev with
      | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) ..
      | .Const (ld12 := ld) .. | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) ..
      | .Lam_n1 (ld12 := ld) .. | .Lam_other (ld12 := ld) ..
      | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) .. | .Let_other_other (ld12 := ld) ..
      | .Proj (ld12 := ld) .. =>
        have ld' := loadValue_mono_local e23 ld
        rw [ld'] at hload; simp at hload
      | .Forall_n1 (ld12 := ld) (ev293 := ev1) (he315 := hmEq) (hc316 := hc) .. =>
        subst hmEq
        have ld' := loadValue_mono_local e23 ld
        rw [ld'] at hload
        injection hload with hval
        injection hval with _ _ hargs
        injection hargs with hdomEq _
        subst hdomEq
        have ha1 := hh.mentionsOne hext ha_tm
          ⟨_, ev1, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
          (fun h0 => one_ne_zero (Aiur.Value.field.inj h0))
        simp [exprMentionsAny, ha1]
      | .Forall_other (ld12 := ld) (ev293 := ev1) (ev326 := ev2) (hc343 := hc) .. =>
        have ld' := loadValue_mono_local e23 ld
        rw [ld'] at hload
        injection hload with hval
        injection hval with _ _ hargs
        injection hargs with hdomEq hargs
        injection hargs with hbodyEq _
        subst hdomEq hbodyEq
        have hb1 := hh.mentionsOne (hext.trans ev1.heap_extends) hb_tm
          ⟨_, ev2, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩ hne₂
        simp [exprMentionsAny, hb1]
    have hocc_nest : (Expr.forallE a_nest b_nest bm).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true := by
      rw [hre.nestOcc_eq_mentionsAny, hocc_raw]
    have hrel_step := (PosRel.hrelForall ⟨hnp, hdep, hre⟩).2
    exact ⟨a_nest, b_nest, bm, hwhnf, by simpa using hocc_nest, by simpa using ha_free_nest, hrel_step⟩
  memberAppBridge := by
    intro d_circ dep Γ types wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
      tlen r h₂ h₃ h₄ h₅ h₆ h₇ h' e_raw w_raw e_nest
      hext hred hw_tm hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hmem hlen hvalid hrel
    obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hh.whnfTransport hred hrel
    have e23 := hw.heap_extends
    obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl⟩ :=
      collect_spine_tm_uncond hspine.toObserved (hw_tm.mono e23)
    obtain ⟨a, us_raw, _, rfl, ha_ref, _, _⟩ := tm_const_of_load_local hH_tm hloadH
    have hext4 : Heap.Extends hStart h₄ := hext.trans (e23.trans hspine.heap_extends)
    obtain ⟨m, nIdx, hm, hname, harity, hsum_lt, hgetCi⟩ :=
      hh.memBlockPos hext4 ha_ref hci hloadCi hmem
    obtain ⟨hge, ty, idx_args_nest, rfl, hfor_idx⟩ :=
      hre.inv_mkAppN_const_member hnd hm hname args_raw
    have hargs_lt := hh.argsBound hspine (hw_tm.mono e23)
    have e47 := hci.heap_extends.trans (hmem.heap_extends.trans hlen.heap_extends)
    have ha_ref7 := Bytes.repAddressRef_heapMono₂ addrTy e47 ha_ref
    have hargs_rep7 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e47
    obtain ⟨hlenEq, hdropFree⟩ :=
      check_valid_ind_app_arity_and_idxFree hh.caddrNotMem hgetCi (hext4.trans e47) ha_ref7 hargs_rep7
        hargs_lt hsum_lt hvalid
    have hhole : nestHoleAt ctx [] (ctx.nP + m) =
        some ⟨⟨ctx.names[m]'hm, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩ := by
      simp [nestHoleAt, NestCtx.rootHoles, hm]
    have hocc : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).nestOcc
        ctx.names ctx.nP (ctx.hiAt 0) = true := by
      rw [hre.nestOcc_eq_mentionsAny, exprMentionsAny_mkAppN, ← hname]
      simp [exprMentionsAny, List.getElem_mem hm]
    have hfn : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppFn =
        .fvar (ctx.nP + m) ty := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hargsNest : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppArgs =
        idx_args_nest := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    have hidxFree : idx_args_nest.all
        (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
      forall₂_all_neg_nestOcc hfor_idx hdropFree
    have hlenIdx : idx_args_nest.length + ctx.params.length =
        nestArity ctx (ctx.names[m]'hm) := by
      have hlenDrop : idx_args_nest.length = (args_raw.drop ctx.nP).length :=
        hfor_idx.length_eq.symm
      rw [hlenDrop, List.length_drop, hparamsLen, hname, ← harity]
      omega
    refine ⟨ctx.nP + m, Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest, ty,
      ⟨⟨ctx.names[m]'hm, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩,
      hwhnf, hocc, mkAppN_fvar_ne_forallE _ _ _, hfn, hhole, ?_, ?_⟩
    · rw [hargsNest]; exact hidxFree
    · rw [hargsNest]; exact hlenIdx
  contAppBridge := by
    intro d_circ dep Γ wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx vmem
      alen dropped h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h' e_raw w_raw e_nest
      hext hred hw_tm hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hnotMem hvmem
      halen hge hdrop hidxFreeV hrel
    obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hh.whnfTransport hred hrel
    have e23 := hw.heap_extends
    obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl⟩ :=
      collect_spine_tm_uncond hspine.toObserved (hw_tm.mono e23)
    obtain ⟨a, us_raw, _, rfl, ha_ref, _, _⟩ := tm_const_of_load_local hH_tm hloadH
    have hext4 : Heap.Extends hStart h₄ := hext.trans (e23.trans hspine.heap_extends)
    obtain ⟨hnotMemKey, nPc, hcnp, hnPc_lt⟩ := hh.memBlockNeg hext4 ha_ref hci hloadCi hnotMem hvmem
    subst hcnp
    obtain ⟨args_nest, rfl, hfor_args⟩ :=
      hre.inv_mkAppN_const_nonMember hnotMemKey args_raw
    have hargs_lt := hh.argsBound hspine (hw_tm.mono e23)
    have e46 := hci.heap_extends.trans hnotMem.heap_extends
    have hargs_rep6 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e46
    obtain ⟨csLen, evLen, _, _⟩ := halen
    obtain ⟨hvalLen, hm67⟩ := klength_tm evLen hargs_rep6
    subst hm67
    rw [hvalLen] at hge
    obtain ⟨csGe, evGe, _, _⟩ := hge
    obtain ⟨_, _, hltSpec, _, _⟩ := Lib.less_than_fields_field evGe
    have hnPc_le_raw : nPc ≤ args_raw.length := by
      have h1 : ZMod.val (args_raw.length : F) = args_raw.length :=
        ZMod.val_natCast_of_lt hargs_lt
      have h2 : ZMod.val (nPc : F) = nPc :=
        ZMod.val_natCast_of_lt hnPc_lt
      have hneLt : ¬ (ZMod.val (args_raw.length : F) < ZMod.val (nPc : F)) := by
        intro hlt
        have h10 := hltSpec.2 hlt
        cases h10
      omega
    have hnPc_le : nPc ≤ args_nest.length := by
      rw [← hfor_args.length_eq]; exact hnPc_le_raw
    have hargs_rep8 := hargs_rep6.mono (fun _ _ _ _ ext r => r.mono ext) evGe.heap_extends
    obtain ⟨csDrop, evDrop, _, _⟩ := hdrop
    obtain ⟨_, hdropRep, hm89⟩ := kdrop_tm hnPc_lt evDrop hargs_rep8
    subst hm89
    have hext8 := hext4.trans (e46.trans evGe.heap_extends)
    have hdropFreeRaw := list_any_mentions_block_zero_any hh.caddrNotMem hext8 hdropRep hidxFreeV
    have hdropFreeNest : (args_nest.drop nPc).all
        (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
      forall₂_all_neg_nestOcc (forall₂_drop_local nPc hfor_args) hdropFreeRaw
    have hocc_raw : exprMentionsAny ctx.names (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_raw) = true :=
      hh.mentionsOne hext (hw_tm.mono e23) hw hne₂
    have hocc_nest : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).nestOcc
        ctx.names ctx.nP (ctx.hiAt 0) = true := by
      rw [hre.nestOcc_eq_mentionsAny, hocc_raw]
    obtain ⟨nIdx, ctyE, ctors, hcont, hres, hquot, hparamScope, hinst, hfull, hkey⟩ :=
      hh.contKeyBridge hnotMemKey hnPc_le hdropFreeNest hocc_nest
    have hfn : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppFn =
        .const (cS.κ (ixAddr a)) us_raw := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hga : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppArgs =
        args_nest := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    refine ⟨nPc, nIdx, Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest, ctyE,
      cS.κ (ixAddr a), us_raw, ctors, hwhnf, hocc_nest, mkAppN_const_ne_forallE _ _ _, hfn,
      hnotMemKey, hcont, hres, ?_, ?_, hquot, ?_, ?_, ?_, ?_⟩
    · rw [hga]; exact hnPc_le
    · rw [hga]; exact hdropFreeNest
    · rw [hga]; exact hparamScope
    · rw [hga]; exact hinst
    · rw [hga]; exact hfull
    · rw [hga]; exact hkey

/-! ## Section 4: Top-level assembly with `BridgePositivity.positivity_and_classes_of_scoped` -/

/-- Instantiates `BridgePositivity.positivity_and_classes_of_scoped` with `Rel := PosRel ctx`,
discharging `hb`, `hrelPi`, `hrelForall`, and `hletTm` from `PosAugRelHyps` and `hinstBd`. -/
theorem positivity_and_classes_of_posRel {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)} {rd : ClassRead .anon}
    {calls : List (Call F)} {rc block paramsV blockLevelV entries members nl np : SV}
    {hAux hAux' : Heap F}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hnd : p.memberNames.Nodup)
    (hctxNd : ctx.names.Nodup)
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas cS.env.find? = .ok (ctx, holes))
    (haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hread : classRead p.nP (classNPcOf p.toBlockShape (mkFEnv cS.env)) p.recs = some rd)
    (hkeyScope : ∀ k ∈ rd.classes,
      ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hkeyAnnot : ∀ k ∈ rd.classes, ∀ x ∈ (classKeyCanon ctx.params k).ds,
      ∃ x', rulesJ.annot cS.env p.nP x x')
    (hlen : p.toBlockShape.k ≤ rd.classes.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p.toBlockShape.k → rd.classes[t]? = some k →
      p.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ rd.classes.drop p.toBlockShape.k, k.ind ∉ p.memberNames)
    (hmajor : ∀ k ∈ rd.classes, ∀ ds' : List (Expr .anon),
      (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate cS.env p.nP) = .ok ds' →
      ClassMajorOk eqLvl T cS.env p.toBlockShape ctorsAs ctx.params
        { classKeyCanon ctx.params k with ds := ds' })
    (hinstBd : ∀ {b v b' : SV} {h h₁ : Heap F},
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      ∃ cs, ObsFn W "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ cs ∧
        IxVM.Consistency.Bounded cs)
    (hunifTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
        c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false))
    (hposTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
          PosAugRelHyps eqLvl T cS ctx calls rc blocks h ∧
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
          (oracleOps T).inferType cS.env (ctx.hiAt 0) crest = .ok ty ∧
          (oracleOps T).ensureSort cS.env (ctx.hiAt 0) ty = .ok u ∧
          Core.RCRep cS.t cS.lim h rc ∧
          Core.TypesRep cS.κ Γ h d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ h 0 ty_raw tyV ∧
          PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
          crest.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel [] [] (ctx.hiAt 0)
              c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hsorts : ∀ (rootFuel : Expr .anon → Nat)
        (outss : List (List (List NestFieldKind × Expr .anon))),
      ctorsAs.length = outss.length →
      (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
        ctorsAs[m]? = some cs → outss[m]? = some os →
        CtorsPosOk eqLvl (oracleOps T) cS.env ctx rootFuel [] [] (ctx.hiAt 0)
          (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
      ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
        ctorsAs[m]? = some cs →
        ∀ (os : List (List NestFieldKind × Expr .anon)),
          outss[m]? = some os →
          ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
          ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
            o.2.allLevelParamsDefined ctx.lps = true ∧
            ∃ xq : List (Expr .anon) × Expr .anon,
              openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
              ∀ j < c.2, ∃ fv ty u,
                xq.1[j]? = some fv ∧
                (oracleOps T).inferType cS.env (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                (oracleOps T).ensureSort cS.env (ctx.hiAt 0 + j) ty = .ok u ∧
                ((Level.isEquiv ctx.sort .zero == some true) = false →
                  ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort))
    (houtside : ∀ (Ms : List (TargetMajor .anon)),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv cS.env) cS.env p.toBlockShape ctx.params ctorsAs =
        .ok (rd, Ms) →
      ∀ M ∈ Ms, M.member = none →
        let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
        ∃ cvC capsC ty sL F,
          ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
          s.1.lvls.length = cvC.levelParams.length ∧
          (cvC.type.stripPis s.1.ds.length).isSome = true ∧
          instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
          ty.piBinders.2 = .sort sL ∧
          ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
          eqLvl sL ctx.sort = .ok true ∧
          ContKeyOk eqLvl (oracleOps T) cS.env ctx F
            [] [] s.1.cname s.1.lvls s.1.ds s.2 ty)
    (hwhnfFree : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
      e.occDeep p.memberNames = false → w.occDeep p.memberNames = false)
    (hlenP : ctx.params.length = ctx.nP)
    (hparamsFree : ∀ x ∈ ctx.params, x.occDeep p.memberNames = false)
    (hholesFree : ∀ x ∈ holes, x.occDeep p.memberNames = false)
    (hctorsNoFv : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false) :
    ∃ (Ms : List (TargetMajor .anon))
      (rootFuel : Expr .anon → Nat)
      (seedFuel : NestKey .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon)))
      (pos st : NestState .anon),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv cS.env) cS.env p.toBlockShape ctx.params ctorsAs =
        .ok (rd, Ms) ∧
      Ms.length = rd.classes.length ∧
      checkBlockPositivityAt eqLvl rootFuel (oracleOps T) cS.env cS.env.find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) ∧
      nestSeedsAt eqLvl seedFuel (oracleOps T) cS.env ctx (classSeeds ctx holes Ms) pos = .ok st ∧
      Inductives.Gate.memberFree p.memberNames (outss.map (·.map (·.2))).flatten = .ok ∧
      pos.active = [] ∧
      st.active = [] :=
  positivity_and_classes_of_scoped hef hlf hnd hctx haux hread hkeyScope hkeyAnnot hlen
    hpref hsuff hmajor
    PosRel.hrelPi
    PosRel.hrelForall
    (posRel_hletTm hinstBd)
    hunifTraces
    (fun cs hcs c hc => by
      obtain ⟨hnodup, blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body,
        tr, hh, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩ := hposTraces cs hcs c hc
      exact ⟨hnodup, blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body,
        tr, scopedPosAugBridge_posRel hctxNd hlenP hh, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩)
    hsorts houtside hwhnfFree hlenP hparamsFree hholesFree hctorsNoFv

/-! ## Section 5: Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.nestOcc_eq_mentionsAny
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.instantiate1
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRel.hrelPi
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRel.hrelForall
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.inv_forallE_left
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.inv_mkAppN_const_member
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.inv_mkAppN_const_nonMember
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posRel_hletTm
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.collect_spine_tm_uncond
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.expr_mentions_block_zero_any
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.list_any_mentions_block_zero_any
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.check_valid_ind_app_arity_and_idxFree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedPosAugBridge_posRel
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.positivity_and_classes_of_posRel
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
