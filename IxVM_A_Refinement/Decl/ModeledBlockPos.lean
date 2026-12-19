import IxVM_A_Refinement.Decl.ModeledBlockObs
import IxVM_A_Refinement.Decl.ConstsAtLevels
import IxVM_A_Refinement.Subst.Steps
import IxVM_A_Refinement.Ingress.Records
import IxVM_A_Refinement.Binding.FamilyReconWhnf
import IxVM_A.Obs.KernelCheck

/-! # Pass-3 and Pass-4 Positivity Observation Inversions for Modeled Blocks

Inverts the hole-abstracted strict positivity and nested-container checks of
`KernelModeled::check_modeled_block_info` (`build_root_holes`, `peers_check_pos`,
`check_modeled_ctor_pos`, `check_aux_field_universes`, `check_modeled_pos_fields`,
`check_modeled_pos_aug`, `prepare_cont_holes`, `check_cont_group`,
`check_cont_group_go`, `check_aux_ctors`, `check_aux_members`, and their scan/abstraction
helpers) directly in `env₀` into rules-tier `ModeledPosFieldD` / `ModeledPosContMem` /
`ModeledPosContCtor` / `ModeledPosTeleD` derivations over `JudgementsW` (`rulesJW`). -/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Refinement.Core
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList repKLevel_heapMono₂)
open Ix.Kernel (Mode ConstantInfo ConstantVal Expr Level LevelParam BinderMeta
  IndCaps Env EnvExt Key openPisAtFvars)
open Ix.Kernel.Rules (Red DefEq Infer)
open Ix.Kernel.Semantics (Judgements)
open Ix.Kernel.Model (rulesJ)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW JudgementsWHom exprMemberFree exprNoFvarIn
  exprNoFvarIn_instantiate1 exprNoFvarIn_abstract1 exprNoFvarIn_mono ExprEqPW)
open IxVM.Refinement.Binding.FamilyRecon (TmOExact ghost0 tmOExact_heapMono₂ tmOExactList_mono
  tmExact_depth_le expr_lift_tmOExact AddrIn KeyIn addrIn_liftLooseBVars addrIn_instantiate1Lift
  addrIn_mkAppN)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1: Rules-Tier Nested-Container Positivity Derivations (`ModeledPos*`) -/

section ModeledPosDefs
variable {md : Mode}

/-- Context for a rules-tier positivity derivation of a `k`-member block, optionally
extended with contiguous nested container frame hole arities (`extraArs`) and the
block's sort level (`sort`, required when entering `.cont`). -/
structure ModeledPosCtx (md : Mode) where
  names : List (Key md)
  nP : Nat
  nIdxs : List Nat
  extraArs : List Nat := []
  sort : Option Level := none

namespace ModeledPosCtx

def k (ctx : ModeledPosCtx md) : Nat := ctx.names.length
def rootHi (ctx : ModeledPosCtx md) : Nat := ctx.nP + ctx.k
def totalHoles (ctx : ModeledPosCtx md) : Nat := ctx.k + ctx.extraArs.length
def hi (ctx : ModeledPosCtx md) : Nat := ctx.nP + ctx.totalHoles

/-- Arity of active hole `m < ctx.totalHoles` (root members `0..<k`, then container holes). -/
def holeAr (ctx : ModeledPosCtx md) (m : Nat) : Nat :=
  if m < ctx.k then ctx.nIdxs.getD m 0 else ctx.extraArs.getD (m - ctx.k) 0

/-- Push `cIdxs.length` fresh inner container holes contiguously above `ctx.hi`. -/
def pushCont (ctx : ModeledPosCtx md) (cIdxs : List Nat) : ModeledPosCtx md :=
  { ctx with extraArs := ctx.extraArs ++ cIdxs }

/-- Reset active container holes back to the root block. -/
def resetCont (ctx : ModeledPosCtx md) : ModeledPosCtx md :=
  { ctx with extraArs := [] }

theorem hi_eq_rootHi {ctx : ModeledPosCtx md} (hne : ctx.extraArs = []) :
    ctx.hi = ctx.rootHi := by
  simp [hi, totalHoles, rootHi, hne]

theorem totalHoles_eq_k {ctx : ModeledPosCtx md} (hne : ctx.extraArs = []) :
    ctx.totalHoles = ctx.k := by
  simp [totalHoles, hne]

theorem hi_resetCont (ctx : ModeledPosCtx md) :
    ctx.resetCont.hi = ctx.rootHi :=
  hi_eq_rootHi rfl

theorem totalHoles_resetCont (ctx : ModeledPosCtx md) :
    ctx.resetCont.totalHoles = ctx.k :=
  totalHoles_eq_k rfl

theorem holeAr_lt_k {ctx : ModeledPosCtx md} {m : Nat} (hm : m < ctx.k) :
    ctx.holeAr m = ctx.nIdxs.getD m 0 := by
  simp [holeAr, hm]

theorem hi_pushCont (ctx : ModeledPosCtx md) (cIdxs : List Nat) :
    (ctx.pushCont cIdxs).hi = ctx.hi + cIdxs.length := by
  simp only [pushCont, hi, totalHoles, k, List.length_append]
  omega

theorem totalHoles_pushCont (ctx : ModeledPosCtx md) (cIdxs : List Nat) :
    (ctx.pushCont cIdxs).totalHoles = ctx.totalHoles + cIdxs.length := by
  simp only [pushCont, totalHoles, k, List.length_append]
  omega

theorem holeAr_pushCont_lt (ctx : ModeledPosCtx md) (cIdxs : List Nat)
    {m : Nat} (hm : m < ctx.totalHoles) :
    (ctx.pushCont cIdxs).holeAr m = ctx.holeAr m := by
  unfold holeAr pushCont k
  by_cases hmk : m < ctx.names.length
  · simp [hmk]
  · have hlt : m - ctx.names.length < ctx.extraArs.length := by
      unfold totalHoles k at hm; omega
    simp [hmk, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

theorem holeAr_pushCont_add (ctx : ModeledPosCtx md) (cIdxs : List Nat) {c : Nat} :
    (ctx.pushCont cIdxs).holeAr (ctx.totalHoles + c) = cIdxs.getD c 0 := by
  have hnot : ¬ (ctx.totalHoles + c < ctx.names.length) := by
    unfold totalHoles k; omega
  have hsub : ctx.totalHoles + c - ctx.names.length = ctx.extraArs.length + c := by
    unfold totalHoles k; omega
  unfold holeAr pushCont k
  simp [hnot, hsub, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

end ModeledPosCtx

/-- Descending bound-variable list `[.bvar (top - 1), …, .bvar (top - n)]`, mirroring
`KernelModeled::bvars_desc`. -/
def bvarsDesc {md : Mode} : Nat → Nat → List (Expr md)
  | _, 0 => []
  | top, n + 1 => .bvar (top - 1) :: bvarsDesc (top - 1) n

theorem bvarsDesc_length {md : Mode} : ∀ (top n : Nat), (bvarsDesc (md := md) top n).length = n
  | _, 0 => rfl
  | top, n + 1 => by simp [bvarsDesc, bvarsDesc_length (top - 1) n]

theorem bvarsDesc_liftLooseBVars {md : Mode} (m : Nat) :
    ∀ (top n : Nat), n ≤ top →
      (bvarsDesc (md := md) top n).map (Expr.liftLooseBVars m 0) = bvarsDesc (top + m) n
  | _, 0, _ => rfl
  | top, n + 1, hle => by
    simp only [bvarsDesc, List.map_cons, Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte]
    have h1 : top - 1 + m = top + m - 1 := by omega
    have h2 : top + m - 1 = (top - 1) + m := by omega
    rw [h1, bvarsDesc_liftLooseBVars m (top - 1) n (by omega), h2]

/-- Pure counterpart of `KernelModeled::subst_holes_concrete`: maps parameter fvars `0 ..< nP`
to `.bvar (k + loc + (nP - 1 - idx))`, hole fvars `nP ..< hi` to `(targets[idx - nP]).liftLooseBVars
(k + loc) 0`, and local field/binder fvars `hi ..< hi + loc` to `.bvar (k + (hi + loc - 1 - idx))`. -/
def substHolesConcrete {md : Mode} (nP hi : Nat) (targets : List (Expr md)) (loc : Nat) :
    Nat → Expr md → Expr md
  | _, .bvar i => .bvar i
  | k, .fvar idx ty =>
    if idx < nP then .bvar (k + loc + (nP - 1 - idx))
    else if idx < hi then (targets.getD (idx - nP) (.sort .zero)).liftLooseBVars (k + loc) 0
    else if idx < hi + loc then .bvar (k + (hi + loc - 1 - idx))
    else .fvar idx ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | _, .lit l => .lit l
  | k, .app f a =>
    .app (substHolesConcrete nP hi targets loc k f) (substHolesConcrete nP hi targets loc k a)
  | k, .lam t b m =>
    .lam (substHolesConcrete nP hi targets loc k t) (substHolesConcrete nP hi targets loc (k + 1) b) m
  | k, .forallE t b m =>
    .forallE (substHolesConcrete nP hi targets loc k t) (substHolesConcrete nP hi targets loc (k + 1) b) m
  | k, .letE t v b l =>
    .letE (substHolesConcrete nP hi targets loc k t) (substHolesConcrete nP hi targets loc k v)
      (substHolesConcrete nP hi targets loc (k + 1) b) l
  | k, .proj s i e => .proj s i (substHolesConcrete nP hi targets loc k e)

/-- Concrete targets for root block holes `m < memberNames.length`:
`Const memberNames[m] us` applied to `[.bvar (nP - 1), …, .bvar 0]`. -/
def rootHoleTargets {md : Mode} (memberNames : List (Key md)) (us : List Level) (nP : Nat) :
    List (Expr md) :=
  (List.range memberNames.length).map fun m =>
    Expr.mkAppN (.const (memberNames.getD m default) us) (bvarsDesc nP nP)

/-- Concrete targets pushed when entering a nested container group `grpNames` at `(us, pArgs)` from
a base hole context `(nP, baseHi, baseTargets)`. -/
def contHoleTargets {md : Mode} (nP baseHi : Nat) (baseTargets : List (Expr md))
    (grpNames : List (Key md)) (us : List Level) (pArgs : List (Expr md)) :
    List (Expr md) :=
  let concArgs := pArgs.map (substHolesConcrete nP baseHi baseTargets 0 0)
  (List.range grpNames.length).map fun c =>
    Expr.mkAppN (.const (grpNames.getD c default) us) concArgs

private theorem exprMkAppN_append {md : Mode} :
    ∀ (f : Expr md) (as bs : List (Expr md)),
      Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs
  | _, [], _ => rfl
  | f, a :: as, bs => exprMkAppN_append (.app f a) as bs

private theorem liftLooseBVars_mkAppN {md : Mode} (n c : Nat) :
    ∀ (f : Expr md) (as : List (Expr md)),
      (Expr.mkAppN f as).liftLooseBVars n c =
        Expr.mkAppN (f.liftLooseBVars n c) (as.map (·.liftLooseBVars n c))
  | _, [] => rfl
  | f, a :: as => liftLooseBVars_mkAppN n c (.app f a) as

theorem substHolesConcrete_mkAppN {md : Mode} (nP hi : Nat) (targets : List (Expr md))
    (loc k : Nat) :
    ∀ (f : Expr md) (as : List (Expr md)),
      substHolesConcrete nP hi targets loc k (Expr.mkAppN f as) =
        Expr.mkAppN (substHolesConcrete nP hi targets loc k f)
          (as.map (substHolesConcrete nP hi targets loc k))
  | _, [] => rfl
  | f, a :: as => by
    simp only [Expr.mkAppN, List.map_cons, substHolesConcrete_mkAppN nP hi targets loc k (.app f a) as,
      substHolesConcrete]

private theorem liftLooseBVars_add_ge {md : Mode} :
    ∀ (e : Expr md) (a b c : Nat), c ≤ a →
      (e.liftLooseBVars a 0).liftLooseBVars b c = e.liftLooseBVars (a + b) 0
  | .bvar i, a, b, c, hca => by
    simp only [Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte]
    have hge : c ≤ i + a := by omega
    simp only [hge, ↓reduceIte, Nat.add_assoc]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f x, a, b, c, hca => by
    simp [Expr.liftLooseBVars, liftLooseBVars_add_ge f a b c hca, liftLooseBVars_add_ge x a b c hca]
  | .lam t body _, a, b, c, hca | .forallE t body _, a, b, c, hca => by
    simp only [Expr.liftLooseBVars]
    congr 1
    · exact liftLooseBVars_add_ge t a b c hca
    · have go : ∀ (e : Expr md) (d : Nat),
          (e.liftLooseBVars a d).liftLooseBVars b (c + d) = e.liftLooseBVars (a + b) d := by
        intro e
        induction e with
        | bvar i =>
          intro d
          simp only [Expr.liftLooseBVars]
          by_cases hid : d ≤ i
          · have hge : c + d ≤ i + a := by omega
            simp only [hid, ↓reduceIte, Expr.liftLooseBVars, hge, Nat.add_assoc]
          · have hlt : ¬ (c + d ≤ i) := by omega
            simp only [hid, ↓reduceIte, Expr.liftLooseBVars, hlt]
        | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
        | app f x ihf ihx => intro d; simp [Expr.liftLooseBVars, ihf d, ihx d]
        | lam t x _ iht ihx | forallE t x _ iht ihx =>
          intro d
          have h1 := ihx (d + 1)
          rw [show c + (d + 1) = c + d + 1 by omega] at h1
          simp [Expr.liftLooseBVars, iht d, h1]
        | letE t v x _ iht ihv ihx =>
          intro d
          have h1 := ihx (d + 1)
          rw [show c + (d + 1) = c + d + 1 by omega] at h1
          simp [Expr.liftLooseBVars, iht d, ihv d, h1]
        | proj _ _ x ihx => intro d; simp [Expr.liftLooseBVars, ihx d]
      exact go body 1
  | .letE t v body _, a, b, c, hca => by
    have go : ∀ (e : Expr md) (d : Nat),
        (e.liftLooseBVars a d).liftLooseBVars b (c + d) = e.liftLooseBVars (a + b) d := by
      intro e
      induction e with
      | bvar i =>
        intro d
        simp only [Expr.liftLooseBVars]
        by_cases hid : d ≤ i
        · have hge : c + d ≤ i + a := by omega
          simp only [hid, ↓reduceIte, Expr.liftLooseBVars, hge, Nat.add_assoc]
        · have hlt : ¬ (c + d ≤ i) := by omega
          simp only [hid, ↓reduceIte, Expr.liftLooseBVars, hlt]
      | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
      | app f x ihf ihx => intro d; simp [Expr.liftLooseBVars, ihf d, ihx d]
      | lam t x _ iht ihx | forallE t x _ iht ihx =>
        intro d
        have h1 := ihx (d + 1)
        rw [show c + (d + 1) = c + d + 1 by omega] at h1
        simp [Expr.liftLooseBVars, iht d, h1]
      | letE t v x _ iht ihv ihx =>
        intro d
        have h1 := ihx (d + 1)
        rw [show c + (d + 1) = c + d + 1 by omega] at h1
        simp [Expr.liftLooseBVars, iht d, ihv d, h1]
      | proj _ _ x ihx => intro d; simp [Expr.liftLooseBVars, ihx d]
    simp only [Expr.liftLooseBVars, liftLooseBVars_add_ge t a b c hca,
      liftLooseBVars_add_ge v a b c hca, go body 1]
  | .proj _ _ e, a, b, c, hca => by
    simp [Expr.liftLooseBVars, liftLooseBVars_add_ge e a b c hca]

private theorem instantiate1Lift_liftLooseBVars_succ {md : Mode} (v : Expr md) :
    ∀ (e : Expr md) (a j d : Nat), j < a →
      (e.liftLooseBVars a d).instantiate1Lift v (j + d) = e.liftLooseBVars (a - 1) d
  | .bvar i, a, j, d, hja => by
    simp only [Expr.liftLooseBVars]
    by_cases hid : d ≤ i
    · simp only [hid, ↓reduceIte, Expr.instantiate1Lift]
      have hne : i + a ≠ j + d := by omega
      have hgt : j + d < i + a := by omega
      simp only [hne, hgt, ↓reduceIte]
      congr 1; omega
    · simp only [hid, ↓reduceIte, Expr.instantiate1Lift]
      have hne : i ≠ j + d := by omega
      have hng : ¬ (j + d < i) := by omega
      simp only [hne, hng, ↓reduceIte]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f x, a, j, d, hja => by
    simp [Expr.liftLooseBVars, Expr.instantiate1Lift,
      instantiate1Lift_liftLooseBVars_succ v f a j d hja,
      instantiate1Lift_liftLooseBVars_succ v x a j d hja]
  | .lam t b _, a, j, d, hja | .forallE t b _, a, j, d, hja => by
    have hb := instantiate1Lift_liftLooseBVars_succ v b a j (d + 1) hja
    rw [show j + (d + 1) = j + d + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.instantiate1Lift,
      instantiate1Lift_liftLooseBVars_succ v t a j d hja, hb]
  | .letE t val b _, a, j, d, hja => by
    have hb := instantiate1Lift_liftLooseBVars_succ v b a j (d + 1) hja
    rw [show j + (d + 1) = j + d + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.instantiate1Lift,
      instantiate1Lift_liftLooseBVars_succ v t a j d hja,
      instantiate1Lift_liftLooseBVars_succ v val a j d hja, hb]
  | .proj _ _ e, a, j, d, hja => by
    simp [Expr.liftLooseBVars, Expr.instantiate1Lift,
      instantiate1Lift_liftLooseBVars_succ v e a j d hja]

theorem substHolesConcrete_liftLooseBVars {md : Mode} (nP hi : Nat) (targets : List (Expr md))
    (loc m : Nat) :
    ∀ (e : Expr md) (k c : Nat), c ≤ k →
      substHolesConcrete nP hi targets loc (k + m) (e.liftLooseBVars m c) =
        (substHolesConcrete nP hi targets loc k e).liftLooseBVars m c
  | .bvar i, k, c, _ => by
    simp only [Expr.liftLooseBVars, substHolesConcrete]
    split <;> rfl
  | .fvar idx ty, k, c, hck => by
    simp only [Expr.liftLooseBVars, substHolesConcrete]
    split
    · simp only [Expr.liftLooseBVars]
      have hge : c ≤ k + loc + (nP - 1 - idx) := by omega
      simp only [hge, ↓reduceIte]; congr 1; omega
    · split
      · rw [liftLooseBVars_add_ge _ (k + loc) m c (by omega)]
        congr 1; omega
      · split
        · simp only [Expr.liftLooseBVars]
          have hge : c ≤ k + (hi + loc - 1 - idx) := by omega
          simp only [hge, ↓reduceIte]; congr 1; omega
        · rfl
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, c, hck => by
    simp [Expr.liftLooseBVars, substHolesConcrete,
      substHolesConcrete_liftLooseBVars nP hi targets loc m f k c hck,
      substHolesConcrete_liftLooseBVars nP hi targets loc m a k c hck]
  | .lam t b _, k, c, hck | .forallE t b _, k, c, hck => by
    have hb := substHolesConcrete_liftLooseBVars nP hi targets loc m b (k + 1) (c + 1) (by omega)
    rw [show (k + 1) + m = (k + m) + 1 by omega] at hb
    simp [Expr.liftLooseBVars, substHolesConcrete,
      substHolesConcrete_liftLooseBVars nP hi targets loc m t k c hck, hb]
  | .letE t v b _, k, c, hck => by
    have hb := substHolesConcrete_liftLooseBVars nP hi targets loc m b (k + 1) (c + 1) (by omega)
    rw [show (k + 1) + m = (k + m) + 1 by omega] at hb
    simp [Expr.liftLooseBVars, substHolesConcrete,
      substHolesConcrete_liftLooseBVars nP hi targets loc m t k c hck,
      substHolesConcrete_liftLooseBVars nP hi targets loc m v k c hck, hb]
  | .proj _ _ e, k, c, hck => by
    simp [Expr.liftLooseBVars, substHolesConcrete,
      substHolesConcrete_liftLooseBVars nP hi targets loc m e k c hck]

theorem substHolesConcrete_instantiate1Lift {md : Mode} (nP hi : Nat) (targets : List (Expr md))
    (loc : Nat) (v : Expr md) :
    ∀ (b : Expr md) (k j : Nat),
      substHolesConcrete nP hi targets loc (k + j) (b.instantiate1Lift v j) =
        (substHolesConcrete nP hi targets loc (k + j + 1) b).instantiate1Lift
          (substHolesConcrete nP hi targets loc k v) j
  | .bvar i, k, j => by
    simp only [Expr.instantiate1Lift, substHolesConcrete]
    split
    · exact substHolesConcrete_liftLooseBVars nP hi targets loc j v k 0 (Nat.zero_le k)
    · split <;> rfl
  | .fvar idx ty, k, j => by
    simp only [Expr.instantiate1Lift, substHolesConcrete]
    split
    · simp only [Expr.instantiate1Lift]
      have hne : k + j + 1 + loc + (nP - 1 - idx) ≠ j := by omega
      have hgt : j < k + j + 1 + loc + (nP - 1 - idx) := by omega
      simp only [hne, hgt, ↓reduceIte]; congr 1; omega
    · split
      · have h1 := instantiate1Lift_liftLooseBVars_succ
          (substHolesConcrete nP hi targets loc k v)
          (targets.getD (idx - nP) (.sort .zero)) (k + j + 1 + loc) j 0 (by omega)
        simp only [Nat.add_zero] at h1
        rw [h1]; congr 1; omega
      · split
        · simp only [Expr.instantiate1Lift]
          have hne : k + j + 1 + (hi + loc - 1 - idx) ≠ j := by omega
          have hgt : j < k + j + 1 + (hi + loc - 1 - idx) := by omega
          simp only [hne, hgt, ↓reduceIte]; congr 1; omega
        · rfl
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, j => by
    simp [Expr.instantiate1Lift, substHolesConcrete,
      substHolesConcrete_instantiate1Lift nP hi targets loc v f k j,
      substHolesConcrete_instantiate1Lift nP hi targets loc v a k j]
  | .lam t b _, k, j | .forallE t b _, k, j => by
    have hb := substHolesConcrete_instantiate1Lift nP hi targets loc v b k (j + 1)
    rw [show k + (j + 1) = (k + j) + 1 by omega,
        show (k + j) + 1 + 1 = (k + j + 1) + 1 by omega] at hb
    simp [Expr.instantiate1Lift, substHolesConcrete,
      substHolesConcrete_instantiate1Lift nP hi targets loc v t k j, hb]
  | .letE t val b _, k, j => by
    have hb := substHolesConcrete_instantiate1Lift nP hi targets loc v b k (j + 1)
    rw [show k + (j + 1) = (k + j) + 1 by omega,
        show (k + j) + 1 + 1 = (k + j + 1) + 1 by omega] at hb
    simp [Expr.instantiate1Lift, substHolesConcrete,
      substHolesConcrete_instantiate1Lift nP hi targets loc v t k j,
      substHolesConcrete_instantiate1Lift nP hi targets loc v val k j, hb]
  | .proj _ _ e, k, j => by
    simp [Expr.instantiate1Lift, substHolesConcrete,
      substHolesConcrete_instantiate1Lift nP hi targets loc v e k j]

theorem substHolesConcrete_abstract1 {md : Mode} {nP hi : Nat} (hnP_le : nP ≤ hi)
    (targets : List (Expr md)) (loc : Nat) :
    ∀ (e : Expr md) (k : Nat),
      substHolesConcrete nP hi targets loc (k + 1) (e.abstract1 (hi + loc) k) =
        substHolesConcrete nP hi targets (loc + 1) k e
  | .bvar _, _ => rfl
  | .fvar idx ty, k => by
    simp only [Expr.abstract1]
    by_cases heq : idx = hi + loc
    · subst heq
      simp only [↓reduceIte, substHolesConcrete]
      have h1 : ¬ (hi + loc < nP) := by omega
      have h2 : ¬ (hi + loc < hi) := by omega
      have h3 : hi + loc < hi + (loc + 1) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 1; omega
    · simp only [heq, ↓reduceIte, substHolesConcrete]
      by_cases h1 : idx < nP
      · simp only [h1, ↓reduceIte]; congr 1; omega
      · by_cases h2 : idx < hi
        · simp only [h1, h2, ↓reduceIte]; congr 1; omega
        · by_cases hlt : idx < hi + loc
          · have hlt' : idx < hi + (loc + 1) := by omega
            simp only [h1, h2, hlt, hlt', ↓reduceIte]; congr 1; omega
          · have hlt' : ¬ (idx < hi + (loc + 1)) := by omega
            simp only [h1, h2, hlt, hlt', ↓reduceIte]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.abstract1, substHolesConcrete,
      substHolesConcrete_abstract1 hnP_le targets loc f k,
      substHolesConcrete_abstract1 hnP_le targets loc a k]
  | .lam t b _, k | .forallE t b _, k => by
    simp [Expr.abstract1, substHolesConcrete,
      substHolesConcrete_abstract1 hnP_le targets loc t k,
      substHolesConcrete_abstract1 hnP_le targets loc b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.abstract1, substHolesConcrete,
      substHolesConcrete_abstract1 hnP_le targets loc t k,
      substHolesConcrete_abstract1 hnP_le targets loc v k,
      substHolesConcrete_abstract1 hnP_le targets loc b (k + 1)]
  | .proj _ _ e, k => by
    simp [Expr.abstract1, substHolesConcrete,
      substHolesConcrete_abstract1 hnP_le targets loc e k]

private theorem exprEqPW_liftLooseBVars {md : Mode} (n : Nat) :
    ∀ {e₁ e₂ : Expr md} (c : Nat), ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.liftLooseBVars n c) (e₂.liftLooseBVars n c)
  | .bvar _, .bvar _, _, rfl => by unfold Expr.liftLooseBVars; split <;> rfl
  | .fvar _ _, .fvar _ _, _, h => h
  | .sort _, .sort _, _, h => h
  | .const _ _, .const _ _, _, h => h
  | .lit _, .lit _, _, h => h
  | .app _ _, .app _ _, c, ⟨hf, ha⟩ =>
    ⟨exprEqPW_liftLooseBVars n c hf, exprEqPW_liftLooseBVars n c ha⟩
  | .lam _ _ _, .lam _ _ _, c, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_liftLooseBVars n c ht, exprEqPW_liftLooseBVars n (c + 1) hb, hpw⟩
  | .forallE _ _ _, .forallE _ _ _, c, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_liftLooseBVars n c ht, exprEqPW_liftLooseBVars n (c + 1) hb, hpw⟩
  | .letE _ _ _ _, .letE _ _ _ _, c, ⟨ht, hv, hb⟩ =>
    ⟨exprEqPW_liftLooseBVars n c ht, exprEqPW_liftLooseBVars n c hv,
      exprEqPW_liftLooseBVars n (c + 1) hb⟩
  | .proj _ _ _, .proj _ _ _, c, ⟨hs, hi, he⟩ =>
    ⟨hs, hi, exprEqPW_liftLooseBVars n c he⟩

theorem exprEqPW_mkAppN {md : Mode} :
    ∀ {f₁ f₂ : Expr md} {as₁ as₂ : List (Expr md)},
      ExprEqPW f₁ f₂ → as₁.length = as₂.length →
      (∀ i < as₁.length, ExprEqPW (as₁.getD i (.sort .zero)) (as₂.getD i (.sort .zero))) →
      ExprEqPW (Expr.mkAppN f₁ as₁) (Expr.mkAppN f₂ as₂)
  | _, _, [], [], hf, _, _ => hf
  | _, _, _ :: _, [], _, hlen, _ => nomatch hlen
  | _, _, [], _ :: _, _, hlen, _ => nomatch hlen
  | f₁, f₂, a₁ :: as₁, a₂ :: as₂, hf, hlen, has => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact exprEqPW_mkAppN (f₁ := .app f₁ a₁) (f₂ := .app f₂ a₂) (as₁ := as₁) (as₂ := as₂)
      ⟨hf, has 0 (Nat.zero_lt_succ _)⟩ hlen fun i hi => has (i + 1) (Nat.succ_lt_succ hi)

private theorem exprEqPW_trans {md : Mode} :
    ∀ {e₁ e₂ e₃ : Expr md}, ExprEqPW e₁ e₂ → ExprEqPW e₂ e₃ → ExprEqPW e₁ e₃
  | .bvar _, .bvar _, .bvar _, h1, h2 => h1.trans h2
  | .fvar _ _, .fvar _ _, .fvar _ _, h1, h2 => h1.trans h2
  | .sort _, .sort _, .sort _, h1, h2 => fun φ => (h1 φ).trans (h2 φ)
  | .const _ _, .const _ _, .const _ _, ⟨hn1, hl1, hm1⟩, ⟨hn2, hl2, hm2⟩ =>
    ⟨hn1.trans hn2, hl1.trans hl2, fun φ => (hm1 φ).trans (hm2 φ)⟩
  | .lit _, .lit _, .lit _, h1, h2 => h1.trans h2
  | .app _ _, .app _ _, .app _ _, ⟨hf1, ha1⟩, ⟨hf2, ha2⟩ =>
    ⟨exprEqPW_trans hf1 hf2, exprEqPW_trans ha1 ha2⟩
  | .lam _ _ _, .lam _ _ _, .lam _ _ _, ⟨ht1, hb1, hp1⟩, ⟨ht2, hb2, hp2⟩ =>
    ⟨exprEqPW_trans ht1 ht2, exprEqPW_trans hb1 hb2, fun φ => (hp1 φ).trans (hp2 φ)⟩
  | .forallE _ _ _, .forallE _ _ _, .forallE _ _ _, ⟨ht1, hb1, hp1⟩, ⟨ht2, hb2, hp2⟩ =>
    ⟨exprEqPW_trans ht1 ht2, exprEqPW_trans hb1 hb2, fun φ => (hp1 φ).trans (hp2 φ)⟩
  | .letE _ _ _ _, .letE _ _ _ _, .letE _ _ _ _, ⟨ht1, hv1, hb1⟩, ⟨ht2, hv2, hb2⟩ =>
    ⟨exprEqPW_trans ht1 ht2, exprEqPW_trans hv1 hv2, exprEqPW_trans hb1 hb2⟩
  | .proj _ _ _, .proj _ _ _, .proj _ _ _, ⟨hs1, hi1, he1⟩, ⟨hs2, hi2, he2⟩ =>
    ⟨hs1.trans hs2, hi1.trans hi2, exprEqPW_trans he1 he2⟩

theorem exprEqPW_substHolesConcrete {md : Mode} {nP hi loc : Nat}
    {ts₁ ts₂ : List (Expr md)}
    (hts : ∀ i < hi - nP, ExprEqPW (ts₁.getD i (.sort .zero)) (ts₂.getD i (.sort .zero))) :
    ∀ (k : Nat) {e₁ e₂ : Expr md}, ExprEqPW e₁ e₂ →
      ExprEqPW (substHolesConcrete nP hi ts₁ loc k e₁) (substHolesConcrete nP hi ts₂ loc k e₂)
  | _, .bvar _, .bvar _, rfl => rfl
  | k, .fvar idx _, .fvar idx' _, h => by
    have hidx : idx = idx' := h
    subst hidx
    simp only [substHolesConcrete]
    split
    · rfl
    · split
      · exact exprEqPW_liftLooseBVars (k + loc) 0 (hts (idx - nP) (by omega))
      · split <;> rfl
  | _, .sort _, .sort _, h => h
  | _, .const _ _, .const _ _, h => h
  | _, .lit _, .lit _, h => h
  | k, .app _ _, .app _ _, ⟨hf, ha⟩ =>
    ⟨exprEqPW_substHolesConcrete hts k hf, exprEqPW_substHolesConcrete hts k ha⟩
  | k, .lam _ _ _, .lam _ _ _, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_substHolesConcrete hts k ht, exprEqPW_substHolesConcrete hts (k + 1) hb, hpw⟩
  | k, .forallE _ _ _, .forallE _ _ _, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_substHolesConcrete hts k ht, exprEqPW_substHolesConcrete hts (k + 1) hb, hpw⟩
  | k, .letE _ _ _ _, .letE _ _ _ _, ⟨ht, hv, hb⟩ =>
    ⟨exprEqPW_substHolesConcrete hts k ht, exprEqPW_substHolesConcrete hts k hv,
      exprEqPW_substHolesConcrete hts (k + 1) hb⟩
  | k, .proj _ _ _, .proj _ _ _, ⟨hs, hi', he⟩ =>
    ⟨hs, hi', exprEqPW_substHolesConcrete hts k he⟩

private theorem substHolesConcrete_uPhApp?_eq {md : Mode} {nP k : Nat} :
    ∀ (n : Nat) {e : Expr md} {c : Key md} {vs : List Level},
      n ≤ nP → uPhApp? 0 e n = some (c, vs) →
      substHolesConcrete nP nP [] 0 k e =
        Expr.mkAppN (.const c vs) (bvarsDesc (k + nP) n)
  | 0, .const c vs, c', vs', _, h => by
    simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | 0, .bvar _, _, _, _, h | 0, .fvar _ _, _, _, _, h | 0, .sort _, _, _, _, h
  | 0, .app _ _, _, _, _, h | 0, .lam _ _ _, _, _, _, h | 0, .forallE _ _ _, _, _, _, h
  | 0, .letE _ _ _ _, _, _, _, h | 0, .lit _, _, _, _, h | 0, .proj _ _ _, _, _, _, h => by
    simp [uPhApp?] at h
  | n + 1, .app f (.fvar j ty), c', vs', hle, h => by
    simp only [uPhApp?] at h
    split at h
    · rename_i hj
      have hj_eq : j = n := by omega
      subst j
      have ih := substHolesConcrete_uPhApp?_eq (nP := nP) (k := k) n (by omega) h
      have hbd : bvarsDesc (md := md) (k + nP) (n + 1) =
          bvarsDesc (k + nP) n ++ [.bvar (k + nP - 1 - n)] := by
        have go : ∀ (top m : Nat), m < top →
            bvarsDesc (md := md) top (m + 1) = bvarsDesc top m ++ [.bvar (top - 1 - m)] := by
          intro top m
          induction m generalizing top with
          | zero => intro _; simp [bvarsDesc]
          | succ m ih' =>
            intro hlt
            change .bvar (top - 1) :: bvarsDesc (top - 1) (m + 1) =
              (.bvar (top - 1) :: bvarsDesc (top - 1) m) ++ [.bvar (top - 1 - (m + 1))]
            rw [List.cons_append, ih' (top - 1) (by omega)]
            congr 1; congr 1; congr 1; congr 1; omega
        exact go (k + nP) n (by omega)
      rw [hbd, exprMkAppN_append]
      simp only [Expr.mkAppN, substHolesConcrete, Nat.zero_add, show n < nP by omega, ↓reduceIte, ih]
      congr 1; congr 1; omega
    · simp at h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .forallE _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h
  | _ + 1, .app _ (.bvar _), _, _, _, h | _ + 1, .app _ (.sort _), _, _, _, h
  | _ + 1, .app _ (.const _ _), _, _, _, h | _ + 1, .app _ (.app _ _), _, _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, _, h | _ + 1, .app _ (.lit _), _, _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, _, h => by
    simp [uPhApp?] at h

private theorem findIdx?_go_spec {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (i m : Nat), List.findIdx?.go p l i = some m →
      i ≤ m ∧ ∃ hm : m - i < l.length, p l[m - i] = true
  | [], _, _, h => by simp [List.findIdx?.go] at h
  | x :: xs, i, m, h => by
    simp only [List.findIdx?.go] at h
    cases hp : p x with
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by simp, by simpa using hp⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, hlt, hpx⟩ := findIdx?_go_spec p xs (i + 1) m h
      have hsub : m - i = (m - (i + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by simp [hsub, hpx]⟩

/-- Substituting `rootHoleTargets` back into a root-hole-abstracted term (`uNestCanonSub` +
`uNestKeyMap fvsP holes0`) recovers the exact parameter-closing `substHolesConcrete nP nP []`. -/
theorem substHolesConcrete_uNestAbs_eq {md : Mode} {memberNames : List (Key md)}
    {us : List Level} {nP : Nat} {fvsP holes0 : List (Expr md)}
    (hmem_len : holes0.length = memberNames.length)
    (hfvs_len : fvsP.length = nP)
    (hfvs : ∀ p < nP, ∃ ty, fvsP[p]? = some (.fvar p ty))
    (hholes : ∀ m < memberNames.length, ∃ ty, holes0[m]? = some (.fvar (nP + m) ty)) :
    ∀ (k : Nat) (e : Expr md), e.fvarsBelow nP →
      substHolesConcrete nP (nP + memberNames.length) (rootHoleTargets memberNames us nP) 0 k
        (uReplaceFVars (uNestKeyMap fvsP holes0)
          (uReplaceApps (uNestCanonSub memberNames us nP) 0 nP e)) =
      substHolesConcrete nP nP [] 0 k e := by
  have hhole_app : ∀ (e : Expr md) (k : Nat) (r : Expr md),
      uAppHole? (uNestCanonSub memberNames us nP) 0 nP e = some r →
      substHolesConcrete nP (nP + memberNames.length) (rootHoleTargets memberNames us nP) 0 k
        (uReplaceFVars (uNestKeyMap fvsP holes0) r) =
      substHolesConcrete nP nP [] 0 k e := by
    intro e k r hh
    unfold uAppHole? at hh
    cases hp : uPhApp? 0 e nP with
    | none => rw [hp] at hh; cases hh
    | some p =>
      rcases p with ⟨c, vs⟩
      rw [hp, Option.bind_some] at hh
      unfold uNestCanonSub at hh
      split at hh
      · rename_i hvs_eq
        have hvs : vs = us := beq_iff_eq.mp hvs_eq
        subst vs
        cases hidx : memberNames.findIdx? (· == c) with
        | none => rw [hidx] at hh; cases hh
        | some m =>
          rw [hidx, Option.map_some, Option.some.injEq] at hh
          subst hh
          obtain ⟨_, hm_lt, hm_p⟩ := findIdx?_go_spec (· == c) memberNames 0 m hidx
          simp only [Nat.sub_zero] at hm_lt hm_p
          have hm_eq : memberNames[m] = c := beq_iff_eq.mp hm_p
          obtain ⟨ty_m, hhole_m⟩ := hholes m hm_lt
          have hkm : uNestKeyMap fvsP holes0 (nP + m) = some (.fvar (nP + m) ty_m) := by
            unfold uNestKeyMap
            rw [hfvs_len]
            have h1 : ¬ (nP + m < nP) := by omega
            simp only [h1, ↓reduceIte, Nat.add_sub_cancel_left]
            exact hhole_m
          simp only [uReplaceFVars, hkm, Option.getD_some, substHolesConcrete]
          have h1 : ¬ (nP + m < nP) := by omega
          have h2 : nP + m < nP + memberNames.length := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_zero]
          have hrt_get : (rootHoleTargets memberNames us nP).getD m (.sort .zero) =
              Expr.mkAppN (.const c us) (bvarsDesc nP nP) := by
            simp only [rootHoleTargets, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hm_lt, Option.map_some, Option.getD_some,
              List.getElem?_eq_getElem hm_lt, hm_eq]
          rw [hrt_get, liftLooseBVars_mkAppN, Expr.liftLooseBVars,
            bvarsDesc_liftLooseBVars k nP nP (Nat.le_refl _), Nat.add_comm nP k]
          exact (substHolesConcrete_uPhApp?_eq (nP := nP) (k := k) nP (Nat.le_refl _) hp).symm
      · cases hh
  intro k e
  induction e generalizing k with
  | bvar _ | sort _ | lit _ => intro _; rfl
  | fvar idx ty =>
    intro hfv
    have hlt : idx < nP := hfv
    obtain ⟨ty_p, hfv_p⟩ := hfvs idx hlt
    have hkm : uNestKeyMap fvsP holes0 idx = some (.fvar idx ty_p) := by
      unfold uNestKeyMap
      simp only [hfvs_len, hlt, ↓reduceIte]
      exact hfv_p
    simp only [uReplaceApps, uReplaceFVars, hkm, Option.getD_some, substHolesConcrete, hlt, ↓reduceIte]
  | const c vs =>
    intro _
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub memberNames us nP) 0 nP (.const c vs) with
    | some r => rw [Option.getD_some]; exact hhole_app (.const c vs) k r hh
    | none => rfl
  | app f a ihf iha =>
    intro ⟨hf, ha⟩
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub memberNames us nP) 0 nP (.app f a) with
    | some r => rw [Option.getD_some]; exact hhole_app (.app f a) k r hh
    | none =>
      simp only [Option.getD_none, uReplaceFVars, substHolesConcrete, ihf k hf, iha k ha]
  | lam t b _ iht ihb =>
    intro ⟨ht, hb⟩
    simp only [uReplaceApps, uReplaceFVars, substHolesConcrete, iht k ht, ihb (k + 1) hb]
  | forallE t b _ iht ihb =>
    intro ⟨ht, hb⟩
    simp only [uReplaceApps, uReplaceFVars, substHolesConcrete, iht k ht, ihb (k + 1) hb]
  | letE t v b _ iht ihv ihb =>
    intro ⟨ht, hv, hb⟩
    simp only [uReplaceApps, uReplaceFVars, substHolesConcrete, iht k ht, ihv k hv, ihb (k + 1) hb]
  | proj _ _ e ihe =>
    intro he
    simp only [uReplaceApps, uReplaceFVars, substHolesConcrete, ihe k he]

mutual

/-- Rules-tier positivity derivation for a single field over any `J : JudgementsW md`,
mirroring nested-container `PosFieldD` field-for-field and carrying `WsGoal` concrete-target
alignment for recursor field normalization. -/
inductive ModeledPosFieldD (J : JudgementsW md) (WsGoal : Expr md → Expr md → Prop)
    (env : Env md) (rootTargets : List (Expr md)) :
    ModeledPosCtx md → List (Expr md) → Nat → Expr md → Expr md → Prop where
  | constSelf {ctx : ModeledPosCtx md} {targets : List (Expr md)} {dep : Nat} {e : Expr md} :
      exprMemberFree ctx.names e = true →
      exprNoFvarIn ctx.nP ctx.hi e = true →
      ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e e
  | const {ctx : ModeledPosCtx md} {targets : List (Expr md)} {dep : Nat} {e w : Expr md} :
      J.whnf env dep e w →
      exprMemberFree ctx.names w = true →
      exprNoFvarIn ctx.nP ctx.hi w = true →
      ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e w
  | pi {ctx : ModeledPosCtx md} {targets : List (Expr md)} {dep : Nat}
      {e dom body bodyNf : Expr md} {mb : BinderMeta} :
      J.whnf env dep e (.forallE dom body mb) →
      exprMemberFree ctx.names dom = true →
      exprNoFvarIn ctx.nP ctx.hi dom = true →
      ModeledPosFieldD J WsGoal env rootTargets ctx targets (dep + 1)
        (body.instantiate1 (.fvar dep dom)) bodyNf →
      ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e (.forallE dom (bodyNf.abstract1 dep) mb)
  | hole {ctx : ModeledPosCtx md} {targets : List (Expr md)} {dep m : Nat}
      {e hty : Expr md} {args : List (Expr md)} :
      J.whnf env dep e (Expr.mkAppN (.fvar (ctx.nP + m) hty) args) →
      m < ctx.totalHoles →
      args.length = ctx.holeAr m →
      (∀ a ∈ args, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) args)
  | cont {ctx ctxBase : ModeledPosCtx md} {targets baseTargets : List (Expr md)}
      {dep : Nat} {e : Expr md} {C : Key md}
      {cvC : ConstantVal md} {capsC : IndCaps md}
      {us : List Level} {pArgs iArgs : List (Expr md)}
      {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} :
      ((ctxBase = ctx ∧ baseTargets = targets) ∨
        (ctxBase = ctx.resetCont ∧ baseTargets = rootTargets)) →
      J.whnf env dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) →
      env.find? C = some (.indInfo cvC capsC) →
      C ≠ Ix.Kernel.quotName →
      ctx.names.contains C = false →
      capsC.all ≠ [] →
      us.length = cvC.levelParams.length →
      pArgs.length = capsC.nparams →
      (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
        exprMemberFree ctx.names d = true) →
      (∀ a ∈ iArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      ctx.sort = some bs →
      grpNames.Nodup →
      (∀ x, x ∈ grpNames ↔ x ∈ capsC.all) →
      cIdxs.length = grpNames.length →
      instTys.length = grpNames.length →
      (∃ cC, cC < grpNames.length ∧ grpNames.getD cC default = C ∧ iArgs.length = cIdxs.getD cC 0) →
      (∃ tyF, J.infer env ctxBase.hi (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF) →
      (∀ c, c < grpNames.length →
        ModeledPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets
          cvC.levelParams capsC.nparams us pArgs bs grpNames cIdxs instTys c) →
      ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e
        (Expr.mkAppN (.const C us) (pArgs ++ iArgs))

/-- Per-member container witness inside `ModeledPosFieldD.cont`. -/
inductive ModeledPosContMem (J : JudgementsW md) (WsGoal : Expr md → Expr md → Prop)
    (env : Env md) (rootTargets : List (Expr md)) :
    ModeledPosCtx md → ModeledPosCtx md → List (Expr md) →
    List LevelParam → Nat → List Level → List (Expr md) →
    Level → List (Key md) → List Nat → List (Expr md) → Nat → Prop where
  | mk {ctx ctxBase : ModeledPosCtx md} {baseTargets : List (Expr md)}
      {lpsC : List LevelParam} {nPc : Nat}
      {us : List Level} {pArgs : List (Expr md)} {bs sM : Level}
      {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
      {c : Nat} {cvCm : ConstantVal md} {capsCm : IndCaps md}
      {ibs : List (Expr md × BinderMeta)}
      {ctors : List (ConstantVal md × Nat)} :
      env.find? (grpNames.getD c default) = some (.indInfo cvCm capsCm) →
      cvCm.levelParams = lpsC →
      uInstPisWith pArgs (cvCm.type.instantiateLevelParams lpsC us) = some (instTys.getD c default) →
      (instTys.getD c default).stripPis (cIdxs.getD c 0) = some (ibs, .sort sM) →
      (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ bs) →
      (∀ b ∈ ibs, exprNoFvarIn ctx.nP ctxBase.hi b.1 = true) →
      ctors.length = capsCm.ctors.length →
      (∀ j (hj : j < ctors.length),
        ModeledPosContCtor J WsGoal env rootTargets ctxBase baseTargets nPc us pArgs
          grpNames cIdxs instTys c (capsCm.ctors.getD j default) ctors[j].1 ctors[j].2) →
      ModeledPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets
        lpsC nPc us pArgs bs grpNames cIdxs instTys c

/-- Per-constructor container witness inside `ModeledPosContMem`. -/
inductive ModeledPosContCtor (J : JudgementsW md) (WsGoal : Expr md → Expr md → Prop)
    (env : Env md) (rootTargets : List (Expr md)) :
    ModeledPosCtx md → List (Expr md) → Nat → List Level → List (Expr md) →
    List (Key md) → List Nat → List (Expr md) →
    Nat → Key md → ConstantVal md → Nat → Prop where
  | mk {ctxBase : ModeledPosCtx md} {baseTargets : List (Expr md)}
      {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
      {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
      {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
      {instCur ty_cj : Expr md} {s_cj : Level}
      {ords : List Bool} {nfs resArgs : List (Expr md)} :
      env.find? ctorKey = some (.ctorInfo cvCj nPc nFj) →
      uNestCrest grpNames us pArgs
        ((List.range grpNames.length).map fun c' =>
          .fvar (ctxBase.hi + c') (instTys.getD c' default))
        (cvCj.type.instantiateLevelParams cvCj.levelParams us) = some instCur →
      J.infer env (ctxBase.hi + grpNames.length) instCur ty_cj →
      J.sort env (ctxBase.hi + grpNames.length) ty_cj s_cj →
      ModeledPosTeleD J WsGoal env rootTargets (ctxBase.pushCont cIdxs)
        (baseTargets ++ contHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs)
        (ctxBase.hi + grpNames.length) nFj 0 instCur ords nfs (ctxBase.totalHoles + c) resArgs →
      ModeledPosContCtor J WsGoal env rootTargets ctxBase baseTargets nPc us pArgs
        grpNames cIdxs instTys c ctorKey cvCj nFj

/-- Rules-tier positivity derivation for a constructor's field telescope, carrying `WsGoal`
concrete-target agreement for every field domain. -/
inductive ModeledPosTeleD (J : JudgementsW md) (WsGoal : Expr md → Expr md → Prop)
    (env : Env md) (rootTargets : List (Expr md)) :
    ModeledPosCtx md → List (Expr md) → Nat → Nat → Nat → Expr md →
    List Bool → List (Expr md) → Nat → List (Expr md) → Prop where
  | nil {ctx : ModeledPosCtx md} {targets : List (Expr md)} {base j m : Nat}
      {hty : Expr md} {resArgs : List (Expr md)} :
      m < ctx.totalHoles →
      resArgs.length = ctx.holeAr m →
      (∀ a ∈ resArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      ModeledPosTeleD J WsGoal env rootTargets ctx targets base 0 j
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs) [] [] m resArgs
  | cons {ctx : ModeledPosCtx md} {targets : List (Expr md)} {base nF j m : Nat}
      {dom body domNf : Expr md} {mb : BinderMeta}
      {ord : Bool} {ords : List Bool} {restNfs resArgs : List (Expr md)} :
      ModeledPosFieldD J WsGoal env rootTargets ctx targets (base + j) dom domNf →
      (ord = true → exprNoFvarIn ctx.nP ctx.hi domNf = true) →
      (ord = false → body.looseBVarsBounded 0 = true ∧
        ∀ nf ∈ restNfs, exprNoFvarIn (base + j) (base + j + 1) nf = true) →
      ((ord = true ∧ exprMemberFree ctx.names dom = true ∧ exprNoFvarIn ctx.nP ctx.hi dom = true) ∨
        ∃ dom_conc ws : Expr md,
          ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (base + j - ctx.hi) 0 dom) dom_conc ∧
          WsGoal dom_conc ws ∧
          ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (base + j - ctx.hi) 0 domNf) ws) →
      ModeledPosTeleD J WsGoal env rootTargets ctx targets base nF (j + 1)
        (body.instantiate1 (.fvar (base + j) dom)) ords restNfs m resArgs →
      ModeledPosTeleD J WsGoal env rootTargets ctx targets base (nF + 1) j
        (.forallE dom body mb) (ord :: ords) (domNf :: restNfs) m resArgs

end

mutual

/-- Covariant transport of `ModeledPosFieldD` along any `JudgementsWHom`. -/
theorem ModeledPosFieldD.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets : List (Expr md)}
    {ctx : ModeledPosCtx md} {targets : List (Expr md)} {dep : Nat} {e nf : Expr md}
    (h : ModeledPosFieldD J₁ WsGoal env rootTargets ctx targets dep e nf) :
    ModeledPosFieldD J₂ WsGoal env rootTargets ctx targets dep e nf :=
  match h with
  | .constSelf hmf hnf => .constSelf hmf hnf
  | .const hw hmf hnf => .const (hH.whnf hw) hmf hnf
  | .pi hw hmf hnf hb => .pi (hH.whnf hw) hmf hnf (hb.mapJ hH)
  | .hole hw hm hlen hargs => .hole (hH.whnf hw) hm hlen hargs
  | .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF hrec =>
    .cont hbase (hH.whnf hw) hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr
      (let ⟨tyF, h⟩ := hinfF; ⟨tyF, hH.infer h⟩)
      fun c hc => (hrec c hc).mapJ hH

theorem ModeledPosContMem.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets : List (Expr md)}
    {ctx ctxBase : ModeledPosCtx md} {baseTargets : List (Expr md)}
    {lpsC : List LevelParam} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)} {bs : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} {c : Nat}
    (h : ModeledPosContMem J₁ WsGoal env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    ModeledPosContMem J₂ WsGoal env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c :=
  match h with
  | .mk hf hlps hinst hst hev hno hclen hctors =>
    .mk hf hlps hinst hst hev hno hclen fun j hj => (hctors j hj).mapJ hH

theorem ModeledPosContCtor.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets : List (Expr md)}
    {ctxBase : ModeledPosCtx md} {baseTargets : List (Expr md)}
    {nPc : Nat} {us : List Level}
    {pArgs : List (Expr md)} {grpNames : List (Key md)} {cIdxs : List Nat}
    {instTys : List (Expr md)} {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    (h : ModeledPosContCtor J₁ WsGoal env rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) :
    ModeledPosContCtor J₂ WsGoal env rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj :=
  match h with
  | .mk hf hcr hinf hsort htele =>
    .mk hf hcr (hH.infer hinf) (hH.sort hsort) (htele.mapJ hH)

theorem ModeledPosTeleD.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets : List (Expr md)}
    {ctx : ModeledPosCtx md} {targets : List (Expr md)} {base nF j m : Nat}
    {e : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : ModeledPosTeleD J₁ WsGoal env rootTargets ctx targets base nF j e ords nfs m resArgs) :
    ModeledPosTeleD J₂ WsGoal env rootTargets ctx targets base nF j e ords nfs m resArgs :=
  match h with
  | .nil hm hlen hargs => .nil hm hlen hargs
  | .cons hf hord hu4 hws hrest => .cons (hf.mapJ hH) hord hu4 hws (hrest.mapJ hH)

end

end ModeledPosDefs

/-- Facts about previously installed inductive blocks in `c.env` that may appear as nested
containers during Pass 3 (`peers_check_pos`) and Pass 4 (`check_aux_members`). -/
structure InstalledContFacts (c : ScopedCtx) : Prop where
  /-- An inductive projection record in `c.E` never keys to `Quot`. -/
  ind_ne_quot : ∀ {a : _root_.Address} {cm : Ixon.Constant} {p : Ixon.InductiveProj},
    Ix.Cert.recordAt c.E a = some cm → cm.info = .iPrj p →
    c.κ a ≠ Ix.Kernel.quotName
  /-- Installed inductives and constructors store positional level parameters `List.range n`. -/
  ind_pos_lps : ∀ {k : KKey} {cv : ConstantVal .anon} {caps : IndCaps .anon},
    c.env.find? k = some (.indInfo cv caps) → cv.levelParams = List.range cv.levelParams.length
  ctor_pos_lps : ∀ {k : KKey} {cv : ConstantVal .anon} {nP nF : Nat},
    c.env.find? k = some (.ctorInfo cv nP nF) → cv.levelParams = List.range cv.levelParams.length
  /-- Whenever a block `cblk` has a member stored in `c.env` at an `iPrj` record for `cblk` and
  decodes from hashed bytes to `cb`, `cb` is a `.muts ms` whose `.indc` entries occupy a prefix
  `0 ..< ak`, every member `i < ak` is stored in `c.env` at `c.κ (iprjAddr cblk i)`, and every
  constructor `j < ind.ctors.size` is stored in `c.env` at `c.κ (cprjAddr cblk i j)` with
  uniform own-level occurrences `ConstsAtLevels` after stripping `nPc` leading parameter binders. -/
  muts_block : ∀ {cblk : _root_.Address} {cb : Ixon.Constant} {bytes : ByteArray} {cs : List (Call F)},
    (∃ i cm ip cv caps,
      c.env.find? (c.κ (iprjAddr cblk i)) = some (.indInfo cv caps) ∧
      Ix.Cert.recordAt c.E (iprjAddr cblk i) = some cm ∧
      cm.info = .iPrj ip ∧ ip.block = cblk) →
    Good c.toCtx cs → Hashed cs bytes → Address.blake3Pure bytes = cblk →
    Ixon.deConstantExact bytes = .ok cb →
    ∃ (ms : Array Ixon.MutConst) (ak : Nat),
      Ix.Cert.recordAt c.E cblk = some cb ∧
      cb.info = .muts ms ∧
      0 < ak ∧ ak ≤ ms.size ∧ ak < 72057594037927936 ∧
      (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) ∧
      (∀ i < ak, ∀ ind, ms[i]? = some (.indc ind) →
        c.κ (iprjAddr cblk i) ≠ unresolvedKey ∧
        (∃ cv caps,
          c.env.find? (c.κ (iprjAddr cblk i)) = some (.indInfo cv caps) ∧
          caps.all = ((List.range ak).map fun m => c.κ (iprjAddr cblk m)) ∧
          caps.nparams = ind.params.toNat ∧
          caps.ctors = ((List.range ind.ctors.size).map fun j => c.κ (cprjAddr cblk i j))) ∧
        ∀ j < ind.ctors.size,
          ∃ cvC nPc nFj,
            c.env.find? (c.κ (cprjAddr cblk i j)) = some (.ctorInfo cvC nPc nFj) ∧
            ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
              ConstsAtLevels ((List.range ak).map fun m => c.κ (iprjAddr cblk m))
                (cvC.levelParams.map .param) body)

/-! ## Section 2: `Tm`, `NoIdx`, `exprNoFvarIn`, `exprMemberFree`, and Substitution Helpers -/

private abbrev fieldListEnum : String := Obs.Names.«Lists::Node<Field>»
private abbrev derivedEntryListEnum : String :=
  Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»

private theorem bounded_sub {cs₁ cs₂ : List (Call F)}
    (h : IxVM.Consistency.Bounded cs₂) (hsub : ∀ cl ∈ cs₁, cl ∈ cs₂) :
    IxVM.Consistency.Bounded cs₁ :=
  let ⟨rom, hv, ha, hc⟩ := h
  ⟨rom, hv, ha, fun cl hcl => hc cl (hsub cl hcl)⟩

theorem exprMemberFree_instShift {names : List KKey} :
    ∀ {V B : KExpr} {k : Nat},
      exprMemberFree names V = true → exprMemberFree names B = true →
      exprMemberFree names (instShift V k B) = true
  | _, .bvar i, k, hV, _ => by
    unfold instShift Expr.instantiate1Lift
    split
    · rw [exprMemberFree_liftLooseBVars names]; exact hV
    · split <;> rfl
  | _, .fvar _ _, _, _, _ | _, .sort _, _, _, _ | _, .lit _, _, _, _ => rfl
  | _, .const _ _, _, _, hB => hB
  | V, .app f a, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at hB ⊢
    exact ⟨exprMemberFree_instShift hV hB.1, exprMemberFree_instShift hV hB.2⟩
  | V, .lam t b _, k, hV, hB | V, .forallE t b _, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at hB ⊢
    exact ⟨exprMemberFree_instShift hV hB.1, exprMemberFree_instShift hV hB.2⟩
  | V, .letE t v b _, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at hB ⊢
    exact ⟨⟨exprMemberFree_instShift hV hB.1.1, exprMemberFree_instShift hV hB.1.2⟩,
      exprMemberFree_instShift hV hB.2⟩
  | V, .proj sn i e, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at hB ⊢
    exact ⟨hB.1, exprMemberFree_instShift (B := e) hV hB.2⟩

theorem exprNoFvarIn_liftLooseBVars {md : Mode} {lo hi : Nat} :
    ∀ {e : Expr md} {s k : Nat},
      exprNoFvarIn lo hi e = true → exprNoFvarIn lo hi (e.liftLooseBVars s k) = true
  | .bvar i, s, k, _ => by unfold Expr.liftLooseBVars; split <;> rfl
  | .fvar _ _, _, _, h => h
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, s, k, h => by
    simp only [Expr.liftLooseBVars, exprNoFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoFvarIn_liftLooseBVars h.1, exprNoFvarIn_liftLooseBVars h.2⟩
  | .lam t b _, s, k, h | .forallE t b _, s, k, h => by
    simp only [Expr.liftLooseBVars, exprNoFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoFvarIn_liftLooseBVars h.1, exprNoFvarIn_liftLooseBVars h.2⟩
  | .letE t v b _, s, k, h => by
    simp only [Expr.liftLooseBVars, exprNoFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprNoFvarIn_liftLooseBVars h.1.1, exprNoFvarIn_liftLooseBVars h.1.2⟩,
      exprNoFvarIn_liftLooseBVars h.2⟩
  | .proj _ _ e, s, k, h => exprNoFvarIn_liftLooseBVars (e := e) h

theorem exprNoFvarIn_instShift {lo hi : Nat} :
    ∀ {V B : KExpr} {k : Nat},
      exprNoFvarIn lo hi V = true → exprNoFvarIn lo hi B = true →
      exprNoFvarIn lo hi (instShift V k B) = true
  | _, .bvar i, k, hV, _ => by
    unfold instShift Expr.instantiate1Lift
    split
    · exact exprNoFvarIn_liftLooseBVars hV
    · split <;> rfl
  | _, .fvar _ _, _, _, hB => hB
  | _, .sort _, _, _, _ | _, .const _ _, _, _, _ | _, .lit _, _, _, _ => rfl
  | V, .app f a, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprNoFvarIn, Bool.and_eq_true] at hB ⊢
    exact ⟨exprNoFvarIn_instShift hV hB.1, exprNoFvarIn_instShift hV hB.2⟩
  | V, .lam t b _, k, hV, hB | V, .forallE t b _, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprNoFvarIn, Bool.and_eq_true] at hB ⊢
    exact ⟨exprNoFvarIn_instShift hV hB.1, exprNoFvarIn_instShift hV hB.2⟩
  | V, .letE t v b _, k, hV, hB => by
    simp only [instShift, Expr.instantiate1Lift, exprNoFvarIn, Bool.and_eq_true] at hB ⊢
    exact ⟨⟨exprNoFvarIn_instShift hV hB.1.1, exprNoFvarIn_instShift hV hB.1.2⟩,
      exprNoFvarIn_instShift hV hB.2⟩
  | V, .proj _ _ e, k, hV, hB => exprNoFvarIn_instShift (B := e) hV hB

theorem fvarsBelow_liftLooseBVars {md : Mode} {d : Nat} :
    ∀ {e : Expr md} {s k : Nat}, e.fvarsBelow d → (e.liftLooseBVars s k).fvarsBelow d
  | .bvar _, _, _, _ => by unfold Expr.liftLooseBVars; split <;> trivial
  | .fvar _ _, _, _, h => h
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => trivial
  | .app _ _, _, _, ⟨hf, ha⟩ => ⟨fvarsBelow_liftLooseBVars hf, fvarsBelow_liftLooseBVars ha⟩
  | .lam _ _ _, _, _, ⟨ht, hb⟩ | .forallE _ _ _, _, _, ⟨ht, hb⟩ =>
    ⟨fvarsBelow_liftLooseBVars ht, fvarsBelow_liftLooseBVars hb⟩
  | .letE _ _ _ _, _, _, ⟨ht, hv, hb⟩ =>
    ⟨fvarsBelow_liftLooseBVars ht, fvarsBelow_liftLooseBVars hv, fvarsBelow_liftLooseBVars hb⟩
  | .proj _ _ e, _, _, he => fvarsBelow_liftLooseBVars (e := e) he

theorem fvarsBelow_instShift {d : Nat} :
    ∀ {V B : KExpr} {k : Nat}, V.fvarsBelow d → B.fvarsBelow d → (instShift V k B).fvarsBelow d
  | _, .bvar _, _, hV, _ => by
    unfold instShift Expr.instantiate1Lift
    split
    · exact fvarsBelow_liftLooseBVars hV
    · split <;> trivial
  | _, .fvar _ _, _, _, hB => hB
  | _, .sort _, _, _, _ | _, .const _ _, _, _, _ | _, .lit _, _, _, _ => trivial
  | _, .app _ _, _, hV, ⟨hf, ha⟩ => ⟨fvarsBelow_instShift hV hf, fvarsBelow_instShift hV ha⟩
  | _, .lam _ _ _, _, hV, ⟨ht, hb⟩ | _, .forallE _ _ _, _, hV, ⟨ht, hb⟩ =>
    ⟨fvarsBelow_instShift hV ht, fvarsBelow_instShift hV hb⟩
  | _, .letE _ _ _ _, _, hV, ⟨ht, hv, hb⟩ =>
    ⟨fvarsBelow_instShift hV ht, fvarsBelow_instShift hV hv, fvarsBelow_instShift hV hb⟩
  | _, .proj _ _ e, _, hV, he => fvarsBelow_instShift (B := e) hV he

/-- Every represented term at local depth `k` has all loose bound variables below `k`. -/
theorem tm_looseBVarsBounded {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F},
      Tm κ d Γ h k E p → E.looseBVarsBounded k = true := by
  intro k E p rep
  induction rep with
  | bvarLocal _ _ hi =>
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; exact hi
  | bvarFree _ _ _ _ => rfl
  | sort _ _ _ | const _ _ _ _ | litNat _ _ _ | litStr _ _ _ => rfl
  | app _ _ _ ihf iha => simp [Expr.looseBVarsBounded, ihf, iha]
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb => simp [Expr.looseBVarsBounded, iht, ihb]
  | letE _ _ _ _ _ ihv ihb => exact SubstAux.lbb_instShift0 ihv ihb
  | proj _ _ _ ihe => exact ihe

/-- Every represented term at opening depth `d` has all reachable free variables below `d`. -/
theorem tm_fvarsBelow {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F},
      Tm κ d Γ h k E p → E.fvarsBelow d := by
  intro k E p rep
  induction rep with
  | bvarLocal _ _ _ | sort _ _ _ | const _ _ _ _ | litNat _ _ _ | litStr _ _ _ => trivial
  | bvarFree _ _ hk hd =>
    show fvIdx d _ _ < d
    unfold fvIdx; omega
  | app _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ ihv ihb => exact fvarsBelow_instShift ihv ihb
  | proj _ _ _ ihe => exact ihe

/-- When a keying `κ` never resolves any address to a key in `names`, every `Tm κ` term is
automatically `exprMemberFree names`. -/
theorem tm_exprMemberFree {κ : _root_.Address → KKey} {names : List KKey}
    (hfresh : ∀ a : Bytes.Address, κ (ixAddr a) ≠ unresolvedKey →
      names.contains (κ (ixAddr a)) = false)
    {d : Nat} {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F},
      Tm κ d Γ h k E p → exprMemberFree names E = true := by
  intro k E p rep
  induction rep with
  | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | litNat _ _ _ | litStr _ _ _ => rfl
  | @const k addr ap lp a us _ res _ _ _ _ =>
    simp only [exprMemberFree, hfresh a res.ne, Bool.not_false]
  | app _ _ _ ihf iha => simp [exprMemberFree, ihf, iha]
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb => simp [exprMemberFree, iht, ihb]
  | letE _ _ _ _ _ ihv ihb => exact exprMemberFree_instShift ihv ihb
  | @proj k addr ap ep a i E res _ _ _ _ ihe =>
    simp only [exprMemberFree, hfresh a res.ne, ihe, Bool.not_false, Bool.and_self]

private theorem lvEqList_length : ∀ {xs ys : List KLevel}, LvEqList xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (h fun _ => 0) (by simp [Ix.Kernel.Level.EvalEqList])
  | _ :: _, [], h => absurd (h fun _ => 0) (by simp [Ix.Kernel.Level.EvalEqList])
  | _ :: _, _ :: _, h => congrArg Nat.succ (lvEqList_length fun φ => (h φ).2)

private theorem repList_imp {en : String} {α : Type _} {R₁ R₂ : Heap F → α → SourceValue F → Prop}
    {h : Heap F} (hf : ∀ a v, R₁ h a v → R₂ h a v) :
    ∀ {xs : List α} {p : SourceValue F}, RepList en R₁ h xs p → RepList en R₂ h xs p
  | _, _, .nil cell => .nil cell
  | _, _, .cons cell hx tl => .cons cell (hf _ _ hx) (repList_imp hf tl)

private theorem repList_mem {en : String} {α : Type _} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} :
    ∀ {xs : List α} {p : SourceValue F}, RepList en R h xs p → ∀ {a : α}, a ∈ xs → ∃ v, R h a v
  | _, _, .nil _, _, ha => nomatch ha
  | _, _, .cons _ hx tl, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hx⟩
    · exact repList_mem tl ha

/-- Core bridge from heap index exclusion (`Specs.Subst.IdxAll`) to kernel `exprNoFvarIn`:
if a term represented at `(d, k)` avoids de Bruijn indices `[k + (d - hi), k + (d - lo))`
(shifted under binders), then its image avoids fvars `[lo, hi)`. -/
private theorem idxAll_implies_exprNoFvarIn {κ : _root_.Address → KKey} {d lo hi : Nat}
    {Γ : Nat → KExpr} {h : Heap F} (hlo : lo ≤ hi) (hhi : hi ≤ d) :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F} {m : Nat},
      Tm κ d Γ h k E p →
      Specs.Subst.IdxAll h (fun n i => ZMod.val i < (k - m) + (d - hi) + n ∨
        (k - m) + (d - lo) + n ≤ ZMod.val i) m p →
      m ≤ k →
      exprNoFvarIn lo hi E = true := by
  intro k E p m rep
  induction rep generalizing m with
  | bvarLocal _ _ _ | sort _ _ _ | const _ _ _ _ | litNat _ _ _ | litStr _ _ _ =>
    intro _ _; rfl
  | @bvarFree k addr i cell _ hk hd =>
    intro hall hmk
    obtain ⟨i', hfeq, hP⟩ := SubstAux.idxAll_bvar_inv hall (loadValue_enum_cell cell)
    injection hfeq with hieq; subst hieq
    simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold fvIdx
    omega
  | app cell _ _ ihf iha =>
    intro hall hmk
    obtain ⟨hf, ha⟩ := SubstAux.idxAll_app_inv hall (loadValue_enum_cell cell)
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨ihf hf hmk, iha ha hmk⟩
  | @lam k addr T B ℓ tp bp lp cell _ _ _ iht ihb =>
    intro hall hmk
    obtain ⟨ht, hb⟩ := SubstAux.idxAll_lam_inv hall (loadValue_enum_cell cell)
    simp only [exprNoFvarIn, Bool.and_eq_true]
    refine ⟨iht ht hmk, ihb (m := m + 1) ?_ (by omega)⟩
    exact SubstAux.idxAll_mono hb (fun n i hi' => by
      have hsub : k + 1 - (m + 1) = k - m := by omega
      rw [hsub]; exact hi')
  | @forallE k addr T B ℓ tp bp lp cell _ _ _ iht ihb =>
    intro hall hmk
    obtain ⟨ht, hb⟩ := SubstAux.idxAll_forallE_inv hall (loadValue_enum_cell cell)
    simp only [exprNoFvarIn, Bool.and_eq_true]
    refine ⟨iht ht hmk, ihb (m := m + 1) ?_ (by omega)⟩
    exact SubstAux.idxAll_mono hb (fun n i hi' => by
      have hsub : k + 1 - (m + 1) = k - m := by omega
      rw [hsub]; exact hi')
  | @letE k addr T V B tp vp bp cell _ _ _ _ ihv ihb =>
    intro hall hmk
    obtain ⟨_, hv, hb⟩ := SubstAux.idxAll_letE_inv hall (loadValue_enum_cell cell)
    have hV := ihv hv hmk
    have hB := ihb (m := m + 1) (SubstAux.idxAll_mono hb (fun n i hi' => by
      have hsub : k + 1 - (m + 1) = k - m := by omega
      rw [hsub]; exact hi')) (by omega)
    exact exprNoFvarIn_instShift hV hB
  | proj cell _ _ ihe =>
    intro hall hmk
    exact ihe (SubstAux.idxAll_proj_inv hall (loadValue_enum_cell cell)) hmk

theorem noIdx_implies_exprNoFvarIn {κ : _root_.Address → KKey} {d lo hi k : Nat}
    {Γ : Nat → KExpr} {h : Heap F} {E : KExpr} {p : SourceValue F}
    (hlo : lo ≤ hi) (hhi : hi ≤ d) (rep : Tm κ d Γ h k E p)
    (hno : Specs.Subst.NoIdx h (k + (d - hi)) (k + (d - lo)) p) :
    exprNoFvarIn lo hi E = true :=
  idxAll_implies_exprNoFvarIn hlo hhi rep
    (by simpa [Specs.Subst.NoIdx] using hno) (Nat.zero_le k)

theorem noIdxF_implies_exprNoFvarIn {κ : _root_.Address → KKey} {d lo hi k : Nat}
    {Γ : Nat → KExpr} {h : Heap F} {E : KExpr} {p : SourceValue F}
    (hlo : lo ≤ hi) (hhi : hi ≤ d)
    (hbound : k + (d - lo) + 9223372036854775808 ≤ Aiur.Library.U32.Goldilocks.modulus)
    (rep : Tm κ d Γ h k E p)
    (hno : Specs.Subst.NoIdxF h (k + (d - hi)) (k + (d - lo)) p) :
    exprNoFvarIn lo hi E = true :=
  noIdx_implies_exprNoFvarIn hlo hhi rep (SubstAux.noIdx_of_noIdxF_tm rep hbound hno)

private theorem idxAll_implies_looseBVarsBounded_pred {κ : _root_.Address → KKey} {d : Nat}
    {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F} {m : Nat},
      Tm κ d Γ h k E p →
      k = m + 1 →
      Specs.Subst.IdxAll h (fun n i => ZMod.val i < n ∨ 1 + n ≤ ZMod.val i) m p →
      E.looseBVarsBounded m = true := by
  intro k E p m rep
  induction rep generalizing m with
  | @bvarLocal k addr i cell _ hi =>
    intro hkm hall
    obtain ⟨i', hfeq, hP⟩ := SubstAux.idxAll_bvar_inv hall (loadValue_enum_cell cell)
    injection hfeq with hieq; subst hieq
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq]
    omega
  | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _ | litNat _ _ _ | litStr _ _ _ =>
    intro _ _; rfl
  | app cell _ _ ihf iha =>
    intro hkm hall
    obtain ⟨hf, ha⟩ := SubstAux.idxAll_app_inv hall (loadValue_enum_cell cell)
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ihf hkm hf, iha hkm ha⟩
  | lam cell _ _ _ iht ihb =>
    intro hkm hall
    obtain ⟨ht, hb⟩ := SubstAux.idxAll_lam_inv hall (loadValue_enum_cell cell)
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨iht hkm ht, ihb (by omega) hb⟩
  | forallE cell _ _ _ iht ihb =>
    intro hkm hall
    obtain ⟨ht, hb⟩ := SubstAux.idxAll_forallE_inv hall (loadValue_enum_cell cell)
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨iht hkm ht, ihb (by omega) hb⟩
  | letE cell _ _ _ _ ihv ihb =>
    intro hkm hall
    obtain ⟨_, hv, hb⟩ := SubstAux.idxAll_letE_inv hall (loadValue_enum_cell cell)
    exact SubstAux.lbb_instShift0 (ihv hkm hv) (ihb (by omega) hb)
  | proj cell _ _ ihe =>
    intro hkm hall
    exact ihe hkm (SubstAux.idxAll_proj_inv hall (loadValue_enum_cell cell))

private theorem looseBVarsBounded_zero_of_noIdx0 {κ : _root_.Address → KKey} {d : Nat}
    {Γ : Nat → KExpr} {h : Heap F} {E : KExpr} {p : SourceValue F}
    (rep : Tm κ d Γ h 1 E p) (hno : Specs.Subst.NoIdx h 0 1 p) :
    E.looseBVarsBounded 0 = true :=
  idxAll_implies_looseBVarsBounded_pred rep rfl (by simpa [Specs.Subst.NoIdx] using hno)

theorem constsAtLevels_instantiateLevelParams {names : List KKey} {lps : List LevelParam}
    {us : List Level} (hnodup : lps.Nodup) (hlen : us.length = lps.length) :
    ∀ {e : KExpr}, ConstsAtLevels names (lps.map .param) e →
      ConstsAtLevels names us (e.instantiateLevelParams lps us)
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c vs, h => by
    intro hc
    have hvs : vs = lps.map .param := h hc
    subst hvs
    show (lps.map Level.param).map (Level.subst lps us) = us
    rw [List.map_map]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, Function.comp_apply, Level.subst]
    have hgo : ∀ (ks : List LevelParam) (vs : List Level) (j : Nat),
        ks.Nodup → (hvl : vs.length = ks.length) → (hj : j < ks.length) →
        Level.subst.go ks vs ks[j] = vs[j]'(by omega) := by
      intro ks
      induction ks with
      | nil => intro _ _ _ _ hj; exact nomatch hj
      | cons k ks ih =>
        intro vs j hnd hvl hj
        cases vs with
        | nil => simp at hvl
        | cons v vs =>
          cases j with
          | zero => simp [Level.subst.go]
          | succ j' =>
            simp only [List.nodup_cons] at hnd
            simp only [List.getElem_cons_succ, Level.subst.go]
            have hne : k ≠ ks[j']'(by simp at hj; omega) :=
              fun heq => hnd.1 (heq ▸ List.getElem_mem _)
            simp only [hne, ↓reduceIte]
            exact ih vs j' hnd.2 (by simpa using hvl) (by simp at hj; omega)
    exact hgo lps us i hnodup hlen (by omega)
  | .app _ _, ⟨hf, ha⟩ =>
    ⟨constsAtLevels_instantiateLevelParams hnodup hlen hf,
     constsAtLevels_instantiateLevelParams hnodup hlen ha⟩
  | .lam _ _ _, ⟨ht, hb⟩ | .forallE _ _ _, ⟨ht, hb⟩ =>
    ⟨constsAtLevels_instantiateLevelParams hnodup hlen ht,
     constsAtLevels_instantiateLevelParams hnodup hlen hb⟩
  | .letE _ _ _ _, ⟨ht, hv, hb⟩ =>
    ⟨constsAtLevels_instantiateLevelParams hnodup hlen ht,
     constsAtLevels_instantiateLevelParams hnodup hlen hv,
     constsAtLevels_instantiateLevelParams hnodup hlen hb⟩
  | .proj _ _ e, he => constsAtLevels_instantiateLevelParams (e := e) hnodup hlen he

private theorem stripPis_of_uInstPisWith_fvars :
    ∀ {args : List KExpr} {e E_ph : KExpr},
      (∀ a ∈ args, ∃ i ty, a = .fvar i ty) →
      uInstPisWith args e = some E_ph →
      ∃ pbs body, e.stripPis args.length = some (pbs, body) ∧
        ∀ (names : List KKey) (us : List Level),
          ConstsAtLevels names us E_ph ↔ ConstsAtLevels names us body
  | [], e, E_ph, _, h => by
    simp only [uInstPisWith, Option.some.injEq] at h
    exact ⟨[], e, rfl, fun _ _ => by rw [h]⟩
  | a :: args, .forallE d b m, E_ph, hfvs, h => by
    obtain ⟨i, ty, rfl⟩ := hfvs a (List.mem_cons_self ..)
    simp only [uInstPisWith] at h
    obtain ⟨pbs₁, body₁, hst₁, hiff₁⟩ :=
      stripPis_of_uInstPisWith_fvars (fun x hx => hfvs x (List.mem_cons_of_mem _ hx)) h
    obtain ⟨pbs₀, body₀, hst₀, hbody₁⟩ :=
      stripPis_of_instantiate1_fvar (n := args.length) (e := b) (k := 0) hst₁
    refine ⟨(d, m) :: pbs₀, body₀, by simp [Expr.stripPis, hst₀], fun names us => ?_⟩
    rw [hiff₁ names us, hbody₁]
    exact constsAtLevels_instantiate1_fvar (k := 0 + args.length)
  | _ :: _, .bvar _, _, _, h | _ :: _, .fvar _ _, _, _, h | _ :: _, .sort _, _, _, h
  | _ :: _, .const _ _, _, _, h | _ :: _, .lit _, _, _, h | _ :: _, .app _ _, _, _, h
  | _ :: _, .lam _ _ _, _, _, h | _ :: _, .letE _ _ _ _, _, _, h
  | _ :: _, .proj _ _ _, _, _, h => by
    simp [uInstPisWith] at h

private theorem stripPis_of_instantiateLevelParams {lps : List LevelParam} {us : List Level} :
    ∀ {n : Nat} {e : KExpr} {pbs' : List (KExpr × BinderMeta)} {body' : KExpr},
      (e.instantiateLevelParams lps us).stripPis n = some (pbs', body') →
      ∃ pbs₀ body₀, e.stripPis n = some (pbs₀, body₀) ∧
        body' = body₀.instantiateLevelParams lps us
  | 0, e, pbs', body', h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], e, rfl, h.2.symm⟩
  | n + 1, .forallE d b m, pbs', body', h => by
    simp only [Expr.instantiateLevelParams, Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨pbs₁, body₁⟩, hst₁, heq⟩ := h
    injection heq with _ hbody
    subst hbody
    obtain ⟨pbs₀, body₀, hst₀, hbody₁⟩ :=
      stripPis_of_instantiateLevelParams (lps := lps) (us := us) hst₁
    exact ⟨(d, m) :: pbs₀, body₀, by simp [Expr.stripPis, hst₀], hbody₁⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .app _ _, _, _, h
  | _ + 1, .lam _ _ _, _, _, h | _ + 1, .letE _ _ _ _, _, _, h
  | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.instantiateLevelParams, Expr.stripPis] at h

theorem constsAtLevels_liftLooseBVars {names : List KKey} {us : List Level} :
    ∀ {e : KExpr} {s k : Nat}, ConstsAtLevels names us e →
      ConstsAtLevels names us (e.liftLooseBVars s k)
  | .bvar _, _, _, _ => by unfold Expr.liftLooseBVars; split <;> trivial
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .lit _, _, _, _ => trivial
  | .const _ _, _, _, h => h
  | .app _ _, _, _, ⟨hf, ha⟩ => ⟨constsAtLevels_liftLooseBVars hf, constsAtLevels_liftLooseBVars ha⟩
  | .lam _ _ _, _, _, ⟨ht, hb⟩ | .forallE _ _ _, _, _, ⟨ht, hb⟩ =>
    ⟨constsAtLevels_liftLooseBVars ht, constsAtLevels_liftLooseBVars hb⟩
  | .letE _ _ _ _, _, _, ⟨ht, hv, hb⟩ =>
    ⟨constsAtLevels_liftLooseBVars ht, constsAtLevels_liftLooseBVars hv, constsAtLevels_liftLooseBVars hb⟩
  | .proj _ _ e, _, _, he => constsAtLevels_liftLooseBVars (e := e) he

theorem constsAtLevels_instantiate1 {names : List KKey} {us : List Level} :
    ∀ {e v : KExpr} {k : Nat},
      ConstsAtLevels names us e → ConstsAtLevels names us v →
      ConstsAtLevels names us (e.instantiate1 v k)
  | .bvar _, _, _, _, hv => by
    unfold Expr.instantiate1; split
    · exact hv
    · split <;> trivial
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .lit _, _, _, _, _ => trivial
  | .const _ _, _, _, h, _ => h
  | .app _ _, _, _, ⟨hf, ha⟩, hv =>
    ⟨constsAtLevels_instantiate1 hf hv, constsAtLevels_instantiate1 ha hv⟩
  | .lam _ _ _, _, _, ⟨ht, hb⟩, hv | .forallE _ _ _, _, _, ⟨ht, hb⟩, hv =>
    ⟨constsAtLevels_instantiate1 ht hv, constsAtLevels_instantiate1 hb hv⟩
  | .letE _ _ _ _, _, _, ⟨ht, hval, hb⟩, hv =>
    ⟨constsAtLevels_instantiate1 ht hv, constsAtLevels_instantiate1 hval hv,
     constsAtLevels_instantiate1 hb hv⟩
  | .proj _ _ e, _, _, he, hv => constsAtLevels_instantiate1 (e := e) he hv

theorem constsAtLevels_instShift {names : List KKey} {us : List Level} :
    ∀ {v e : KExpr} {k : Nat},
      ConstsAtLevels names us v → ConstsAtLevels names us e →
      ConstsAtLevels names us (instShift v k e)
  | _, .bvar _, _, hv, _ => by
    unfold instShift Expr.instantiate1Lift; split
    · exact constsAtLevels_liftLooseBVars hv
    · split <;> trivial
  | _, .fvar _ _, _, _, _ | _, .sort _, _, _, _ | _, .lit _, _, _, _ => trivial
  | _, .const _ _, _, _, h => h
  | _, .app _ _, _, hv, ⟨hf, ha⟩ => ⟨constsAtLevels_instShift hv hf, constsAtLevels_instShift hv ha⟩
  | _, .lam _ _ _, _, hv, ⟨ht, hb⟩ | _, .forallE _ _ _, _, hv, ⟨ht, hb⟩ =>
    ⟨constsAtLevels_instShift hv ht, constsAtLevels_instShift hv hb⟩
  | _, .letE _ _ _ _, _, hv, ⟨ht, hval, hb⟩ =>
    ⟨constsAtLevels_instShift hv ht, constsAtLevels_instShift hv hval,
     constsAtLevels_instShift hv hb⟩
  | _, .proj _ _ e, _, hv, he => constsAtLevels_instShift (e := e) hv he

theorem constsAtLevels_uInstPisWith {names : List KKey} {us : List Level} :
    ∀ {as : List KExpr} {e res : KExpr},
      (∀ a ∈ as, ConstsAtLevels names us a) →
      ConstsAtLevels names us e →
      uInstPisWith as e = some res →
      ConstsAtLevels names us res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ body _, res, has, he, h =>
    constsAtLevels_uInstPisWith (fun x hx => has x (.tail _ hx))
      (constsAtLevels_instantiate1 he.2 (has a (.head _))) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h =>
    nomatch h

private theorem liftLooseBVars_eq_self_of_lbb {md : Mode} :
    ∀ {e : Expr md} {c s k : Nat}, e.looseBVarsBounded c = true → c ≤ k →
      e.liftLooseBVars s k = e
  | .bvar i, c, s, k, h, hle => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.liftLooseBVars; split <;> [omega; rfl]
  | .fvar _ _, _, _, _, _, _ | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _ | .lit _, _, _, _, _, _ => rfl
  | .app f a, c, s, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, liftLooseBVars_eq_self_of_lbb h.1 hle,
      liftLooseBVars_eq_self_of_lbb h.2 hle]
  | .lam t b _, c, s, k, h, hle | .forallE t b _, c, s, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, liftLooseBVars_eq_self_of_lbb h.1 hle,
      liftLooseBVars_eq_self_of_lbb h.2 (Nat.add_le_add_right hle 1)]
  | .letE t v b _, c, s, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, liftLooseBVars_eq_self_of_lbb h.1.1 hle,
      liftLooseBVars_eq_self_of_lbb h.1.2 hle,
      liftLooseBVars_eq_self_of_lbb h.2 (Nat.add_le_add_right hle 1)]
  | .proj _ _ e, c, s, k, h, hle => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_eq_self_of_lbb (e := e) h hle]

private theorem instantiate1Lift_eq_self_of_lbb {md : Mode} :
    ∀ {e V : Expr md} {c k : Nat}, e.looseBVarsBounded c = true → c ≤ k →
      e.instantiate1Lift V k = e
  | .bvar i, V, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.instantiate1Lift
    split
    · omega
    · split <;> [omega; rfl]
  | .fvar _ _, _, _, _, _, _ | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _ | .lit _, _, _, _, _, _ => rfl
  | .app f a, V, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_self_of_lbb h.1 hle,
      instantiate1Lift_eq_self_of_lbb h.2 hle]
  | .lam t b _, V, c, k, h, hle | .forallE t b _, V, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_self_of_lbb h.1 hle,
      instantiate1Lift_eq_self_of_lbb h.2 (Nat.add_le_add_right hle 1)]
  | .letE t v b _, V, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_self_of_lbb h.1.1 hle,
      instantiate1Lift_eq_self_of_lbb h.1.2 hle,
      instantiate1Lift_eq_self_of_lbb h.2 (Nat.add_le_add_right hle 1)]
  | .proj _ _ e, V, c, k, h, hle => by
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_self_of_lbb (e := e) h hle]

theorem uReplaceFVars_liftLooseBVars {md : Mode} {f : Nat → Option (Expr md)}
    (hlbb : ∀ i r, f i = some r → r.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (s k : Nat),
      uReplaceFVars f (e.liftLooseBVars s k) = (uReplaceFVars f e).liftLooseBVars s k
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars, uReplaceFVars]; split <;> rfl
  | .fvar i ty, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceFVars]
    cases hfi : f i with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      exact (liftLooseBVars_eq_self_of_lbb (hlbb i r hfi) (Nat.zero_le k)).symm
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app a b, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceFVars,
      uReplaceFVars_liftLooseBVars hlbb a s k, uReplaceFVars_liftLooseBVars hlbb b s k]
  | .lam t b _, s, k | .forallE t b _, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceFVars,
      uReplaceFVars_liftLooseBVars hlbb t s k, uReplaceFVars_liftLooseBVars hlbb b s (k + 1)]
  | .letE t v b _, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceFVars,
      uReplaceFVars_liftLooseBVars hlbb t s k, uReplaceFVars_liftLooseBVars hlbb v s k,
      uReplaceFVars_liftLooseBVars hlbb b s (k + 1)]
  | .proj _ _ e, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceFVars, uReplaceFVars_liftLooseBVars hlbb e s k]

theorem uReplaceFVars_instShift {md : Mode} {f : Nat → Option (Expr md)}
    (hlbb : ∀ i r, f i = some r → r.looseBVarsBounded 0 = true) :
    ∀ (V B : Expr md) (k : Nat),
      uReplaceFVars f (B.instantiate1Lift V k) =
        (uReplaceFVars f B).instantiate1Lift (uReplaceFVars f V) k
  | V, .bvar i, k => by
    simp only [Expr.instantiate1Lift, uReplaceFVars]
    split
    · exact uReplaceFVars_liftLooseBVars hlbb V k 0
    · split <;> rfl
  | _, .fvar i ty, k => by
    simp only [Expr.instantiate1Lift, uReplaceFVars]
    cases hfi : f i with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      exact (instantiate1Lift_eq_self_of_lbb (hlbb i r hfi) (Nat.zero_le k)).symm
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | V, .app a b, k => by
    simp only [Expr.instantiate1Lift, uReplaceFVars,
      uReplaceFVars_instShift hlbb V a k, uReplaceFVars_instShift hlbb V b k]
  | V, .lam t b _, k | V, .forallE t b _, k => by
    simp only [Expr.instantiate1Lift, uReplaceFVars,
      uReplaceFVars_instShift hlbb V t k, uReplaceFVars_instShift hlbb V b (k + 1)]
  | V, .letE t v b _, k => by
    simp only [Expr.instantiate1Lift, uReplaceFVars,
      uReplaceFVars_instShift hlbb V t k, uReplaceFVars_instShift hlbb V v k,
      uReplaceFVars_instShift hlbb V b (k + 1)]
  | V, .proj _ _ e, k => by
    simp only [Expr.instantiate1Lift, uReplaceFVars, uReplaceFVars_instShift hlbb V e k]

private theorem uPhApp?_len {md : Mode} {b : Nat} :
    ∀ {m : Nat} {y : Expr md} {q : Key md × List Level},
      uPhApp? b y m = some q → y.getAppFn = .const q.1 q.2 ∧ y.getAppArgs.length = m
  | 0, .const _ _, _, hy => by
    simp only [uPhApp?, Option.some.injEq] at hy
    rw [← hy]; exact ⟨rfl, rfl⟩
  | 0, .bvar _, _, hy | 0, .fvar _ _, _, hy | 0, .sort _, _, hy | 0, .app _ _, _, hy
  | 0, .lam _ _ _, _, hy | 0, .forallE _ _ _, _, hy | 0, .letE _ _ _ _, _, hy
  | 0, .lit _, _, hy | 0, .proj _ _ _, _, hy => by simp [uPhApp?] at hy
  | m + 1, .app y1 (.fvar j _), q, hy => by
    simp only [uPhApp?] at hy
    split at hy
    · obtain ⟨h1, h2⟩ := uPhApp?_len hy
      simp [Expr.getAppFn, Expr.getAppArgs, h1, h2]
    · exact nomatch hy
  | m + 1, .app _ (.bvar _), _, hy | m + 1, .app _ (.sort _), _, hy | m + 1, .app _ (.const _ _), _, hy
  | m + 1, .app _ (.app _ _), _, hy | m + 1, .app _ (.lam _ _ _), _, hy
  | m + 1, .app _ (.forallE _ _ _), _, hy | m + 1, .app _ (.letE _ _ _ _), _, hy
  | m + 1, .app _ (.lit _), _, hy | m + 1, .app _ (.proj _ _ _), _, hy
  | m + 1, .bvar _, _, hy | m + 1, .fvar _ _, _, hy | m + 1, .sort _, _, hy
  | m + 1, .const _ _, _, hy | m + 1, .lam _ _ _, _, hy | m + 1, .forallE _ _ _, _, hy
  | m + 1, .letE _ _ _ _, _, hy | m + 1, .lit _, _, hy | m + 1, .proj _ _ _, _, hy => by
    simp [uPhApp?] at hy

/-- Every `.const c _` occurrence in `e` satisfies `c ∉ names` (projections are ignored, matching
`KernelCheck::expr_mentions_block`). -/
def exprNoConstIn {md : Mode} (names : List (Key md)) : Expr md → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => true
  | .const c _ => !names.contains c
  | .app f a => exprNoConstIn names f && exprNoConstIn names a
  | .lam t b _ | .forallE t b _ => exprNoConstIn names t && exprNoConstIn names b
  | .letE t v b _ => exprNoConstIn names t && exprNoConstIn names v && exprNoConstIn names b
  | .proj _ _ e => exprNoConstIn names e

private theorem exprNoConstIn_liftLooseBVars {md : Mode} {names : List (Key md)} :
    ∀ {e : Expr md} {s k : Nat},
      exprNoConstIn names e = true → exprNoConstIn names (e.liftLooseBVars s k) = true
  | .bvar _, _, _, _ => by unfold Expr.liftLooseBVars; split <;> rfl
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .lit _, _, _, _ => rfl
  | .const _ _, _, _, h => h
  | .app _ _, _, _, h => by
    simp only [Expr.liftLooseBVars, exprNoConstIn, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoConstIn_liftLooseBVars h.1, exprNoConstIn_liftLooseBVars h.2⟩
  | .lam _ _ _, _, _, h | .forallE _ _ _, _, _, h => by
    simp only [Expr.liftLooseBVars, exprNoConstIn, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoConstIn_liftLooseBVars h.1, exprNoConstIn_liftLooseBVars h.2⟩
  | .letE _ _ _ _, _, _, h => by
    simp only [Expr.liftLooseBVars, exprNoConstIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprNoConstIn_liftLooseBVars h.1.1, exprNoConstIn_liftLooseBVars h.1.2⟩,
      exprNoConstIn_liftLooseBVars h.2⟩
  | .proj _ _ e, _, _, h => exprNoConstIn_liftLooseBVars (e := e) h

private theorem exprNoConstIn_instantiate1Lift {md : Mode} {names : List (Key md)} :
    ∀ {V B : Expr md} {k : Nat},
      exprNoConstIn names V = true → exprNoConstIn names B = true →
      exprNoConstIn names (B.instantiate1Lift V k) = true
  | _, .bvar _, _, hV, _ => by
    unfold Expr.instantiate1Lift
    split
    · exact exprNoConstIn_liftLooseBVars hV
    · split <;> rfl
  | _, .fvar _ _, _, _, _ | _, .sort _, _, _, _ | _, .lit _, _, _, _ => rfl
  | _, .const _ _, _, _, hB => hB
  | _, .app _ _, _, hV, hB => by
    simp only [Expr.instantiate1Lift, exprNoConstIn, Bool.and_eq_true] at hB ⊢
    exact ⟨exprNoConstIn_instantiate1Lift hV hB.1, exprNoConstIn_instantiate1Lift hV hB.2⟩
  | _, .lam _ _ _, _, hV, hB | _, .forallE _ _ _, _, hV, hB => by
    simp only [Expr.instantiate1Lift, exprNoConstIn, Bool.and_eq_true] at hB ⊢
    exact ⟨exprNoConstIn_instantiate1Lift hV hB.1, exprNoConstIn_instantiate1Lift hV hB.2⟩
  | _, .letE _ _ _ _, _, hV, hB => by
    simp only [Expr.instantiate1Lift, exprNoConstIn, Bool.and_eq_true] at hB ⊢
    exact ⟨⟨exprNoConstIn_instantiate1Lift hV hB.1.1, exprNoConstIn_instantiate1Lift hV hB.1.2⟩,
      exprNoConstIn_instantiate1Lift hV hB.2⟩
  | _, .proj _ _ e, _, hV, hB => exprNoConstIn_instantiate1Lift (B := e) hV hB

private theorem constsAtLevels_of_liftLooseBVars {names : List KKey} {us : List Level} :
    ∀ {e : KExpr} {s k : Nat},
      ConstsAtLevels names us (e.liftLooseBVars s k) → ConstsAtLevels names us e
  | .bvar _, _, _, _ | .fvar _ _, _, _, _ | .sort _, _, _, _ | .lit _, _, _, _ => trivial
  | .const _ _, _, _, h => h
  | .app _ _, _, _, ⟨hf, ha⟩ =>
    ⟨constsAtLevels_of_liftLooseBVars hf, constsAtLevels_of_liftLooseBVars ha⟩
  | .lam _ _ _, _, _, ⟨ht, hb⟩ | .forallE _ _ _, _, _, ⟨ht, hb⟩ =>
    ⟨constsAtLevels_of_liftLooseBVars ht, constsAtLevels_of_liftLooseBVars hb⟩
  | .letE _ _ _ _, _, _, ⟨ht, hv, hb⟩ =>
    ⟨constsAtLevels_of_liftLooseBVars ht, constsAtLevels_of_liftLooseBVars hv,
     constsAtLevels_of_liftLooseBVars hb⟩
  | .proj _ _ e, _, _, he => constsAtLevels_of_liftLooseBVars (e := e) he

private theorem constsAtLevels_of_instShift {names : List KKey} {us : List Level} :
    ∀ {V B : KExpr} {k : Nat},
      ConstsAtLevels names us (B.instantiate1Lift V k) →
      ConstsAtLevels names us B ∧ (B.hasLooseBVar k = true → ConstsAtLevels names us V)
  | V, .bvar i, k, h => by
    simp only [Expr.instantiate1Lift] at h
    refine ⟨trivial, fun hlb => ?_⟩
    simp only [Expr.hasLooseBVar, beq_iff_eq] at hlb
    simp only [hlb, ↓reduceIte] at h
    exact constsAtLevels_of_liftLooseBVars h
  | _, .fvar _ _, _, _ | _, .sort _, _, _ | _, .lit _, _, _ =>
    ⟨trivial, fun h => by cases h⟩
  | _, .const _ _, _, h => ⟨h, fun h => by cases h⟩
  | V, .app f a, k, ⟨hf, ha⟩ => by
    have ⟨h1, hv1⟩ := constsAtLevels_of_instShift hf
    have ⟨h2, hv2⟩ := constsAtLevels_of_instShift ha
    refine ⟨⟨h1, h2⟩, fun hlb => ?_⟩
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hlb
    exact hlb.elim hv1 hv2
  | V, .lam t b _, k, ⟨ht, hb⟩ | V, .forallE t b _, k, ⟨ht, hb⟩ => by
    have ⟨h1, hv1⟩ := constsAtLevels_of_instShift ht
    have ⟨h2, hv2⟩ := constsAtLevels_of_instShift hb
    refine ⟨⟨h1, h2⟩, fun hlb => ?_⟩
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hlb
    exact hlb.elim hv1 hv2
  | V, .letE t v b _, k, ⟨ht, hv, hb⟩ => by
    have ⟨h1, hv1⟩ := constsAtLevels_of_instShift ht
    have ⟨h2, hv2⟩ := constsAtLevels_of_instShift hv
    have ⟨h3, hv3⟩ := constsAtLevels_of_instShift hb
    refine ⟨⟨h1, h2, h3⟩, fun hlb => ?_⟩
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hlb
    rcases hlb with (h | h) | h
    · exact hv1 h
    · exact hv2 h
    · exact hv3 h
  | V, .proj _ _ e, k, he => constsAtLevels_of_instShift (B := e) he

private theorem instantiate1Lift_eq_of_not_hasLooseBVar {md : Mode} :
    ∀ {B : Expr md} {k : Nat} (V₁ V₂ : Expr md),
      B.hasLooseBVar k = false → B.instantiate1Lift V₁ k = B.instantiate1Lift V₂ k
  | .bvar i, k, V₁, V₂, h => by
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne] at h
    have hne : i ≠ k := fun he => h he.symm
    simp [Expr.instantiate1Lift, hne]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, V₁, V₂, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.1,
      instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.2]
  | .lam t b _, k, V₁, V₂, h | .forallE t b _, k, V₁, V₂, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.1,
      instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.2]
  | .letE t v b _, k, V₁, V₂, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.1.1,
      instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.1.2,
      instantiate1Lift_eq_of_not_hasLooseBVar V₁ V₂ h.2]
  | .proj _ _ e, k, V₁, V₂, h => by
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_of_not_hasLooseBVar (B := e) V₁ V₂ h]

private theorem hasLooseBVar_uReplaceApps_of_false {md : Mode} {names : List (Key md)}
    {us : List Level} {b n : Nat} :
    ∀ {e : Expr md} {k : Nat},
      e.hasLooseBVar k = false →
      (uReplaceApps (uNestCanonSub names us n) b n e).hasLooseBVar k = false
  | .bvar _, _, h => h
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const c vs, k, _ => by
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.const c vs) with
    | none => rfl
    | some r =>
      unfold uAppHole? uNestCanonSub at hh
      cases hp : uPhApp? b (.const c vs) n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp, Option.bind_some] at hh
        split at hh
        · simp only [Option.map_eq_some_iff] at hh
          obtain ⟨_, _, rfl⟩ := hh; rfl
        · exact nomatch hh
  | .app f a, k, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.app f a) with
    | none =>
      simp only [Option.getD_none, Expr.hasLooseBVar, Bool.or_eq_false_iff]
      exact ⟨hasLooseBVar_uReplaceApps_of_false h.1, hasLooseBVar_uReplaceApps_of_false h.2⟩
    | some r =>
      unfold uAppHole? uNestCanonSub at hh
      cases hp : uPhApp? b (.app f a) n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp, Option.bind_some] at hh
        split at hh
        · simp only [Option.map_eq_some_iff] at hh
          obtain ⟨_, _, rfl⟩ := hh; rfl
        · exact nomatch hh
  | .lam t bo _, k, h | .forallE t bo _, k, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [uReplaceApps, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_uReplaceApps_of_false h.1, hasLooseBVar_uReplaceApps_of_false h.2⟩
  | .letE t v bo _, k, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [uReplaceApps, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨⟨hasLooseBVar_uReplaceApps_of_false h.1.1, hasLooseBVar_uReplaceApps_of_false h.1.2⟩,
      hasLooseBVar_uReplaceApps_of_false h.2⟩
  | .proj _ _ e, k, h => hasLooseBVar_uReplaceApps_of_false (e := e) h

private theorem hasLooseBVar_false_of_looseBVarsBounded {md : Mode} :
    ∀ {e : Expr md} {c k : Nat}, e.looseBVarsBounded c = true → c ≤ k → e.hasLooseBVar k = false
  | .bvar i, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]; omega
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_false_of_looseBVarsBounded h.1 hle,
      hasLooseBVar_false_of_looseBVarsBounded h.2 hle⟩
  | .lam t b _, c, k, h, hle | .forallE t b _, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_false_of_looseBVarsBounded h.1 hle,
      hasLooseBVar_false_of_looseBVarsBounded h.2 (Nat.add_le_add_right hle 1)⟩
  | .letE t v b _, c, k, h, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨⟨hasLooseBVar_false_of_looseBVarsBounded h.1.1 hle,
        hasLooseBVar_false_of_looseBVarsBounded h.1.2 hle⟩,
      hasLooseBVar_false_of_looseBVarsBounded h.2 (Nat.add_le_add_right hle 1)⟩
  | .proj _ _ e, c, k, h, hle => hasLooseBVar_false_of_looseBVarsBounded (e := e) h hle

private theorem hasLooseBVar_uReplaceFVars_of_false {md : Mode} {f : Nat → Option (Expr md)}
    (hlbb : ∀ i r, f i = some r → r.looseBVarsBounded 0 = true) :
    ∀ {e : Expr md} {k : Nat},
      e.hasLooseBVar k = false → (uReplaceFVars f e).hasLooseBVar k = false
  | .bvar _, _, h => h
  | .fvar i _, k, _ => by
    unfold uReplaceFVars
    cases hfi : f i with
    | none => rfl
    | some r => exact hasLooseBVar_false_of_looseBVarsBounded (hlbb i r hfi) (Nat.zero_le k)
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app a b, k, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [uReplaceFVars, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_uReplaceFVars_of_false hlbb h.1, hasLooseBVar_uReplaceFVars_of_false hlbb h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [uReplaceFVars, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_uReplaceFVars_of_false hlbb h.1, hasLooseBVar_uReplaceFVars_of_false hlbb h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [uReplaceFVars, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨⟨hasLooseBVar_uReplaceFVars_of_false hlbb h.1.1,
        hasLooseBVar_uReplaceFVars_of_false hlbb h.1.2⟩,
      hasLooseBVar_uReplaceFVars_of_false hlbb h.2⟩
  | .proj _ _ e, k, h => hasLooseBVar_uReplaceFVars_of_false (e := e) hlbb h

private theorem uReplaceApps_no_member_head_of_lt {md : Mode}
    {names : List (Key md)} {us : List Level} {b n : Nat} :
    ∀ {x : Expr md},
      x.getAppArgs.length < n →
      exprNoConstIn names (uReplaceApps (uNestCanonSub names us n) b n x) = true →
      ∀ c v', c ∈ names → x.getAppFn = .const c v' → False
  | .const c' vs', hlt, hx, c, v', hc, heq => by
    injection heq with hc' _; subst hc'
    have h0 : uPhApp? b (.const c' vs') n = none := by
      cases n with
      | zero => simp [Expr.getAppArgs] at hlt
      | succ _ => rfl
    simp only [uReplaceApps, uAppHole?, h0, Option.bind_none, Option.getD_none,
      exprNoConstIn, Bool.not_eq_true'] at hx
    have hmem : names.contains c' = true := List.contains_iff_mem.mpr hc
    rw [hmem] at hx; cases hx
  | .app x1 x2, hlt, hx, c, v', hc, heq => by
    have hph_x : uPhApp? b (.app x1 x2) n = none := by
      cases hh : uPhApp? b (.app x1 x2) n with
      | none => rfl
      | some p => exact absurd (uPhApp?_len hh).2 (by omega)
    have hhole_x : uAppHole? (uNestCanonSub names us n) b n (.app x1 x2) = none := by
      simp [uAppHole?, hph_x]
    simp only [uReplaceApps, hhole_x, Option.getD_none, exprNoConstIn, Bool.and_eq_true] at hx
    simp only [Expr.getAppArgs, List.length_append, List.length_singleton] at hlt
    exact uReplaceApps_no_member_head_of_lt (by omega) hx.1 c v' hc heq
  | .bvar _, _, _, _, _, _, heq | .fvar _ _, _, _, _, _, _, heq | .sort _, _, _, _, _, _, heq
  | .lam _ _ _, _, _, _, _, _, heq | .forallE _ _ _, _, _, _, _, _, heq
  | .letE _ _ _ _, _, _, _, _, _, heq | .lit _, _, _, _, _, _, heq
  | .proj _ _ _, _, _, _, _, _, heq => by cases heq

private theorem uPhApp?_instantiate1Lift_none_of_noConstIn {md : Mode}
    {names : List (Key md)} {us : List Level} {b : Nat} {V : Expr md} {k : Nat} :
    ∀ {n : Nat} {e : Expr md} {c : Key md} {vs : List Level},
      uPhApp? b (e.instantiate1Lift V k) n = some (c, vs) →
      c ∈ names →
      exprNoConstIn names (uReplaceApps (uNestCanonSub names us n) b n V) = true →
      exprNoConstIn names (uReplaceApps (uNestCanonSub names us n) b n e) = true →
      uPhApp? b e n = some (c, vs) ∨
        (∃ i, e = .bvar i ∧ i = k ∧ uPhApp? b (V.liftLooseBVars k 0) n = some (c, vs)) := by
  intro n
  induction n with
  | zero =>
    intro e c vs hph hc hV hE
    cases e with
    | bvar i =>
      simp only [Expr.instantiate1Lift] at hph
      split at hph
      · rename_i hik
        exact Or.inr ⟨i, rfl, hik, hph⟩
      · split at hph <;> simp [uPhApp?] at hph
    | const c' vs' =>
      simp only [Expr.instantiate1Lift, uPhApp?] at hph ⊢
      exact Or.inl hph
    | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.instantiate1Lift, uPhApp?] at hph
  | succ n _ =>
    intro e c vs hph hc hV hE
    cases e with
    | bvar i =>
      simp only [Expr.instantiate1Lift] at hph
      split at hph
      · rename_i hik
        exact Or.inr ⟨i, rfl, hik, hph⟩
      · split at hph <;> simp [uPhApp?] at hph
    | app f a =>
      cases hfa : uPhApp? b (.app f a) (n + 1) with
      | some p =>
        have h1 := uPhApp?_instantiate1Lift_of_some (v := V) (s := k) hfa
        rw [h1] at hph; cases hph; exact Or.inl rfl
      | none =>
        simp only [Expr.instantiate1Lift] at hph
        exfalso
        have hhead_none : uAppHole? (uNestCanonSub names us (n + 1)) b (n + 1) (.app f a) = none := by
          simp [uAppHole?, hfa]
        simp only [uReplaceApps, hhead_none, Option.getD_none, exprNoConstIn, Bool.and_eq_true] at hE
        have hlen_le : ∀ {x : Expr md},
            x.getAppArgs.length ≤ n →
            exprNoConstIn names (uReplaceApps (uNestCanonSub names us (n + 1)) b (n + 1) x) = true →
            ∀ {m : Nat}, m ≤ n →
            uPhApp? b (x.instantiate1Lift V k) m = some (c, vs) → False := by
          intro x
          induction x with
          | bvar i =>
            intro _ _ m hm hpx
            simp only [Expr.instantiate1Lift] at hpx
            split at hpx
            · rw [uPhApp?_liftLooseBVars] at hpx
              obtain ⟨hfnV, hlenV⟩ := uPhApp?_len hpx
              exact uReplaceApps_no_member_head_of_lt (by omega) hV c vs hc hfnV
            · split at hpx <;> (cases m <;> simp [uPhApp?] at hpx)
          | const c' vs' =>
            intro _ hx m _ hpx
            cases m with
            | zero =>
              simp only [Expr.instantiate1Lift, uPhApp?, Option.some.injEq, Prod.mk.injEq] at hpx
              rcases hpx with ⟨rfl, rfl⟩
              exact uReplaceApps_no_member_head_of_lt (by simp [Expr.getAppArgs]) hx c' vs' hc rfl
            | succ _ => simp [Expr.instantiate1Lift, uPhApp?] at hpx
          | app x1 x2 ih1 _ =>
            intro hlt hx m hm hpx
            have hph_x : uPhApp? b (.app x1 x2) (n + 1) = none := by
              cases hh : uPhApp? b (.app x1 x2) (n + 1) with
              | none => rfl
              | some p => exact absurd (uPhApp?_len hh).2 (by omega)
            have hhole_x : uAppHole? (uNestCanonSub names us (n + 1)) b (n + 1) (.app x1 x2) = none := by
              simp [uAppHole?, hph_x]
            simp only [uReplaceApps, hhole_x, Option.getD_none, exprNoConstIn, Bool.and_eq_true] at hx
            cases m with
            | zero => simp [Expr.instantiate1Lift, uPhApp?] at hpx
            | succ m' =>
              simp only [Expr.instantiate1Lift] at hpx
              cases h2 : x2.instantiate1Lift V k with
              | fvar j ty =>
                rw [h2] at hpx
                simp only [uPhApp?] at hpx
                split at hpx
                · simp only [Expr.getAppArgs, List.length_append, List.length_singleton] at hlt
                  exact ih1 (by omega) hx.1 (by omega) hpx
                · exact nomatch hpx
              | _ => rw [h2] at hpx; simp [uPhApp?] at hpx
          | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
            intro _ _ m _ hpx
            cases m <;> simp [Expr.instantiate1Lift, uPhApp?] at hpx
        cases ha2 : a.instantiate1Lift V k with
        | fvar j ty =>
          rw [ha2] at hph
          simp only [uPhApp?] at hph
          split at hph
          · obtain ⟨_, hlen_fi⟩ := uPhApp?_len hph
            have hle_inst : ∀ (x : Expr md), x.getAppArgs.length ≤ (x.instantiate1Lift V k).getAppArgs.length := by
              intro x
              induction x with
              | app x1 x2 ih1 _ =>
                simp only [Expr.instantiate1Lift, Expr.getAppArgs, List.length_append, List.length_singleton]
                omega
              | _ => simp [Expr.getAppArgs]
            exact hlen_le (by have := hle_inst f; omega) hE.1 (Nat.le_refl n) hph
          · exact nomatch hph
        | _ => rw [ha2] at hph; simp [uPhApp?] at hph
    | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.instantiate1Lift, uPhApp?] at hph

theorem uReplaceApps_instShift_of_noConstIn {md : Mode} {names : List (Key md)}
    {us : List Level} {b n : Nat} {V : Expr md}
    (hV : exprNoConstIn names (uReplaceApps (uNestCanonSub names us n) b n V) = true) :
    ∀ {B : Expr md} {k : Nat},
      exprNoConstIn names (uReplaceApps (uNestCanonSub names us n) b n B) = true →
      uReplaceApps (uNestCanonSub names us n) b n (B.instantiate1Lift V k) =
        (uReplaceApps (uNestCanonSub names us n) b n B).instantiate1Lift
          (uReplaceApps (uNestCanonSub names us n) b n V) k := by
  intro B
  induction B with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1Lift, uReplaceApps]
    split
    · exact uReplaceApps_liftLooseBVars V k 0
    · split <;> rfl
  | fvar _ _ | sort _ | lit _ => intro _ _; rfl
  | const c vs =>
    intro k _
    simp only [Expr.instantiate1Lift, uReplaceApps]
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.const c vs) with
    | none => rfl
    | some r =>
      unfold uAppHole? uNestCanonSub at hh
      cases hp : uPhApp? b (.const c vs) n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp, Option.bind_some] at hh
        split at hh
        · simp only [Option.map_eq_some_iff] at hh
          obtain ⟨m, _, rfl⟩ := hh; rfl
        · exact nomatch hh
  | app f a ihf iha =>
    intro k hE
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.app f a) with
    | some r =>
      have hh0 := hh
      unfold uAppHole? at hh
      cases hp : uPhApp? b (.app f a) n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp, Option.bind_some] at hh
        have hp' : uPhApp? b ((Expr.app f a).instantiate1Lift V k) n = some p :=
          uPhApp?_instantiate1Lift_of_some hp
        have hh' : uAppHole? (uNestCanonSub names us n) b n ((Expr.app f a).instantiate1Lift V k) = some r := by
          unfold uAppHole?; rw [hp', Option.bind_some]; exact hh
        have hL : uReplaceApps (uNestCanonSub names us n) b n ((Expr.app f a).instantiate1Lift V k) = r := by
          simp only [Expr.instantiate1Lift, uReplaceApps] at hh' ⊢
          rw [hh']; rfl
        have hR : uReplaceApps (uNestCanonSub names us n) b n (.app f a) = r := by
          simp only [uReplaceApps, hh0, Option.getD_some]
        rw [hL, hR]
        unfold uNestCanonSub at hh
        split at hh
        · simp only [Option.map_eq_some_iff] at hh
          obtain ⟨m, _, rfl⟩ := hh; rfl
        · exact nomatch hh
    | none =>
      have hE' := hE
      simp only [uReplaceApps, hh, Option.getD_none, exprNoConstIn, Bool.and_eq_true] at hE'
      have hh' : uAppHole? (uNestCanonSub names us n) b n ((Expr.app f a).instantiate1Lift V k) = none := by
        cases hq : uAppHole? (uNestCanonSub names us n) b n ((Expr.app f a).instantiate1Lift V k) with
        | none => rfl
        | some r =>
          exfalso
          unfold uAppHole? at hq
          cases hp' : uPhApp? b ((Expr.app f a).instantiate1Lift V k) n with
          | none => rw [hp'] at hq; exact nomatch hq
          | some p =>
            rw [hp', Option.bind_some] at hq
            unfold uNestCanonSub at hq
            split at hq
            · simp only [Option.map_eq_some_iff] at hq
              obtain ⟨m, hfi, _⟩ := hq
              have hmem : p.1 ∈ names := by
                have := List.findIdx?_eq_some_iff_getElem.mp hfi
                have hbeq := this.2.1
                simp only [beq_iff_eq] at hbeq
                exact hbeq ▸ List.getElem_mem this.1
              rcases uPhApp?_instantiate1Lift_none_of_noConstIn hp' hmem hV hE with h1 | ⟨_, h2, _⟩
              · unfold uAppHole? at hh
                rw [h1, Option.bind_some] at hh
                unfold uNestCanonSub at hh
                split at hh
                · simp [hfi] at hh
                · contradiction
              · cases h2
            · exact nomatch hq
      simp only [Expr.instantiate1Lift, uReplaceApps] at hh' ⊢
      rw [hh, hh']
      simp only [Option.getD_none, Expr.instantiate1Lift]
      rw [ihf hE'.1, iha hE'.2]
  | lam t bo _ iht ihb | forallE t bo _ iht ihb =>
    intro k hE
    simp only [uReplaceApps, exprNoConstIn, Bool.and_eq_true] at hE
    simp only [Expr.instantiate1Lift, uReplaceApps, iht hE.1, ihb hE.2]
  | letE t v bo _ iht ihv ihb =>
    intro k hE
    simp only [uReplaceApps, exprNoConstIn, Bool.and_eq_true] at hE
    simp only [Expr.instantiate1Lift, uReplaceApps, iht hE.1.1, ihv hE.1.2, ihb hE.2]
  | proj sn i e ihe =>
    intro k hE
    simp only [uReplaceApps, exprNoConstIn] at hE
    simp only [Expr.instantiate1Lift, uReplaceApps, ihe hE]


/-! ## Section 3: Helper Inversions (Scans, Parameter Lowering, Hole Abstraction, Flat Originals) -/

/-- `KernelModeled::has_any_bvar(e, depth, forb) = 0` certifies that `e` avoids every fvar `f ∈ forb`. -/
theorem has_any_bvar_zero_spec {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {E : KExpr} {xe : SourceValue F}
    (hd_lt : d < 144115188075855872) :
    ∀ {forb : List Nat} {xforb : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      (∀ f ∈ forb, f < d) →
      IxVM.Consistency.Bounded cs →
      Tm κ d Γ h 0 E xe →
      RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h forb xforb →
      ObsFn W "KernelModeled::has_any_bvar" [xe, .field (d : F), xforb] h (.field 0) h' cs →
      h' = h ∧ ∀ f ∈ forb, exprNoFvarIn f (f + 1) E = true := by
  intro forb
  induction forb with
  | nil =>
    intro xforb h h' cs _ _ _ hforb ev
    match Obs.«KernelModeled::has_any_bvar».obs ev with
    | .Nil _ _ hh' _ => exact ⟨hh', fun _ hf => nomatch hf⟩
    | .Cons_n1 _ _ _ _ _ _ ld .. | .Cons_other _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hforb ld).choose_spec.choose_spec.1 (by simp)
  | cons f rest ih =>
    intro xforb h h' cs hlt hbd hE hforb ev
    match Obs.«KernelModeled::has_any_bvar».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hforb ld) (by simp)
    | .Cons_n1 _ _ _ _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_other xf xrest v1 m1 cs1 vj xd1 cs2 ld op1 op2 ev_hb hne ev_rec hc =>
      subst hc
      obtain ⟨f', rest', hcons, hf_eq, hrest_rep⟩ := RepList.cons_of_load hforb ld
      injection hcons with hf' hrest'; subst hf' hrest'
      subst hf_eq
      have hf_lt : f < d := hlt f (.head _)
      have hd1_eq : xd1 = .field ((d - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hd1_eq
      have hvj_eq : vj = .field ((d - 1 - f : Nat) : F) := evalBinOp_sub_nat (by omega) op2
      subst hvj_eq
      have hbd1 : IxVM.Consistency.Bounded cs1 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
      obtain ⟨hm1, hbit, hno⟩ :=
        SubstAux.gall κ .expr_has_bvar_at _ _ _ _ _ ev_hb xe ((d - 1 - f : Nat) : F) rfl hbd1
      rcases hm1.symm with rfl
      rcases hbit with hv0 | hv1
      · have hno_f : Specs.Subst.NoIdx h (d - 1 - f) (d - 1 - f + 1) xe := by
          have hval : ZMod.val ((d - 1 - f : Nat) : F) = d - 1 - f :=
            ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : d - 1 - f < 144115188075855872) (by decide))
          have h0 := hno hv0 d Γ 0 E hE
          rwa [hval] at h0
        have hnf : exprNoFvarIn f (f + 1) E = true :=
          noIdx_implies_exprNoFvarIn (lo := f) (hi := f + 1) (k := 0) (by omega) (by omega) hE
            (by simpa [show d - (f + 1) = d - 1 - f by omega, show d - f = d - 1 - f + 1 by omega] using hno_f)
        obtain ⟨hh', htl⟩ := ih (fun x hx => hlt x (.tail _ hx)) hbd2 hE hrest_rep ev_rec
        exact ⟨hh', fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hnf
          · exact htl x hx⟩
      · exact absurd hv1 hne

/-- `KernelModeled::expr_has_hole_or_block(e, blocks, depth, np, hi) = 0` certifies that `e`
avoids active holes `[np, hi)`. -/
theorem expr_has_hole_or_block_zero_spec {κ : _root_.Address → KKey} {d np hi : Nat}
    {Γ : Nat → KExpr} {E : KExpr} {xe xblocks : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hnp : np ≤ hi) (hhi : hi ≤ d) (hd_lt : d < 144115188075855872)
    (hbd : IxVM.Consistency.Bounded cs)
    (hE : Tm κ d Γ h 0 E xe)
    (ev : ObsFn W "KernelModeled::expr_has_hole_or_block"
      [xe, xblocks, .field (d : F), .field (np : F), .field (hi : F)] h (.field 0) h' cs) :
    exprNoFvarIn np hi E = true := by
  match Obs.«KernelModeled::expr_has_hole_or_block».obs ev with
  | .n1 _ _ _ hr _ _ => exact nomatch hr
  | .other _ m1 _ cs2 vlo vhi ev_mb _ op_lo op_hi ev_hbr hc =>
    subst hc
    have hlo_eq : vlo = .field ((d - hi : Nat) : F) := evalBinOp_sub_nat (by omega) op_lo
    have hhi_eq : vhi = .field ((d - np : Nat) : F) := evalBinOp_sub_nat (by omega) op_hi
    subst hlo_eq hhi_eq
    have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
    have hE1 := hE.mono ev_mb.heap_extends
    obtain ⟨_, _, hno⟩ :=
      SubstAux.gall κ .has_bvar_in_range _ _ _ _ _ ev_hbr xe ((d - hi : Nat) : F) ((d - np : Nat) : F)
        rfl hbd2
    have hnoF := hno rfl d Γ 0 E hE1
    have hvl : ZMod.val ((d - hi : Nat) : F) = d - hi :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : d - hi < 144115188075855872) (by decide))
    have hvh : ZMod.val ((d - np : Nat) : F) = d - np :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : d - np < 144115188075855872) (by decide))
    rw [hvl, hvh] at hnoF
    exact noIdxF_implies_exprNoFvarIn hnp hhi
      (by have : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl; omega)
      hE1 (by simpa using hnoF)

/-- `KernelModeled::expr_clean_for_pos(e, blocks, depth, np, hi, forb) = 1` certifies that `e`
avoids active holes `[np, hi)` and every forbidden recursive field `f ∈ forb`. -/
theorem expr_clean_for_pos_one_spec {κ : _root_.Address → KKey} {d np hi : Nat}
    {Γ : Nat → KExpr} {E : KExpr} {forb : List Nat} {xe xblocks xforb : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hnp : np ≤ hi) (hhi : hi ≤ d) (hd_lt : d < 144115188075855872)
    (hforb_lt : ∀ f ∈ forb, f < d)
    (hbd : IxVM.Consistency.Bounded cs)
    (hE : Tm κ d Γ h 0 E xe)
    (hforb : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h forb xforb)
    (ev : ObsFn W "KernelModeled::expr_clean_for_pos"
      [xe, xblocks, .field (d : F), .field (np : F), .field (hi : F), xforb] h (.field 1) h' cs) :
    exprNoFvarIn np hi E = true ∧ ∀ f ∈ forb, exprNoFvarIn f (f + 1) E = true := by
  match Obs.«KernelModeled::expr_clean_for_pos».obs ev with
  | .other _ _ _ _ _ hr _ _ => exact nomatch hr
  | .n0_other _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
  | .n0_n0 m1 _ m2 cs2 vlo vhi yhab cs3 ev_mb op_lo op_hi ev_hbr ev_hab op_res hc =>
    subst hc
    have hlo_eq : vlo = .field ((d - hi : Nat) : F) := evalBinOp_sub_nat (by omega) op_lo
    have hhi_eq : vhi = .field ((d - np : Nat) : F) := evalBinOp_sub_nat (by omega) op_hi
    subst hlo_eq hhi_eq
    have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
    have hbd3 : IxVM.Consistency.Bounded cs3 := bounded_sub hbd (fun x hx => by simp [hx])
    have e1 := ev_mb.heap_extends
    have hE1 := hE.mono e1
    obtain ⟨hm2, _, hno⟩ :=
      SubstAux.gall κ .has_bvar_in_range _ _ _ _ _ ev_hbr xe ((d - hi : Nat) : F) ((d - np : Nat) : F)
        rfl hbd2
    rcases hm2.symm with rfl
    have hnoF := hno rfl d Γ 0 E hE1
    have hvl : ZMod.val ((d - hi : Nat) : F) = d - hi :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : d - hi < 144115188075855872) (by decide))
    have hvh : ZMod.val ((d - np : Nat) : F) = d - np :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : d - np < 144115188075855872) (by decide))
    rw [hvl, hvh] at hnoF
    have hno_holes : exprNoFvarIn np hi E = true :=
      noIdxF_implies_exprNoFvarIn hnp hhi
        (by have : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl; omega)
        hE1 (by simpa using hnoF)
    have hy0 : yhab = .field 0 := by
      cases yhab with
      | field yf =>
        simp only [evalBinOp, Except.ok.injEq, Value.field.injEq] at op_res
        congr 1; exact sub_eq_self.mp op_res
      | _ => simp [evalBinOp] at op_res
    subst hy0
    have hforb1 : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m1 forb xforb :=
      repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ h => h) e1 hforb
    obtain ⟨_, hno_forb⟩ := has_any_bvar_zero_spec hd_lt hforb_lt hbd3 hE1 hforb1 ev_hab
    exact ⟨hno_holes, hno_forb⟩

/-- `KernelModeled::args_all_clean(args, blocks, depth, np, hi, forb) = 1` certifies hole-freeness
and forbidden-field freeness for every argument in `As`. -/
theorem args_all_clean_one_spec {κ : _root_.Address → KKey} {d np hi : Nat}
    {Γ : Nat → KExpr} {forb : List Nat} {xblocks xforb : SourceValue F}
    (hnp : np ≤ hi) (hhi : hi ≤ d) (hd_lt : d < 144115188075855872)
    (hforb_lt : ∀ f ∈ forb, f < d) :
    ∀ {As : List KExpr} {xargs : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      IxVM.Consistency.Bounded cs →
      RepList kexprListEnum (fun h A p => Tm κ d Γ h 0 A p) h As xargs →
      RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h forb xforb →
      ObsFn W "KernelModeled::args_all_clean"
        [xargs, xblocks, .field (d : F), .field (np : F), .field (hi : F), xforb] h (.field 1) h' cs →
      ∀ A ∈ As, exprNoFvarIn np hi A = true ∧ ∀ f ∈ forb, exprNoFvarIn f (f + 1) A = true := by
  intro As
  induction As with
  | nil => intro _ _ _ _ _ _ _ _ A hA; exact nomatch hA
  | cons A rest ih =>
    intro xargs h h' cs hbd hAs hforb ev
    match Obs.«KernelModeled::args_all_clean».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hAs ld) (by simp)
    | .Cons_other _ _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_n1 xa xrest m1 cs1 cs2 ld ev_cl ev_rec hc =>
      subst hc
      obtain ⟨A', rest', hcons, hA_rep, hrest_rep⟩ := RepList.cons_of_load hAs ld
      injection hcons with hA' hrest'; subst hA' hrest'
      have hbd1 : IxVM.Consistency.Bounded cs1 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
      have hclean := expr_clean_for_pos_one_spec hnp hhi hd_lt hforb_lt hbd1 hA_rep hforb ev_cl
      have e1 := ev_cl.heap_extends
      have hrest_m1 : RepList kexprListEnum (fun h A p => Tm κ d Γ h 0 A p) m1 rest xrest :=
        repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 hrest_rep
      have hforb_m1 : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m1 forb xforb :=
        repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ h => h) e1 hforb
      have htl := ih hbd2 hrest_m1 hforb_m1 ev_rec
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX
      · exact hclean
      · exact htl X hX

/-- `KernelModeled::occ_params_lower(ds, shift)` lowers every term represented at `(d, 0)` to
opening depth `d - shift` (preserving its exact kernel image `A`). -/
theorem occ_params_lower_tm_spec {κ : _root_.Address → KKey} {d shift : Nat} {Γ : Nat → KExpr}
    (hshift : shift ≤ d) (hd_lt : d < 144115188075855872) :
    ∀ {As : List KExpr} {xds r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      IxVM.Consistency.Bounded cs →
      RepList kexprListEnum (fun h A p => Tm κ d Γ h 0 A p) h As xds →
      ObsFn W "KernelModeled::occ_params_lower" [xds, .field (shift : F)] h r h' cs →
      RepList kexprListEnum (fun h A p => Tm κ (d - shift) Γ h 0 A p) h' As r := by
  intro As
  induction As with
  | nil =>
    intro xds r h h' cs _ hAs ev
    match Obs.«KernelModeled::occ_params_lower».obs ev with
    | .Nil _ hr hh' _ =>
      subst hr hh'
      exact .nil (by simp)
    | .Cons _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hAs ld).choose_spec.choose_spec.1 (by simp)
  | cons A rest ih =>
    intro xds r h h' cs hbd hAs ev
    match Obs.«KernelModeled::occ_params_lower».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hAs ld) (by simp)
    | .Cons xx xrest v57 m1 cs1 v109 v110 m2 cs2 m3 cs3 ld ev_hbr heq0 hr hh' ev_low ev_rec hc =>
      subst hr hh' hc heq0
      obtain ⟨A', rest', hcons, hA_rep, hrest_rep⟩ := RepList.cons_of_load hAs ld
      injection hcons with hA' hrest'; subst hA' hrest'
      have hbd1 : IxVM.Consistency.Bounded cs1 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd3 : IxVM.Consistency.Bounded cs3 := bounded_sub hbd (fun x hx => by simp [hx])
      obtain ⟨hm1, _, hnoF⟩ :=
        SubstAux.gall κ .has_bvar_in_range _ _ _ _ _ ev_hbr xx (0 : F) (shift : F) rfl hbd1
      rcases hm1.symm with rfl
      have hsh_val : ZMod.val (shift : F) = shift :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : shift < 144115188075855872) (by decide))
      have hno : Specs.Subst.NoIdx h 0 shift xx := by
        have hf := hnoF rfl d Γ 0 A hA_rep
        rw [ZMod.val_zero, hsh_val] at hf
        exact SubstAux.noIdx_of_noIdxF_tm hA_rep
          (by have : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl; omega) hf
      have hlow : Tm κ (d - shift) Γ m2 0 A v109 := by
        have h0 := SubstAux.gall κ .expr_lower _ _ _ _ _ ev_low xx (shift : F) (0 : F) rfl hbd2
          0 shift (by rw [hsh_val, Nat.zero_add]) (Nat.le_refl 0) d Γ A hshift
          (by simpa [ZMod.val_zero] using hA_rep) (by simpa [ZMod.val_zero] using hno)
        simpa [ZMod.val_zero] using h0
      have e2 := ev_low.heap_extends
      have hrest_m2 : RepList kexprListEnum (fun h A p => Tm κ d Γ h 0 A p) m2 rest xrest :=
        repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e2 hrest_rep
      have htl := ih hbd3 hrest_m2 ev_rec
      have e3 := ev_rec.heap_extends
      have e_snoc : Heap.Extends m3 (m3 ++ [.construct kexprListEnum "Cons" [v109, v110]]) :=
        Heap.Extends.snoc _ _
      exact .cons (by simp) (hlow.mono (e3.trans e_snoc))
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e_snoc htl)

/-- `KernelModeled::level_list_equal(a, b) = 1` gives `LvEqList`. -/
theorem level_list_equal_one_spec :
    ∀ {us₁ us₂ : List KLevel} {xa xb : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      IxVM.Consistency.Bounded cs →
      RepKLevelList h us₁ xa →
      RepKLevelList h us₂ xb →
      ObsFn W "KernelModeled::level_list_equal" [xa, xb] h (.field 1) h' cs →
      LvEqList us₁ us₂ := by
  intro us₁
  induction us₁ with
  | nil =>
    intro us₂ xa xb h h' cs _ h1 h2 ev
    have h1' : RepList klevelListEnum RepKLevel h [] xa := by rwa [klevelListEnum_eq]
    have h2' : RepList klevelListEnum RepKLevel h us₂ xb := by rwa [klevelListEnum_eq]
    match Obs.«KernelModeled::level_list_equal».obs ev with
    | .Nil_Nil _ ldb _ _ _ =>
      have := RepList.nil_of_load h2' ldb
      subst this; exact fun _ => trivial
    | .Nil_other _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_Nil _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_Cons_other _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_Cons_n1 _ _ _ _ _ _ _ lda .. =>
      exact absurd (RepList.cons_of_load h1' lda).choose_spec.choose_spec.1 (by simp)
  | cons u₁ rest₁ ih =>
    intro us₂ xa xb h h' cs hbd h1 h2 ev
    have h1' : RepList klevelListEnum RepKLevel h (u₁ :: rest₁) xa := by rwa [klevelListEnum_eq]
    have h2' : RepList klevelListEnum RepKLevel h us₂ xb := by rwa [klevelListEnum_eq]
    match Obs.«KernelModeled::level_list_equal».obs ev with
    | .Nil_Nil lda .. | .Nil_other _ lda .. =>
      exact absurd (RepList.nil_of_load h1' lda) (by simp)
    | .Cons_Nil _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_Cons_other _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
    | .Cons_Cons_n1 xx xxr xy xyr m1 cs1 cs2 lda ldb ev_eq ev_rec hc =>
      subst hc
      obtain ⟨u₁', r₁', hc1, hu₁, hr₁⟩ := RepList.cons_of_load h1' lda
      injection hc1 with h1a h1b; subst h1a h1b
      obtain ⟨u₂, r₂, hc2, hu₂, hr₂⟩ := RepList.cons_of_load h2' ldb
      subst hc2
      have hbd1 : IxVM.Consistency.Bounded cs1 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
      obtain ⟨hr_eq, _⟩ := Levels.levelEqual_step ev_eq xx xy rfl hbd1 u₁ u₂ hu₁ hu₂
      have heq_hd : LvEq u₁ u₂ := by
        have ht : IxVM.Refinement.KernelLevels.levelEqual u₁ u₂ = true := by
          by_contra hf; simp [hf] at hr_eq
        exact IxVM.Refinement.KernelLevels.levelEqual_eq_true_sound ht
      have e1 := ev_eq.heap_extends
      rw [klevelListEnum_eq] at hr₁ hr₂
      have htl := ih hbd2
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hr₁)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hr₂) ev_rec
      intro φ
      exact ⟨heq_hd φ, htl φ⟩

/-- `KernelModeled::inst_former_params(t, sp)` instantiates the leading `∀`-binders of `E`
at `pArgs`, producing `uInstPisWith pArgs E = some res` and `Tm κ d Γ h' 0 res r`. -/
theorem inst_former_params_spec {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} :
    ∀ {pArgs : List KExpr} {E : KExpr} {xt xsp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      IxVM.Consistency.Bounded cs →
      Tm κ d Γ h 0 E xt →
      RepList kexprListEnum (fun h A p => Tm κ d Γ h 0 A p) h pArgs xsp →
      ObsFn W "KernelModeled::inst_former_params" [xt, xsp] h r h' cs →
      ∃ res, uInstPisWith pArgs E = some res ∧ Tm κ d Γ h' 0 res r := by
  intro pArgs
  induction pArgs with
  | nil =>
    intro E xt xsp r h h' cs _ hE hsp ev
    match Obs.«KernelModeled::inst_former_params».obs ev with
    | .Nil _ hr hh' _ => subst hr hh'; exact ⟨E, rfl, hE⟩
    | .Cons _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hsp ld).choose_spec.choose_spec.1 (by simp)
  | cons a rest ih =>
    intro E xt xsp r h h' cs hbd hE hsp ev
    match Obs.«KernelModeled::inst_former_params».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hsp ld) (by simp)
    | .Cons xv xrest _ xbody _ cs2 v1 m1 cs1 ld_sp ld_t ev_inst ev_rec hc =>
      subst hc
      obtain ⟨a', rest', hcons, ha_rep, hrest_rep⟩ := RepList.cons_of_load hsp ld_sp
      injection hcons with ha' hrest'; subst ha' hrest'
      obtain ⟨dom, body, ℓ, rfl, _, hbody, _⟩ := hE.forallE_of_load ld_t
      have hbd1 : IxVM.Consistency.Bounded cs1 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
      have hinst : Tm κ d Γ m1 0 (body.instantiate1 a 0) v1 := by
        have h0 := SubstAux.gall κ .expr_inst1 _ _ _ _ _ ev_inst xbody xv (0 : F) rfl hbd1
          d Γ body a (by simpa [ZMod.val_zero] using hbody) ha_rep
        simpa [ZMod.val_zero] using h0
      have e1 := ev_inst.heap_extends
      have hrest_m1 : RepList kexprListEnum (fun h A p => Tm κ d Γ h 0 A p) m1 rest xrest :=
        repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 hrest_rep
      obtain ⟨res, hu, hres⟩ := ih hbd2 hinst hrest_m1 ev_rec
      exact ⟨res, hu, hres⟩

/-- `KernelModeled::check_index_doms_no_holes(e, ni, blocks, np, base_hi, loc)` peels `ni`
leading `∀`-binders ending in `.sort sM`, checks every index domain avoids fvars `[np, base_hi)`,
and returns a `RepKLevel` representative `sRep` with `LvEq sM sRep`. -/
theorem check_index_doms_no_holes_spec {κ : _root_.Address → KKey} {np base_hi : Nat}
    {Γ : Nat → KExpr} {xblocks : SourceValue F}
    (hnp : np ≤ base_hi) (hhi_lt : base_hi < 144115188075855872) :
    ∀ (ni loc : Nat) {E : KExpr} {xe r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      ni + loc < 72057594037927936 →
      IxVM.Consistency.Bounded cs →
      Tm κ base_hi Γ h loc E xe →
      ObsFn W "KernelModeled::check_index_doms_no_holes"
        [xe, .field (ni : F), xblocks, .field (np : F), .field (base_hi : F), .field (loc : F)]
        h r h' cs →
      ∃ (ibs : List (KExpr × BinderMeta)) (sM sRep : KLevel),
        E.stripPis ni = some (ibs, .sort sM) ∧
        RepKLevel h' sRep r ∧ LvEq sM sRep ∧
        ∀ b ∈ ibs, exprNoFvarIn np base_hi b.1 = true := by
  intro ni
  induction ni with
  | zero =>
    intro loc E xe r h h' cs _ _ hE ev
    match Obs.«KernelModeled::check_index_doms_no_holes».obs ev with
    | .n0 xs _ ld hr hh' _ =>
      subst hr hh'
      obtain ⟨sM, rfl, sRep, hsRep, hev⟩ := hE.sort_of_load ld
      exact ⟨[], sM, sRep, rfl, hsRep, hev, fun _ hb => nomatch hb⟩
    | .other _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne .. => exact absurd rfl hne
  | succ ni ih =>
    intro loc E xe r h h' cs hlt hbd hE ev
    match Obs.«KernelModeled::check_index_doms_no_holes».obs ev with
    | .n0 _ h0 .. =>
      exfalso
      have := nat_eq_of_field_eq_bounded (a := ni + 1) (b := 0) (by omega) (by decide) (by simpa using h0)
      omega
    | .other xdom xbody _ vmb m1 _ vhbr m2 cs2 vhi_arg ydiff cs3 vni' vloc'
        _ ld ev_mb hmb0 op1 op2 ev_hbr hhbr0 op_ni op_loc ev_rec hc =>
      subst hc hmb0 hhbr0
      obtain ⟨dom, body, ℓ, rfl, hdom, hbody, _⟩ := hE.forallE_of_load ld
      have hydiff : ydiff = .field ((base_hi - np : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hydiff
      have hvhi : vhi_arg = .field ((loc + (base_hi - np) : Nat) : F) :=
        evalBinOp_add_nat loc (base_hi - np) op2
      subst hvhi
      have hvni : vni' = .field (ni : F) := by
        simpa using evalBinOp_sub_nat (a := ni + 1) (b := 1) (by omega) op_ni
      subst hvni
      have hvloc : vloc' = .field ((loc + 1 : Nat) : F) := evalBinOp_add_nat loc 1 op_loc
      subst hvloc
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hbd (fun x hx => by simp [hx])
      have hbd3 : IxVM.Consistency.Bounded cs3 := bounded_sub hbd (fun x hx => by simp [hx])
      have e1 := ev_mb.heap_extends
      have hdom1 := hdom.mono e1
      obtain ⟨hm2, _, hno⟩ :=
        SubstAux.gall κ .has_bvar_in_range _ _ _ _ _ ev_hbr xdom (loc : F) ((loc + (base_hi - np) : Nat) : F)
          rfl hbd2
      subst hm2
      have hnoF := hno rfl base_hi Γ loc dom hdom1
      have hv_loc : ZMod.val (loc : F) = loc :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : loc < 72057594037927936) (by decide))
      have hv_hi : ZMod.val ((loc + (base_hi - np) : Nat) : F) = loc + (base_hi - np) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : loc + (base_hi - np) < 288230376151711744) (by decide))
      rw [hv_loc, hv_hi] at hnoF
      have hdom_no : exprNoFvarIn np base_hi dom = true :=
        noIdxF_implies_exprNoFvarIn hnp (Nat.le_refl base_hi)
          (by have : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl; omega)
          hdom1 (by simpa [Nat.sub_self] using hnoF)
      obtain ⟨ibs, sM, sRep, hst, hsRep, hev, hno_tl⟩ :=
        ih (loc + 1) (by omega) hbd3 (hbody.mono e1) ev_rec
      refine ⟨(dom, bmeta ℓ) :: ibs, sM, sRep, by simp [Expr.stripPis, hst], hsRep, hev, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hdom_no
      · exact hno_tl b hb

private theorem tm_const_of_load_resolved {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {E : KExpr} {p x y : SourceValue F} (rep : Tm κ d Γ h k E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "Const" [x, y])) :
    ∃ a us, E = .const (κ (ixAddr a)) us ∧ Bytes.RepAddressRef addrTy h a x ∧
      LvListRep h us y ∧ Resolved (κ (ixAddr a)) := by
  cases rep with
  | const cell ra rls hus =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell hl
    injection hxs with hx hrest; injection hrest with hy
    subst hx hy; exact ⟨_, _, rfl, ra, ⟨_, rls, hus⟩, inferInstance⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _ | lam cell _ _ _
  | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ | litStr cell _ _ | proj cell _ =>
    have := (Core.load_cell cell hl).1; simp at this

/-- Auxiliary `match_ph_app` inversion: if `match_ph_app(e, blk, us, n_params, loc, rem) = (1, iidx)`
on a `Tm κ_src n_params Γ_ph h loc E_ph e` where `Γ_ph _ = .sort .zero` and `rem ≤ n_params`,
then `uPhApp? 0 E_ph rem = some (κ_src (iprjAddr (ixAddr bBlk) idx), vs)` with `idx < n_holes`. -/
theorem match_ph_app_one_spec {κ_src : _root_.Address → KKey} {bBlk : Bytes.Address}
    {n_params n_holes : Nat} {Γ_ph : Nat → KExpr} {xblk xus : SourceValue F}
    {us_rep : List KLevel} {cs_root : List (Call F)}
    (hΓ_ph : ∀ i, Γ_ph i = .sort .zero)
    (hnp_lt : n_params < 72057594037927936)
    (hget_ind : ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
        (a : Bytes.Address) (nl ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr bBlk →
          ixAddr a = iprjAddr (ixAddr bBlk) (ZMod.val i) ∧
          ZMod.val i < n_holes ∧ ZMod.val i < 72057594037927936)) :
    ∀ (rem loc : Nat) {E_ph : KExpr} {xe x_iidx : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      rem ≤ n_params → loc + n_params < 4611686018427387904 →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy h bBlk xblk →
      RepKLevelList h us_rep xus →
      Tm κ_src n_params Γ_ph h loc E_ph xe →
      ObsFn W "KernelModeled::match_ph_app"
        [xe, xblk, xus, .field (n_params : F), .field (loc : F), .field (rem : F)]
        h (.tuple [.field 1, x_iidx]) h' cs →
      ∃ (idx : Nat) (vs : List KLevel),
        x_iidx = .field (idx : F) ∧ idx < n_holes ∧ idx < 72057594037927936 ∧
        uPhApp? 0 E_ph rem = some (κ_src (iprjAddr (ixAddr bBlk) idx), vs) ∧
        LvEqList vs us_rep := by
  intro rem
  induction rem with
  | zero =>
    intro loc E_ph xe x_iidx h h' cs _ _ hsub hbBlk hus hE ev
    match Obs.«KernelModeled::match_ph_app».obs ev with
    | .n0_Const_Induct_n1 xca xlvls m1 pci cs1 _ _ _ _ _ _ xmblk xiidx m3 xaeq xlseq m2 _ _
        _ ld_e ev_ci ld_ci ev_aeq ev_lseq op_mul hr _ hc =>
      subst hc
      injection hr with hl; injection hl with _ hl; injection hl with hi_eq _; subst hi_eq
      obtain ⟨a, vs, rfl, ha, hlvls_rep, hres_a⟩ := tm_const_of_load_resolved hE ld_e
      obtain ⟨vs_heap, hvs_heap, hvs_eq⟩ := hlvls_rep
      obtain ⟨b, iv, hb, hidx_eq, hiprj⟩ :=
        hget_ind xca pci h m1 cs1 a _ _ _ _ _ _ _ _ (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
          ha hres_a ev_ci ld_ci
      subst hidx_eq
      have e1 := ev_ci.heap_extends
      obtain ⟨hba, _⟩ := Lib.address_eq_spec ev_aeq hb (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
      have hmul1 : b = bBlk ∧ xlseq = .field 1 := by
        by_cases hbeq : b = bBlk
        · simp only [hbeq, ↓reduceIte] at hba
          rw [hba] at op_mul
          cases xlseq with
          | field yf =>
            simp only [evalBinOp, one_mul, Except.ok.injEq, Value.field.injEq] at op_mul
            exact ⟨hbeq, by rw [op_mul]⟩
          | _ => simp [evalBinOp] at op_mul
        · simp only [hbeq, ↓reduceIte] at hba
          rw [hba] at op_mul
          cases xlseq <;> simp [evalBinOp] at op_mul
      rcases hmul1 with ⟨hb_eq, hls1⟩
      obtain ⟨ha_iprj, hidx_nh, hidx_lt⟩ := hiprj (by rw [hb_eq])
      have e12 := e1.trans ev_aeq.heap_extends
      rw [hls1] at ev_lseq
      obtain ⟨hvs_eq_us, _⟩ := level_list_struct_eq_one
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e12 hvs_heap)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e12 hus) ev_lseq
      subst hvs_eq_us
      exact ⟨ZMod.val iv, vs, by rw [ZMod.natCast_zmod_val], hidx_nh, hidx_lt,
        by simp [uPhApp?, ha_iprj], hvs_eq⟩
    | .n0_Const_Induct_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ =>
      injection hr with hl; injection hl with h01 _
      exact absurd (Value.field.inj h01) one_ne_zero
    | .n0_Const_other _ _ _ _ _ _ _ _ _ _ _ hr _ _ =>
      injection hr with hl; injection hl with h01 _
      exact absurd (Value.field.inj h01) one_ne_zero
    | .n0_other _ _ _ _ hr _ _ =>
      injection hr with hl; injection hl with h01 _
      exact absurd (Value.field.inj h01) one_ne_zero
    | .other_App_BVar_n1 _ _ _ _ _ _ _ _ _ _ hne ..
    | .other_App_BVar_other _ _ _ _ _ _ _ _ _ hne ..
    | .other_App_other _ _ _ hne .. | .other_other _ hne .. =>
      exact absurd rfl hne
  | succ rem ih =>
    intro loc E_ph xe x_iidx h h' cs hrem hlt hsub hbBlk hus hE ev
    match Obs.«KernelModeled::match_ph_app».obs ev with
    | .n0_Const_Induct_n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 ..
    | .n0_Const_Induct_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 ..
    | .n0_Const_other _ _ _ _ _ _ h0 .. | .n0_other _ h0 .. =>
      exfalso
      have := nat_eq_of_field_eq_bounded (a := rem + 1) (b := 0) (by omega) (by decide) (by simpa using h0)
      omega
    | .other_App_BVar_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ =>
      injection hr with hl; injection hl with h01 _
      exact absurd (Value.field.inj h01) one_ne_zero
    | .other_App_other _ _ _ _ _ _ _ hr _ _ =>
      injection hr with hl; injection hl with h01 _
      exact absurd (Value.field.inj h01) one_ne_zero
    | .other_other _ _ _ _ hr _ _ =>
      injection hr with hl; injection hl with h01 _
      exact absurd (Value.field.inj h01) one_ne_zero
    | .other_App_BVar_n1 xf xa xj m1 _ vdiff yexp ysub cs_rec vrem'
        _ ld_e ld_a op1 op2 op3 ev_iz op_rem ev_rec hc =>
      subst hc
      obtain ⟨Ef, Ea, rfl, hEf, hEa⟩ := hE.app_of_load ld_e
      obtain ⟨j, hxj, hj_lt, hEa_cases⟩ := hEa.bvar_of_load ld_a
      subst hxj
      have hysub : ysub = .field ((n_params - (rem + 1) : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hysub
      have hyexp : yexp = .field ((loc + (n_params - (rem + 1)) : Nat) : F) :=
        evalBinOp_add_nat loc (n_params - (rem + 1)) op2
      subst hyexp
      have hvrem : vrem' = .field (rem : F) := by
        simpa using evalBinOp_sub_nat (a := rem + 1) (b := 1) (by omega) op_rem
      subst hvrem
      have hvdiff : vdiff = .field (j - ((loc + (n_params - (rem + 1)) : Nat) : F)) := by
        simpa [evalBinOp] using op3.symm
      subst hvdiff
      obtain ⟨hiz, hm1⟩ := Lib.is_zero_spec ev_iz
      subst hm1
      have hj_eq_f : j = ((loc + (n_params - (rem + 1)) : Nat) : F) := by
        have hsub0 : j - ((loc + (n_params - (rem + 1)) : Nat) : F) = 0 := by
          by_contra hne
          have hne' : (Value.field (j - ((loc + (n_params - (rem + 1)) : Nat) : F)) : SourceValue F) ≠ Value.field 0 :=
            fun h => hne (Value.field.inj h)
          simp only [hne', ↓reduceIte] at hiz
          exact one_ne_zero (Value.field.inj hiz)
        exact sub_eq_zero.mp hsub0
      have hj_val : ZMod.val j = loc + (n_params - (rem + 1)) := by
        rw [hj_eq_f]
        exact ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : loc + (n_params - (rem + 1)) < 4611686018427387904) (by decide))
      have hEa_fv : Ea = .fvar rem (.sort .zero) := by
        rcases hEa_cases with ⟨hlt_loc, _⟩ | ⟨_, _, rfl⟩
        · omega
        · rw [hΓ_ph]
          congr 1; unfold fvIdx; omega
      subst hEa_fv
      obtain ⟨idx, vs, hi_eq, hidx_nh, hidx_lt, hph_f, hvs_eq⟩ :=
        ih loc (by omega) hlt (fun cl hcl => hsub cl (by simp [hcl])) hbBlk hus hEf ev_rec
      exact ⟨idx, vs, hi_eq, hidx_nh, hidx_lt, by simp [uPhApp?, hph_f], hvs_eq⟩

private theorem expr_mentions_block_split_app {xblocks vf va : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {addr : Nat}
    (hcell : loadValue h (.ptr (.enum kexprEnum) addr) = .ok (.construct kexprEnum "App" [vf, va]))
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [.ptr (.enum kexprEnum) addr, xblocks] h (.field 0) h' cs) :
    ∃ m1 cs1 cs2, (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vf, xblocks] h (.field 0) m1 cs1 ∧
      ObsFn W "KernelCheck::expr_mentions_block" [va, xblocks] m1 (.field 0) h' cs2 := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .App_other xf xa v1 m1 cs1 cs2 ld ev1 hne ev2 hc =>
    rw [hcell] at ld
    injection ld with h1; injection h1 with _ _ h1
    injection h1 with hxf h1; injection h1 with hxa _; subst hxf hxa hc
    rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      exact ⟨m1, cs1, cs2, fun cl h => by simp [h], fun cl h => by simp [h], ev1, ev2⟩
    · exact absurd hv1 hne
  | .App_n1 _ _ _ _ _ _ hr _ _ => exact nomatch hr
  | .BVar _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ _ ld ..
  | .Lam_n1 _ _ _ _ _ ld .. | .Lam_other _ _ _ _ _ _ _ ld ..
  | .Forall_n1 _ _ _ _ _ ld .. | .Forall_other _ _ _ _ _ _ _ ld ..
  | .Let_n1 _ _ _ _ _ ld .. | .Let_other_n1 _ _ _ _ _ _ _ _ ld ..
  | .Let_other_other _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ ld .. =>
    rw [hcell] at ld; simp at ld

private theorem expr_mentions_block_split_lam {xblocks vt vb bl : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {addr : Nat}
    (hcell : loadValue h (.ptr (.enum kexprEnum) addr) = .ok (.construct kexprEnum "Lam" [vt, vb, bl]))
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [.ptr (.enum kexprEnum) addr, xblocks] h (.field 0) h' cs) :
    ∃ m1 cs1 cs2, (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vt, xblocks] h (.field 0) m1 cs1 ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vb, xblocks] m1 (.field 0) h' cs2 := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .Lam_other xt xb _ v1 m1 cs1 cs2 ld ev1 hne ev2 hc =>
    rw [hcell] at ld
    injection ld with h1; injection h1 with _ _ h1
    injection h1 with hxt h1; injection h1 with hxb _; subst hxt hxb hc
    rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      exact ⟨m1, cs1, cs2, fun cl h => by simp [h], fun cl h => by simp [h], ev1, ev2⟩
    · exact absurd hv1 hne
  | .Lam_n1 _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
  | .BVar _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ _ ld ..
  | .App_n1 _ _ _ _ ld .. | .App_other _ _ _ _ _ _ ld ..
  | .Forall_n1 _ _ _ _ _ ld .. | .Forall_other _ _ _ _ _ _ _ ld ..
  | .Let_n1 _ _ _ _ _ ld .. | .Let_other_n1 _ _ _ _ _ _ _ _ ld ..
  | .Let_other_other _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ ld .. =>
    rw [hcell] at ld; simp at ld

private theorem expr_mentions_block_split_forall {xblocks vt vb bl : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {addr : Nat}
    (hcell : loadValue h (.ptr (.enum kexprEnum) addr) = .ok (.construct kexprEnum "Forall" [vt, vb, bl]))
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [.ptr (.enum kexprEnum) addr, xblocks] h (.field 0) h' cs) :
    ∃ m1 cs1 cs2, (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vt, xblocks] h (.field 0) m1 cs1 ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vb, xblocks] m1 (.field 0) h' cs2 := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .Forall_other xt xb _ v1 m1 cs1 cs2 ld ev1 hne ev2 hc =>
    rw [hcell] at ld
    injection ld with h1; injection h1 with _ _ h1
    injection h1 with hxt h1; injection h1 with hxb _; subst hxt hxb hc
    rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      exact ⟨m1, cs1, cs2, fun cl h => by simp [h], fun cl h => by simp [h], ev1, ev2⟩
    · exact absurd hv1 hne
  | .Forall_n1 _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
  | .BVar _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ _ ld ..
  | .App_n1 _ _ _ _ ld .. | .App_other _ _ _ _ _ _ ld ..
  | .Lam_n1 _ _ _ _ _ ld .. | .Lam_other _ _ _ _ _ _ _ ld ..
  | .Let_n1 _ _ _ _ _ ld .. | .Let_other_n1 _ _ _ _ _ _ _ _ ld ..
  | .Let_other_other _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ ld .. =>
    rw [hcell] at ld; simp at ld

private theorem expr_mentions_block_split_let {xblocks vt vv vb : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {addr : Nat}
    (hcell : loadValue h (.ptr (.enum kexprEnum) addr) = .ok (.construct kexprEnum "Let" [vt, vv, vb]))
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [.ptr (.enum kexprEnum) addr, xblocks] h (.field 0) h' cs) :
    ∃ m1 m2 cs1 cs2 cs3,
      (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧ (∀ cl ∈ cs3, cl ∈ cs) ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vt, xblocks] h (.field 0) m1 cs1 ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vv, xblocks] m1 (.field 0) m2 cs2 ∧
      ObsFn W "KernelCheck::expr_mentions_block" [vb, xblocks] m2 (.field 0) h' cs3 := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .Let_other_other xt xv xb v1 m1 cs1 v2 m2 cs2 cs3 ld ev1 hne1 ev2 hne2 ev3 hc =>
    rw [hcell] at ld
    injection ld with h1; injection h1 with _ _ h1
    injection h1 with hxt h1; injection h1 with hxv h1; injection h1 with hxb _
    subst hxt hxv hxb hc
    rcases expr_mentions_block_ret_bit ev1 with hv10 | hv11
    · rw [hv10] at ev1
      rcases expr_mentions_block_ret_bit ev2 with hv20 | hv21
      · rw [hv20] at ev2
        exact ⟨m1, m2, cs1, cs2, cs3, fun cl h => by simp [h], fun cl h => by simp [h],
          fun cl h => by simp [h], ev1, ev2, ev3⟩
      · exact absurd hv21 hne2
    · exact absurd hv11 hne1
  | .Let_n1 _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
  | .Let_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact nomatch hr
  | .BVar _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ _ ld ..
  | .App_n1 _ _ _ _ ld .. | .App_other _ _ _ _ _ _ ld ..
  | .Lam_n1 _ _ _ _ _ ld .. | .Lam_other _ _ _ _ _ _ _ ld ..
  | .Forall_n1 _ _ _ _ _ ld .. | .Forall_other _ _ _ _ _ _ _ ld ..
  | .Proj _ _ _ _ ld .. =>
    rw [hcell] at ld; simp at ld

private theorem expr_mentions_block_split_proj {xblocks xs xi xe1 : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {addr : Nat}
    (hcell : loadValue h (.ptr (.enum kexprEnum) addr) = .ok (.construct kexprEnum "Proj" [xs, xi, xe1]))
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [.ptr (.enum kexprEnum) addr, xblocks] h (.field 0) h' cs) :
    ∃ cs1, (∀ cl ∈ cs1, cl ∈ cs) ∧
      ObsFn W "KernelCheck::expr_mentions_block" [xe1, xblocks] h (.field 0) h' cs1 := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .Proj _ _ xe1' cs1 ld ev1 hc =>
    rw [hcell] at ld
    injection ld with h1; injection h1 with _ _ h1
    injection h1 with _ h1; injection h1 with _ h1; injection h1 with he1 _
    subst he1 hc
    exact ⟨cs1, fun cl h => by simp [h], ev1⟩
  | .BVar _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ _ ld ..
  | .App_n1 _ _ _ _ ld .. | .App_other _ _ _ _ _ _ ld ..
  | .Lam_n1 _ _ _ _ _ ld .. | .Lam_other _ _ _ _ _ _ _ ld ..
  | .Forall_n1 _ _ _ _ _ ld .. | .Forall_other _ _ _ _ _ _ _ ld ..
  | .Let_n1 _ _ _ _ _ ld .. | .Let_other_n1 _ _ _ _ _ _ _ _ ld ..
  | .Let_other_other _ _ _ _ _ _ _ _ _ _ ld .. =>
    rw [hcell] at ld; simp at ld

/-- Auxiliary `Tm`-existence inversion for `KernelModeled::abstract_ctor_holes` (used for the
dropped `T_e` / unused `V_e` children of `Tm.letE`, requiring no `ConstsAtLevels` assumption). -/
private theorem abstract_ctor_holes_tm_any
    {κ_src κ_dst : _root_.Address → KKey} {bBlk : Bytes.Address}
    {us_rep : List KLevel} {ds : List KExpr}
    {n_params n_holes base_hi : Nat} {Γ_ph Γ_dst : Nat → KExpr}
    {xblk xus xpArgs xblocks : SourceValue F} {is_root : F} {h : Heap F}
    {cs_root : List (Call F)}
    (hΓ_ph : ∀ i, Γ_ph i = .sort .zero)
    (hds_len : ds.length = n_params)
    (hroot_or_cont : (is_root = 1 ∧ base_hi = n_params) ∨ is_root ≠ 1)
    (hnp_lt : n_params < 72057594037927936) (hnh_lt : n_holes < 72057594037927936)
    (hbh_lt : base_hi + n_holes < 144115188075855872)
    (hget_ind : ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
        (a : Bytes.Address) (nl ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr bBlk →
          ixAddr a = iprjAddr (ixAddr bBlk) (ZMod.val i) ∧
          ZMod.val i < n_holes ∧ ZMod.val i < 72057594037927936))
    (hconst_transfer : ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F)
        (cs1 : List (Call F)),
      Heap.Extends h m1 →
      (∀ cl ∈ cs1, cl ∈ cs_root) →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, xblocks] m1 (.field 0) m2 cs1 →
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)))
    (hproj_any : ∀ (a : Bytes.Address),
      Resolved (κ_src (ixAddr a)) → ProjPermitted κ_src (ixAddr a) →
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)) ∧
      ProjPermitted κ_dst (ixAddr a)) :
    ∀ {loc : Nat} {E_ph : KExpr} {xe : SourceValue F},
      Tm κ_src n_params Γ_ph h loc E_ph xe →
      ∀ {h_in h' h_mb_in h_mb : Heap F} {r : SourceValue F} {cs cs_mb : List (Call F)},
      Heap.Extends h h_in →
      (∀ d, RomBound.HeapDescent h (.enum kexprEnum) xe d → loc + d < 2 ^ 39) →
      IxVM.Consistency.Bounded cs →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      (∀ cl ∈ cs_mb, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy h_in bBlk xblk →
      RepKLevelList h_in us_rep xus →
      (is_root ≠ 1 → RepList kexprListEnum (fun h A p => Tm κ_dst base_hi Γ_dst h 0 A p) h_in ds xpArgs) →
      ObsFn W "KernelModeled::abstract_ctor_holes"
        [xe, xblk, xus, .field (n_params : F), .field (n_holes : F), xpArgs,
          .field is_root, .field (loc : F)] h_in r h' cs →
      Heap.Extends h' h_mb_in →
      ObsFn W "KernelCheck::expr_mentions_block" [r, xblocks] h_mb_in (.field 0) h_mb cs_mb →
      ∃ E', Tm κ_dst (base_hi + n_holes) Γ_dst h' loc E' r := by
  intro loc E_ph xe hE
  induction hE with
  | @bvarLocal k addr i cell hs hi =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .BVar_n1 xj m1 _ ld ev_lt hr hh' _ =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji hr hh'
      obtain ⟨_, _, _, _, _, _, _, hm1⟩ := Lib.less_than_fields_spec ev_lt; rcases hm1.symm with rfl
      exact ⟨_, .bvarLocal cell' hs hi⟩
    | .BVar_other_n1 xj _ _ _ _ ld ev_lt hne ..
    | .BVar_other_other xj _ _ _ _ _ _ _ _ _ _ _ ld ev_lt hne .. =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji
      obtain ⟨a_lt, b_lt, ha_lt, hb_lt, _, _, hlt_res, _⟩ := Lib.less_than_fields_spec ev_lt
      rcases (Value.field.inj ha_lt).symm with rfl
      rcases (Value.field.inj hb_lt).symm with rfl
      have hk_val : ZMod.val (k : F) = k :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k < 2 ^ 39) (by decide))
      rw [hk_val] at hlt_res; simp [hi] at hlt_res; exact absurd hlt_res hne
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld ..
    | .Const_other _ _ _ _ _ _ ld .. | .App_n1 _ _ _ _ _ _ _ _ ld ..
    | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @bvarFree k addr i cell hs hk hd =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    have hk_val : ZMod.val (k : F) = k :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k < 2 ^ 39) (by decide))
    have hp_lt : fvIdx n_params k (ZMod.val i) < n_params := by unfold fvIdx; omega
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .BVar_n1 xj _ _ ld ev_lt .. =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji
      obtain ⟨a_lt, b_lt, ha_lt, hb_lt, _, _, hlt_res, _⟩ := Lib.less_than_fields_spec ev_lt
      rcases Value.field.inj ha_lt with rfl
      rcases Value.field.inj hb_lt with rfl
      rw [hk_val] at hlt_res
      have hnot : ¬ ZMod.val i < k := by omega
      simp [hnot] at hlt_res
    | .BVar_other_n1 xj _ m1 _ vj' ld ev_lt _ hrt hr hh' op_add _ =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji hr hh'
      obtain ⟨a_lt, _, ha_lt, _, ha_b, _, _, hm1⟩ := Lib.less_than_fields_spec ev_lt
      rcases hm1.symm with rfl; rcases Value.field.inj ha_lt with rfl
      have hrt1 : is_root = 1 := Value.field.inj hrt
      rcases hroot_or_cont with ⟨_, hbh_eq⟩ | hne
      · have hvj' : vj' = .field ((ZMod.val i + n_holes : Nat) : F) := by
          have hi_cast : (.field i : SourceValue F) = .field ((ZMod.val i : Nat) : F) := by
            simp [ZMod.natCast_zmod_val]
          rw [hi_cast] at op_add
          exact evalBinOp_add_nat (ZMod.val i) n_holes op_add
        subst hvj'
        have hval_j' : ZMod.val ((ZMod.val i + n_holes : Nat) : F) = ZMod.val i + n_holes :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : ZMod.val i + n_holes < 9223372036854775808) (by decide))
        exact ⟨_, .bvarFree (i := ((ZMod.val i + n_holes : Nat) : F)) (by simp [kexprEnum])
          (by rw [hval_j']; omega) (by rw [hval_j']; omega) (by rw [hval_j', hbh_eq]; omega)⟩
      · exact absurd hrt1 hne
    | .BVar_other_other xj _ m1 _ vidx xnp1 yjk cs_lift varg vsh m2 _ ld ev_lt _ hne_root
        op1 op2 op3 ev_lk op_add ev_lift hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji hc
      obtain ⟨_, b_lt, _, hb_lt, _, hb_b, _, hm1⟩ := Lib.less_than_fields_spec ev_lt
      rcases hm1.symm with rfl; rcases (Value.field.inj hb_lt).symm with rfl
      rw [hk_val] at hb_b
      have hne1 : is_root ≠ 1 := fun h1 => hne_root (by rw [h1])
      have hxnp1 : xnp1 = .field ((n_params - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hxnp1
      have hyjk : yjk = .field ((ZMod.val i - k : Nat) : F) := by
        have hi_cast : (.field i : SourceValue F) = .field ((ZMod.val i : Nat) : F) := by
          simp [ZMod.natCast_zmod_val]
        rw [hi_cast] at op2
        exact evalBinOp_sub_nat (by omega) op2
      subst hyjk
      have hvidx : vidx = .field ((fvIdx n_params k (ZMod.val i) : Nat) : F) := by
        unfold fvIdx; exact evalBinOp_sub_nat (by omega) op3
      subst hvidx
      have hvsh : vsh = .field ((k + n_holes : Nat) : F) := evalBinOp_add_nat k n_holes op_add
      subst hvsh
      rw [← Obs.Names.«Lists::lookup<&KernelTypes::KExprNode>».symbol] at ev_lk
      have hpArgs' := hpArgs hne1
      change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hpArgs'
      rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hpArgs'
      obtain ⟨⟨d_p, _, hd_rep⟩, hm2⟩ := Lib.Lists.lookup_spec ev_lk hpArgs'; rcases hm2.symm with rfl
      have hbd_lift : IxVM.Consistency.Bounded cs_lift := bounded_sub hbd (fun x hx => by simp [hx])
      have hv_sh : ZMod.val ((k + n_holes : Nat) : F) = k + n_holes :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k + n_holes < 4611686018427387904) (by decide))
      have hlift : Tm κ_dst (base_hi + n_holes) Γ_dst h' k d_p r := by
        have h0 := SubstAux.gall κ_dst .expr_lift _ _ _ _ _ ev_lift varg
          ((k + n_holes : Nat) : F) (0 : F) rfl hbd_lift (by rw [hv_sh]; omega)
          k n_holes (by rw [hv_sh]) base_hi Γ_dst d_p (by simpa [ZMod.val_zero] using hd_rep)
        simpa [ZMod.val_zero] using h0
      exact ⟨d_p, hlift⟩
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld ..
    | .Const_other _ _ _ _ _ _ ld .. | .App_n1 _ _ _ _ _ _ _ _ ld ..
    | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @sort k addr lp l u cell rl hu =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in _ _ _ _ _ _ _ ev _ _
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Srt _ _ hr hh' _ => subst hr hh'; exact ⟨_, .sort cell' (repKLevel_heapMono₂ hext_in rl) hu⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @litNat k addr lp limbs cell rl hc =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in _ _ _ _ _ _ _ ev _ _
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Lit _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨_, .litNat cell' (repList_heapMono₂ limbListEnum (fun _ _ _ _ _ r => r) hext_in rl) hc⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @litStr k addr bp bytes s cell rb hs =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in _ _ _ _ _ _ _ ev _ _
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Lit _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨_, .litStr cell' (Bytes.repByteStream_heapMono₂ byteListEnum hext_in rb) hs⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @const k addr ap lp a ls us res cell ra rls hus_c =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Const_n1 _ _ m1 cs_mp xiidx vbv yslot xnh1 _ ev_mp hr hh' op1 op2 op3 hc =>
      subst hr hh' hc
      have hself : Tm κ_src n_params Γ_ph h_in k (.const (κ_src (ixAddr a)) us) (.ptr (.enum kexprEnum) addr) :=
        (letI := res; Tm.const cell ra rls hus_c).mono hext_in
      obtain ⟨idx, _, hi_eq, hidx_nh, _, _, _⟩ :=
        match_ph_app_one_spec hΓ_ph hnp_lt hget_ind n_params k (Nat.le_refl _) (by omega)
          (fun cl hcl => hsub cl (by simp [hcl])) hbBlk hus hself ev_mp
      subst hi_eq
      have hxnh1 : xnh1 = .field ((n_holes - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hxnh1
      have hyslot : yslot = .field ((n_holes - 1 - idx : Nat) : F) := evalBinOp_sub_nat (by omega) op2
      subst hyslot
      have hvbv : vbv = .field ((k + (n_holes - 1 - idx) : Nat) : F) := evalBinOp_add_nat k (n_holes - 1 - idx) op3
      subst hvbv
      have hval_bv : ZMod.val ((k + (n_holes - 1 - idx) : Nat) : F) = k + (n_holes - 1 - idx) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k + (n_holes - 1 - idx) < 9223372036854775808) (by decide))
      exact ⟨_, .bvarFree (i := ((k + (n_holes - 1 - idx) : Nat) : F)) (by simp [kexprEnum])
        (by rw [hval_bv]; omega) (by rw [hval_bv]; omega) (by rw [hval_bv]; omega)⟩
    | .Const_other _ _ m1 _ _ _ _ ev_mp _ hr hh' _ =>
      subst hr hh'
      have e1 := hext_in.trans ev_mp.heap_extends
      have e_tot := e1.trans hext_mb
      obtain ⟨_, hres_dst⟩ :=
        hconst_transfer a ap lp (.ptr (.enum kexprEnum) addr) h_mb_in h_mb cs_mb e_tot hmb_sub
          (loadValue_enum_cell (e_tot.getElem?_eq cell)) (Bytes.repAddressRef_heapMono₂ addrTy e_tot ra)
          res ev_mb
      have : Resolved (κ_dst (ixAddr a)) := hres_dst
      exact ⟨_, Tm.const (e1.getElem?_eq cell)
        (Bytes.repAddressRef_heapMono₂ addrTy e1 ra)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 rls) hus_c⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .App_n1 _ _ _ _ _ _ _ _ ld ..
    | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @app k addr fp ap F_e A_e cell hf ha ihf iha =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .App_n1 _ _ m1 cs_mp xiidx vbv yslot xnh1 _ ev_mp hr hh' op1 op2 op3 hc =>
      subst hr hh' hc
      obtain ⟨idx, _, hi_eq, hidx_nh, _, _, _⟩ :=
        match_ph_app_one_spec hΓ_ph hnp_lt hget_ind n_params k (Nat.le_refl _) (by omega)
          (fun cl hcl => hsub cl (by simp [hcl])) hbBlk hus ((Tm.app cell hf ha).mono hext_in) ev_mp
      subst hi_eq
      have hxnh1 : xnh1 = .field ((n_holes - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hxnh1
      have hyslot : yslot = .field ((n_holes - 1 - idx : Nat) : F) := evalBinOp_sub_nat (by omega) op2
      subst hyslot
      have hvbv : vbv = .field ((k + (n_holes - 1 - idx) : Nat) : F) := evalBinOp_add_nat k (n_holes - 1 - idx) op3
      subst hvbv
      have hval_bv : ZMod.val ((k + (n_holes - 1 - idx) : Nat) : F) = k + (n_holes - 1 - idx) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k + (n_holes - 1 - idx) < 9223372036854775808) (by decide))
      exact ⟨_, .bvarFree (i := ((k + (n_holes - 1 - idx) : Nat) : F)) (by simp [kexprEnum])
        (by rw [hval_bv]; omega) (by rw [hval_bv]; omega) (by rw [hval_bv]; omega)⟩
    | .App_other xf xa m1 _ _ _ vf' va' m2 cs_f m3 cs_a ld ev_mp _ hr hh' ev_f ev_a hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxf h1; injection h1 with hxa _; subst hxf hxa hr hh' hc
      have hcell_mb : h_mb_in[m3.length]? = some (.construct kexprEnum "App" [vf', va']) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m3 _)
      obtain ⟨m_a1, cs_a1, cs_a2, hsub_a1, hsub_a2, ev_mbf, ev_mba⟩ :=
        expr_mentions_block_split_app (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_mp.heap_extends; have e2 := ev_f.heap_extends; have e3 := ev_a.heap_extends
      have esnoc : Heap.Extends m3 (m3 ++ [.construct kexprEnum "App" [vf', va']]) := Heap.Extends.snoc _ _
      have hdesc_f : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) fp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_a : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) ap d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨Ef', htm_f⟩ := ihf (hext_in.trans e1) hdesc_f (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        ev_f (e3.trans (esnoc.trans hext_mb)) ev_mbf
      obtain ⟨Ea', htm_a⟩ := iha (hext_in.trans (e1.trans e2)) hdesc_a (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy (e1.trans e2) hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e1.trans e2) hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) (e1.trans e2) (hpArgs hne))
        ev_a (esnoc.trans (hext_mb.trans ev_mbf.heap_extends)) ev_mba
      exact ⟨_, .app (by simp [kexprEnum]) (htm_f.mono (e3.trans esnoc)) (htm_a.mono esnoc)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @lam k addr tp bp lp T_e B_e ℓ cell ht hb rl iht ihb =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Lam xt xb xbl vt' vb' m1 cs_t m2 cs_b vk1 ld hr hh' ev_t op_add ev_b hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxb h1; injection h1 with hxbl _
      subst hxt hxb hxbl hr hh' hc
      have hvk1 : vk1 = .field ((k + 1 : Nat) : F) := evalBinOp_add_nat k 1 op_add; subst hvk1
      have hcell_mb : h_mb_in[m2.length]? = some (.construct kexprEnum "Lam" [vt', vb', lp]) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m2 _)
      obtain ⟨m_a1, cs_a1, cs_a2, hsub_a1, hsub_a2, ev_mbt, ev_mbb⟩ :=
        expr_mentions_block_split_lam (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_t.heap_extends; have e2 := ev_b.heap_extends
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "Lam" [vt', vb', lp]]) := Heap.Extends.snoc _ _
      have hdesc_t : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) tp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) bp d → (k + 1) + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨Et', htm_t⟩ := iht hext_in hdesc_t (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        hbBlk hus hpArgs ev_t (e2.trans (esnoc.trans hext_mb)) ev_mbt
      obtain ⟨Eb', htm_b⟩ := ihb (hext_in.trans e1) hdesc_b (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        ev_b (esnoc.trans (hext_mb.trans ev_mbt.heap_extends)) ev_mbb
      exact ⟨_, .lam (by simp [kexprEnum]) (htm_t.mono (e2.trans esnoc)) (htm_b.mono esnoc)
        (repKLevel_heapMono₂ (hext_in.trans (e1.trans (e2.trans esnoc))) rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @forallE k addr tp bp lp T_e B_e ℓ cell ht hb rl iht ihb =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Forall xt xb xbl vt' vb' m1 cs_t m2 cs_b vk1 ld hr hh' ev_t op_add ev_b hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxb h1; injection h1 with hxbl _
      subst hxt hxb hxbl hr hh' hc
      have hvk1 : vk1 = .field ((k + 1 : Nat) : F) := evalBinOp_add_nat k 1 op_add; subst hvk1
      have hcell_mb : h_mb_in[m2.length]? = some (.construct kexprEnum "Forall" [vt', vb', lp]) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m2 _)
      obtain ⟨m_a1, cs_a1, cs_a2, hsub_a1, hsub_a2, ev_mbt, ev_mbb⟩ :=
        expr_mentions_block_split_forall (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_t.heap_extends; have e2 := ev_b.heap_extends
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "Forall" [vt', vb', lp]]) := Heap.Extends.snoc _ _
      have hdesc_t : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) tp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) bp d → (k + 1) + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨Et', htm_t⟩ := iht hext_in hdesc_t (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        hbBlk hus hpArgs ev_t (e2.trans (esnoc.trans hext_mb)) ev_mbt
      obtain ⟨Eb', htm_b⟩ := ihb (hext_in.trans e1) hdesc_b (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        ev_b (esnoc.trans (hext_mb.trans ev_mbt.heap_extends)) ev_mbb
      exact ⟨_, .forallE (by simp [kexprEnum]) (htm_t.mono (e2.trans esnoc)) (htm_b.mono esnoc)
        (repKLevel_heapMono₂ (hext_in.trans (e1.trans (e2.trans esnoc))) rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @letE k addr tp vp bp T_e V_e B_e cell ht hv hb iht ihv ihb =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Let xt xv xb vt' vv' vb' m1 cs_t m2 cs_v m3 cs_b vk1 ld hr hh' ev_t ev_v op_add ev_b hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxv h1; injection h1 with hxb _
      subst hxt hxv hxb hr hh' hc
      have hvk1 : vk1 = .field ((k + 1 : Nat) : F) := evalBinOp_add_nat k 1 op_add; subst hvk1
      have hcell_mb : h_mb_in[m3.length]? = some (.construct kexprEnum "Let" [vt', vv', vb']) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m3 _)
      obtain ⟨m_a1, m_a2, cs_a1, cs_a2, cs_a3, hsub1, hsub2, hsub3, ev_mbt, ev_mbv, ev_mbb⟩ :=
        expr_mentions_block_split_let (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_t.heap_extends; have e2 := ev_v.heap_extends; have e3 := ev_b.heap_extends
      have esnoc : Heap.Extends m3 (m3 ++ [.construct kexprEnum "Let" [vt', vv', vb']]) := Heap.Extends.snoc _ _
      have hdesc_t : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) tp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_v : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) vp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) bp d → (k + 1) + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨Et', htm_t⟩ := iht hext_in hdesc_t (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub1 cl h))
        hbBlk hus hpArgs ev_t (e2.trans (e3.trans (esnoc.trans hext_mb))) ev_mbt
      obtain ⟨Ev', htm_v⟩ := ihv (hext_in.trans e1) hdesc_v (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        ev_v (e3.trans (esnoc.trans (hext_mb.trans ev_mbt.heap_extends))) ev_mbv
      obtain ⟨Eb', htm_b⟩ := ihb (hext_in.trans (e1.trans e2)) hdesc_b
        (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub3 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy (e1.trans e2) hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e1.trans e2) hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) (e1.trans e2) (hpArgs hne))
        ev_b (esnoc.trans (hext_mb.trans (ev_mbt.heap_extends.trans ev_mbv.heap_extends))) ev_mbb
      exact ⟨_, .letE (by simp [kexprEnum]) (htm_t.mono (e2.trans (e3.trans esnoc)))
        (htm_v.mono (e3.trans esnoc)) (htm_b.mono esnoc)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @proj k addr ap ep a i E1 res perm cell ra re ihe =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Proj xs xi xe1 ve1' m1 cs1 ld hr hh' ev_e1 hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxs h1; injection h1 with hxi h1; injection h1 with hxe1 _
      subst hxs hxi hxe1 hr hh' hc
      obtain ⟨_, hres_dst, hperm_dst⟩ := hproj_any a res perm
      have hcell_mb : h_mb_in[m1.length]? = some (.construct kexprEnum "Proj" [ap, .field i, ve1']) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m1 _)
      obtain ⟨cs_a1, hsub_a1, ev_mbe1⟩ :=
        expr_mentions_block_split_proj (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_e1.heap_extends
      have esnoc : Heap.Extends m1 (m1 ++ [.construct kexprEnum "Proj" [ap, .field i, ve1']]) := Heap.Extends.snoc _ _
      have hdesc_e1 : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) ep d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨Ee', htm_e1⟩ := ihe hext_in hdesc_e1 (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        hbBlk hus hpArgs ev_e1 (esnoc.trans hext_mb) ev_mbe1
      have : Resolved (κ_dst (ixAddr a)) := hres_dst
      have : ProjPermitted κ_dst (ixAddr a) := hperm_dst
      exact ⟨_, Tm.proj (i := i) (by simp [kexprEnum])
        (Bytes.repAddressRef_heapMono₂ addrTy (hext_in.trans (e1.trans esnoc)) ra) (htm_e1.mono esnoc)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld

private theorem abstract_ctor_holes_spec_aux
    {κ_src κ_dst : _root_.Address → KKey} {bBlk : Bytes.Address}
    {grpNames : List KKey} {us_k us_rep : List KLevel} {ds holes : List KExpr}
    {n_params n_holes base_hi : Nat} {Γ_ph Γ_dst : Nat → KExpr}
    {xblk xus xpArgs xblocks : SourceValue F} {is_root : F} {h : Heap F}
    {cs_root : List (Call F)}
    (hΓ_ph : ∀ i, Γ_ph i = .sort .zero)
    (hgrp_len : grpNames.length = n_holes)
    (hgrp_get : ∀ i < n_holes, grpNames[i]? = some (κ_src (iprjAddr (ixAddr bBlk) i)))
    (hgrp_nodup : grpNames.Nodup)
    (hds_len : ds.length = n_params)
    (hholes_len : holes.length = n_holes)
    (hds_lbb : ∀ d ∈ ds, d.looseBVarsBounded 0 = true)
    (hholes_eq : ∀ m < n_holes, holes[m]? = some (.fvar (base_hi + m) (Γ_dst (base_hi + m))))
    (hroot_or_cont :
      (is_root = 1 ∧ base_hi = n_params ∧
        ∀ p < n_params, ds[p]? = some (.fvar p (Γ_dst p))) ∨
      is_root ≠ 1)
    (hnp_lt : n_params < 72057594037927936) (hnh_lt : n_holes < 72057594037927936)
    (hbh_lt : base_hi + n_holes < 144115188075855872)
    (hget_ind : ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
        (a : Bytes.Address) (nl ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr bBlk →
          ixAddr a = iprjAddr (ixAddr bBlk) (ZMod.val i) ∧
          ZMod.val i < n_holes ∧ ZMod.val i < 72057594037927936))
    (hconst_transfer : ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F)
        (cs1 : List (Call F)),
      Heap.Extends h m1 →
      (∀ cl ∈ cs1, cl ∈ cs_root) →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, xblocks] m1 (.field 0) m2 cs1 →
      grpNames.contains (κ_src (ixAddr a)) = false ∧
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)))
    (hproj_any : ∀ (a : Bytes.Address),
      Resolved (κ_src (ixAddr a)) → ProjPermitted κ_src (ixAddr a) →
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)) ∧
      ProjPermitted κ_dst (ixAddr a)) :
    ∀ {loc : Nat} {E_ph : KExpr} {xe : SourceValue F},
      Tm κ_src n_params Γ_ph h loc E_ph xe →
      ∀ {h_in h' h_mb_in h_mb : Heap F} {r : SourceValue F} {cs cs_mb : List (Call F)},
      Heap.Extends h h_in →
      (∀ d, RomBound.HeapDescent h (.enum kexprEnum) xe d → loc + d < 2 ^ 39) →
      IxVM.Consistency.Bounded cs →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      (∀ cl ∈ cs_mb, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy h_in bBlk xblk →
      RepKLevelList h_in us_rep xus →
      (is_root ≠ 1 → RepList kexprListEnum (fun h A p => Tm κ_dst base_hi Γ_dst h 0 A p) h_in ds xpArgs) →
      ConstsAtLevels grpNames us_k E_ph →
      ObsFn W "KernelModeled::abstract_ctor_holes"
        [xe, xblk, xus, .field (n_params : F), .field (n_holes : F), xpArgs,
          .field is_root, .field (loc : F)] h_in r h' cs →
      Heap.Extends h' h_mb_in →
      ObsFn W "KernelCheck::expr_mentions_block" [r, xblocks] h_mb_in (.field 0) h_mb cs_mb →
      exprNoConstIn grpNames (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params E_ph) = true ∧
      Tm κ_dst (base_hi + n_holes) Γ_dst h' loc
        (uReplaceFVars (uNestKeyMap ds holes)
          (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params E_ph)) r := by
  have hrc_any : (is_root = 1 ∧ base_hi = n_params) ∨ is_root ≠ 1 :=
    hroot_or_cont.imp (fun h => ⟨h.1, h.2.1⟩) id
  have hct_any : ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F)
      (cs1 : List (Call F)), Heap.Extends h m1 → (∀ cl ∈ cs1, cl ∈ cs_root) →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca → Resolved (κ_src (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, xblocks] m1 (.field 0) m2 cs1 →
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)) :=
    fun a ca xlvls xnode m1 m2 cs1 he h1 h2 h3 h4 h5 =>
      let ⟨_, h6, h7⟩ := hconst_transfer a ca xlvls xnode m1 m2 cs1 he h1 h2 h3 h4 h5; ⟨h6, h7⟩
  have hkey_lbb : ∀ i v, uNestKeyMap ds holes i = some v → v.looseBVarsBounded 0 = true := by
    intro i v hv
    unfold uNestKeyMap at hv
    split at hv
    · exact hds_lbb v (List.mem_of_getElem? hv)
    · have hi_lt : i - ds.length < n_holes := by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega
      rw [hholes_eq (i - ds.length) hi_lt] at hv
      cases hv; rfl
  have hsub_at : ∀ (idx : Nat), idx < n_holes →
      uNestCanonSub grpNames us_k n_params (κ_src (iprjAddr (ixAddr bBlk) idx)) us_k =
        some (.fvar (n_params + idx) (.sort .zero)) := by
    intro idx hidx
    unfold uNestCanonSub
    simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff]
    refine ⟨idx, ?_, rfl⟩
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by omega, ?_, ?_⟩
    · have hg := hgrp_get idx hidx
      rw [List.getElem?_eq_getElem (by omega)] at hg
      injection hg with hge; simp [hge]
    · intro j hj
      by_contra htrue
      have hbeq : grpNames[j] = κ_src (iprjAddr (ixAddr bBlk) idx) := by
        simpa [beq_iff_eq] using htrue
      have hgi := hgrp_get idx hidx
      have hgj := hgrp_get j (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at hgi hgj
      injection hgi with hgie; injection hgj with hgje
      have hnd := (List.nodup_iff_injective_getElem.mp hgrp_nodup)
        (a₁ := ⟨j, by omega⟩) (a₂ := ⟨idx, by omega⟩) (by dsimp; rw [hbeq, ← hgie])
      simp at hnd; omega
  have hkey_hole : ∀ (idx : Nat), idx < n_holes →
      uReplaceFVars (uNestKeyMap ds holes) (.fvar (n_params + idx) (.sort .zero)) =
        .fvar (base_hi + idx) (Γ_dst (base_hi + idx)) := by
    intro idx hidx
    simp only [uReplaceFVars, uNestKeyMap, hds_len]
    have hnot : ¬ (n_params + idx < n_params) := by omega
    have hsub : n_params + idx - n_params = idx := by omega
    simp [hnot, hsub, hholes_eq idx hidx]
  intro loc E_ph xe hE
  induction hE with
  | @bvarLocal k addr i cell hs hi =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .BVar_n1 xj m1 _ ld ev_lt hr hh' _ =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji hr hh'
      obtain ⟨_, _, _, _, _, _, _, hm1⟩ := Lib.less_than_fields_spec ev_lt; rcases hm1.symm with rfl
      exact ⟨rfl, .bvarLocal cell' hs hi⟩
    | .BVar_other_n1 xj _ _ _ _ ld ev_lt hne ..
    | .BVar_other_other xj _ _ _ _ _ _ _ _ _ _ _ ld ev_lt hne .. =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji
      obtain ⟨a_lt, b_lt, ha_lt, hb_lt, _, _, hlt_res, _⟩ := Lib.less_than_fields_spec ev_lt
      rcases (Value.field.inj ha_lt).symm with rfl
      rcases (Value.field.inj hb_lt).symm with rfl
      have hk_val : ZMod.val (k : F) = k :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k < 2 ^ 39) (by decide))
      rw [hk_val] at hlt_res; simp [hi] at hlt_res; exact absurd hlt_res hne
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld ..
    | .Const_other _ _ _ _ _ _ ld .. | .App_n1 _ _ _ _ _ _ _ _ ld ..
    | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @bvarFree k addr i cell hs hk hd =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    have hk_val : ZMod.val (k : F) = k :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k < 2 ^ 39) (by decide))
    have hp_lt : fvIdx n_params k (ZMod.val i) < n_params := by unfold fvIdx; omega
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .BVar_n1 xj _ _ ld ev_lt .. =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji
      obtain ⟨a_lt, b_lt, ha_lt, hb_lt, _, _, hlt_res, _⟩ := Lib.less_than_fields_spec ev_lt
      rcases Value.field.inj ha_lt with rfl
      rcases Value.field.inj hb_lt with rfl
      rw [hk_val] at hlt_res
      have hnot : ¬ ZMod.val i < k := by omega
      simp [hnot] at hlt_res
    | .BVar_other_n1 xj _ m1 _ vj' ld ev_lt _ hrt hr hh' op_add _ =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji hr hh'
      obtain ⟨a_lt, _, ha_lt, _, ha_b, _, _, hm1⟩ := Lib.less_than_fields_spec ev_lt
      rcases hm1.symm with rfl; rcases Value.field.inj ha_lt with rfl
      have hrt1 : is_root = 1 := Value.field.inj hrt
      rcases hroot_or_cont with ⟨_, hbh_eq, hds_root⟩ | hne
      · have hvj' : vj' = .field ((ZMod.val i + n_holes : Nat) : F) := by
          have hi_cast : (.field i : SourceValue F) = .field ((ZMod.val i : Nat) : F) := by
            simp [ZMod.natCast_zmod_val]
          rw [hi_cast] at op_add
          exact evalBinOp_add_nat (ZMod.val i) n_holes op_add
        subst hvj'
        have hval_j' : ZMod.val ((ZMod.val i + n_holes : Nat) : F) = ZMod.val i + n_holes :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : ZMod.val i + n_holes < 9223372036854775808) (by decide))
        refine ⟨rfl, ?_⟩
        simp only [uReplaceApps, uReplaceFVars, uNestKeyMap, hds_len, hp_lt, ↓reduceIte,
          hds_root _ hp_lt, Option.getD_some]
        have hfv_eq : fvIdx (base_hi + n_holes) k (ZMod.val ((ZMod.val i + n_holes : Nat) : F)) =
            fvIdx n_params k (ZMod.val i) := by
          rw [hval_j', hbh_eq]; unfold fvIdx; omega
        rw [← hfv_eq]
        exact .bvarFree (i := ((ZMod.val i + n_holes : Nat) : F)) (by simp [kexprEnum])
          (by rw [hval_j']; omega) (by rw [hval_j']; omega) (by rw [hval_j', hbh_eq]; omega)
      · exact absurd hrt1 hne
    | .BVar_other_other xj _ m1 _ vidx xnp1 yjk cs_lift varg vsh m2 _ ld ev_lt _ hne_root
        op1 op2 op3 ev_lk op_add ev_lift hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1; injection h1 with hji _; subst hji hc
      obtain ⟨_, b_lt, _, hb_lt, _, hb_b, _, hm1⟩ := Lib.less_than_fields_spec ev_lt
      rcases hm1.symm with rfl; rcases (Value.field.inj hb_lt).symm with rfl
      rw [hk_val] at hb_b
      have hne1 : is_root ≠ 1 := fun h1 => hne_root (by rw [h1])
      have hxnp1 : xnp1 = .field ((n_params - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hxnp1
      have hyjk : yjk = .field ((ZMod.val i - k : Nat) : F) := by
        have hi_cast : (.field i : SourceValue F) = .field ((ZMod.val i : Nat) : F) := by
          simp [ZMod.natCast_zmod_val]
        rw [hi_cast] at op2
        exact evalBinOp_sub_nat (by omega) op2
      subst hyjk
      have hvidx : vidx = .field ((fvIdx n_params k (ZMod.val i) : Nat) : F) := by
        unfold fvIdx; exact evalBinOp_sub_nat (by omega) op3
      subst hvidx
      have hvsh : vsh = .field ((k + n_holes : Nat) : F) := evalBinOp_add_nat k n_holes op_add
      subst hvsh
      rw [← Obs.Names.«Lists::lookup<&KernelTypes::KExprNode>».symbol] at ev_lk
      have hpArgs' := hpArgs hne1
      change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hpArgs'
      rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hpArgs'
      obtain ⟨⟨d_p, hd_get, hd_rep⟩, hm2⟩ := Lib.Lists.lookup_spec ev_lk hpArgs'; rcases hm2.symm with rfl
      have hv_fv : ZMod.val ((fvIdx n_params k (ZMod.val i) : Nat) : F) = fvIdx n_params k (ZMod.val i) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : fvIdx n_params k (ZMod.val i) < 72057594037927936) (by decide))
      rw [hv_fv] at hd_get
      have hbd_lift : IxVM.Consistency.Bounded cs_lift := bounded_sub hbd (fun x hx => by simp [hx])
      have hv_sh : ZMod.val ((k + n_holes : Nat) : F) = k + n_holes :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k + n_holes < 4611686018427387904) (by decide))
      have hlift : Tm κ_dst (base_hi + n_holes) Γ_dst h' k d_p r := by
        have h0 := SubstAux.gall κ_dst .expr_lift _ _ _ _ _ ev_lift varg
          ((k + n_holes : Nat) : F) (0 : F) rfl hbd_lift (by rw [hv_sh]; omega)
          k n_holes (by rw [hv_sh]) base_hi Γ_dst d_p (by simpa [ZMod.val_zero] using hd_rep)
        simpa [ZMod.val_zero] using h0
      refine ⟨rfl, ?_⟩
      simp only [uReplaceApps, uReplaceFVars, uNestKeyMap, hds_len, hp_lt, ↓reduceIte,
        hd_get, Option.getD_some]
      exact hlift
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld ..
    | .Const_other _ _ _ _ _ _ ld .. | .App_n1 _ _ _ _ _ _ _ _ ld ..
    | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @sort k addr lp l u cell rl hu =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in _ _ _ _ _ _ _ _ ev _ _
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Srt _ _ hr hh' _ => subst hr hh'; exact ⟨rfl, .sort cell' (repKLevel_heapMono₂ hext_in rl) hu⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @litNat k addr lp limbs cell rl hc =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in _ _ _ _ _ _ _ _ ev _ _
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Lit _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨rfl, .litNat cell' (repList_heapMono₂ limbListEnum (fun _ _ _ _ _ r => r) hext_in rl) hc⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @litStr k addr bp bytes s cell rb hs =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in _ _ _ _ _ _ _ _ ev _ _
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Lit _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨rfl, .litStr cell' (Bytes.repByteStream_heapMono₂ byteListEnum hext_in rb) hs⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @const k addr ap lp a ls us res cell ra rls hus_c =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Const_n1 _ _ m1 cs_mp xiidx vbv yslot xnh1 _ ev_mp hr hh' op1 op2 op3 hc =>
      subst hr hh' hc
      have hself : Tm κ_src n_params Γ_ph h_in k (.const (κ_src (ixAddr a)) us) (.ptr (.enum kexprEnum) addr) :=
        (letI := res; Tm.const cell ra rls hus_c).mono hext_in
      obtain ⟨idx, vs, hi_eq, hidx_nh, _, hph, _⟩ :=
        match_ph_app_one_spec hΓ_ph hnp_lt hget_ind n_params k (Nat.le_refl _) (by omega)
          (fun cl hcl => hsub cl (by simp [hcl])) hbBlk hus hself ev_mp
      subst hi_eq
      cases n_params with
      | succ _ => simp [uPhApp?] at hph
      | zero =>
        simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hph
        rcases hph with ⟨hkey_eq, rfl⟩
        have hmem_c : κ_src (ixAddr a) ∈ grpNames := by
          rw [hkey_eq]; exact List.mem_of_getElem? (hgrp_get idx hidx_nh)
        have hus_eq : us = us_k := hcal hmem_c
        subst hus_eq
        have hhole_hit : uAppHole? (uNestCanonSub grpNames us 0) 0 0 (.const (κ_src (ixAddr a)) us) =
            some (.fvar (0 + idx) (.sort .zero)) := by
          unfold uAppHole?
          simp only [uPhApp?, Option.bind_some, hkey_eq]
          exact hsub_at idx hidx_nh
        have hxnh1 : xnh1 = .field ((n_holes - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
        subst hxnh1
        have hyslot : yslot = .field ((n_holes - 1 - idx : Nat) : F) := evalBinOp_sub_nat (by omega) op2
        subst hyslot
        have hvbv : vbv = .field ((k + (n_holes - 1 - idx) : Nat) : F) := evalBinOp_add_nat k (n_holes - 1 - idx) op3
        subst hvbv
        have hval_bv : ZMod.val ((k + (n_holes - 1 - idx) : Nat) : F) = k + (n_holes - 1 - idx) :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k + (n_holes - 1 - idx) < 9223372036854775808) (by decide))
        simp only [uReplaceApps, hhole_hit, Option.getD_some]
        refine ⟨rfl, ?_⟩
        rw [hkey_hole idx hidx_nh]
        have hfv : fvIdx (base_hi + n_holes) k (ZMod.val ((k + (n_holes - 1 - idx) : Nat) : F)) =
            base_hi + idx := by
          rw [hval_bv]; unfold fvIdx; omega
        rw [← hfv]
        exact .bvarFree (i := ((k + (n_holes - 1 - idx) : Nat) : F)) (by simp [kexprEnum])
          (by rw [hval_bv]; omega) (by rw [hval_bv]; omega) (by rw [hval_bv]; omega)
    | .Const_other _ _ m1 _ _ _ _ ev_mp _ hr hh' _ =>
      subst hr hh'
      have e1 := hext_in.trans ev_mp.heap_extends
      have e_tot := e1.trans hext_mb
      obtain ⟨hnot_mem, hkd_eq, hres_dst⟩ :=
        hconst_transfer a ap lp (.ptr (.enum kexprEnum) addr) h_mb_in h_mb cs_mb e_tot hmb_sub
          (loadValue_enum_cell (e_tot.getElem?_eq cell)) (Bytes.repAddressRef_heapMono₂ addrTy e_tot ra)
          res ev_mb
      have hhole_none : uAppHole? (uNestCanonSub grpNames us_k n_params) 0 n_params
          (.const (κ_src (ixAddr a)) us) = none := by
        cases n_params with
        | succ _ => simp [uAppHole?, uPhApp?]
        | zero =>
          unfold uAppHole? uNestCanonSub
          simp only [uPhApp?, Option.bind_some]
          split
          · cases hfi : grpNames.findIdx? (· == κ_src (ixAddr a)) with
            | none => rfl
            | some m =>
              exfalso
              obtain ⟨hm_lt, hm_eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
              have hbeq : grpNames[m] = κ_src (ixAddr a) := by simpa [beq_iff_eq] using hm_eq
              have hmem : grpNames.contains (κ_src (ixAddr a)) = true :=
                List.contains_iff_mem.mpr (hbeq ▸ List.getElem_mem hm_lt)
              rw [hmem] at hnot_mem; cases hnot_mem
          · rfl
      simp only [uReplaceApps, hhole_none, Option.getD_none, exprNoConstIn, hnot_mem,
        Bool.not_false, uReplaceFVars]
      refine ⟨trivial, ?_⟩
      rw [← hkd_eq]
      have : Resolved (κ_dst (ixAddr a)) := hres_dst
      exact Tm.const (e1.getElem?_eq cell)
        (Bytes.repAddressRef_heapMono₂ addrTy e1 ra)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 rls) hus_c
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .App_n1 _ _ _ _ _ _ _ _ ld ..
    | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @app k addr fp ap F_e A_e cell hf ha ihf iha =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    have hloc_lt : k < 2 ^ 39 := hdesc 0 (.here cell (by simp [Value.type]))
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .App_n1 _ _ m1 cs_mp xiidx vbv yslot xnh1 _ ev_mp hr hh' op1 op2 op3 hc =>
      subst hr hh' hc
      obtain ⟨idx, vs, hi_eq, hidx_nh, _, hph, _⟩ :=
        match_ph_app_one_spec hΓ_ph hnp_lt hget_ind n_params k (Nat.le_refl _) (by omega)
          (fun cl hcl => hsub cl (by simp [hcl])) hbBlk hus ((Tm.app cell hf ha).mono hext_in) ev_mp
      subst hi_eq
      have hcal_head : ∀ {m : Nat} {e : KExpr},
          ConstsAtLevels grpNames us_k e → uPhApp? 0 e m = some (κ_src (iprjAddr (ixAddr bBlk) idx), vs) →
          vs = us_k := by
        intro m
        induction m with
        | zero =>
          intro e hc' hp'
          cases e <;> simp [uPhApp?] at hp'
          rcases hp' with ⟨rfl, rfl⟩
          exact hc' (List.mem_of_getElem? (hgrp_get idx hidx_nh))
        | succ m ihm =>
          intro e hc' hp'
          cases e with
          | app e1 e2 =>
            cases e2 <;> simp [uPhApp?] at hp'
            exact ihm hc'.1 hp'.2
          | _ => simp [uPhApp?] at hp'
      have hvs_eq : vs = us_k := hcal_head hcal hph
      rw [hvs_eq] at hph
      have hhole_hit : uAppHole? (uNestCanonSub grpNames us_k n_params) 0 n_params (.app F_e A_e) =
          some (.fvar (n_params + idx) (.sort .zero)) := by
        unfold uAppHole?; rw [hph, Option.bind_some]; exact hsub_at idx hidx_nh
      have hxnh1 : xnh1 = .field ((n_holes - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op1
      subst hxnh1
      have hyslot : yslot = .field ((n_holes - 1 - idx : Nat) : F) := evalBinOp_sub_nat (by omega) op2
      subst hyslot
      have hvbv : vbv = .field ((k + (n_holes - 1 - idx) : Nat) : F) := evalBinOp_add_nat k (n_holes - 1 - idx) op3
      subst hvbv
      have hval_bv : ZMod.val ((k + (n_holes - 1 - idx) : Nat) : F) = k + (n_holes - 1 - idx) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : k + (n_holes - 1 - idx) < 9223372036854775808) (by decide))
      simp only [uReplaceApps, hhole_hit, Option.getD_some]
      refine ⟨rfl, ?_⟩
      rw [hkey_hole idx hidx_nh]
      have hfv : fvIdx (base_hi + n_holes) k (ZMod.val ((k + (n_holes - 1 - idx) : Nat) : F)) =
          base_hi + idx := by
        rw [hval_bv]; unfold fvIdx; omega
      rw [← hfv]
      exact .bvarFree (i := ((k + (n_holes - 1 - idx) : Nat) : F)) (by simp [kexprEnum])
        (by rw [hval_bv]; omega) (by rw [hval_bv]; omega) (by rw [hval_bv]; omega)
    | .App_other xf xa m1 _ _ _ vf' va' m2 cs_f m3 cs_a ld ev_mp _ hr hh' ev_f ev_a hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxf h1; injection h1 with hxa _; subst hxf hxa hr hh' hc
      have hcell_mb : h_mb_in[m3.length]? = some (.construct kexprEnum "App" [vf', va']) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m3 _)
      obtain ⟨m_a1, cs_a1, cs_a2, hsub_a1, hsub_a2, ev_mbf, ev_mba⟩ :=
        expr_mentions_block_split_app (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_mp.heap_extends; have e2 := ev_f.heap_extends; have e3 := ev_a.heap_extends
      have esnoc : Heap.Extends m3 (m3 ++ [.construct kexprEnum "App" [vf', va']]) := Heap.Extends.snoc _ _
      have hdesc_f : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) fp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_a : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) ap d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨hmf_f, htm_f⟩ := ihf (hext_in.trans e1) hdesc_f (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        hcal.1 ev_f (e3.trans (esnoc.trans hext_mb)) ev_mbf
      obtain ⟨hmf_a, htm_a⟩ := iha (hext_in.trans (e1.trans e2)) hdesc_a (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy (e1.trans e2) hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e1.trans e2) hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) (e1.trans e2) (hpArgs hne))
        hcal.2 ev_a (esnoc.trans (hext_mb.trans ev_mbf.heap_extends)) ev_mba
      have hhole_none : uAppHole? (uNestCanonSub grpNames us_k n_params) 0 n_params (.app F_e A_e) = none := by
        cases hh : uAppHole? (uNestCanonSub grpNames us_k n_params) 0 n_params (.app F_e A_e) with
        | none => rfl
        | some r0 =>
          exfalso
          unfold uAppHole? at hh
          cases hp0 : uPhApp? 0 (.app F_e A_e) n_params with
          | none => rw [hp0] at hh; exact nomatch hh
          | some p0 =>
            rw [hp0, Option.bind_some] at hh
            unfold uNestCanonSub at hh
            split at hh
            · simp only [Option.map_eq_some_iff] at hh
              obtain ⟨m0, hfi, _⟩ := hh
              have hmem0 : p0.1 ∈ grpNames := by
                obtain ⟨hm_lt, hm_eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
                have hb : grpNames[m0] = p0.1 := by simpa [beq_iff_eq] using hm_eq
                exact hb ▸ List.getElem_mem hm_lt
              cases n_params with
              | zero => simp [uPhApp?] at hp0
              | succ n' =>
                cases A_e <;> simp [uPhApp?] at hp0
                obtain ⟨hfnF, hlenF⟩ := uPhApp?_len hp0.2
                exact uReplaceApps_no_member_head_of_lt (by omega) hmf_f p0.1 p0.2 hmem0 hfnF
            · exact nomatch hh
      simp only [uReplaceApps, hhole_none, Option.getD_none, exprNoConstIn, Bool.and_eq_true,
        uReplaceFVars]
      exact ⟨⟨hmf_f, hmf_a⟩, .app (by simp [kexprEnum]) (htm_f.mono (e3.trans esnoc)) (htm_a.mono esnoc)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld ..
    | .Const_other _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @lam k addr tp bp lp T_e B_e ℓ cell ht hb rl iht ihb =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Lam xt xb xbl vt' vb' m1 cs_t m2 cs_b vk1 ld hr hh' ev_t op_add ev_b hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxb h1; injection h1 with hxbl _
      subst hxt hxb hxbl hr hh' hc
      have hvk1 : vk1 = .field ((k + 1 : Nat) : F) := evalBinOp_add_nat k 1 op_add; subst hvk1
      have hcell_mb : h_mb_in[m2.length]? = some (.construct kexprEnum "Lam" [vt', vb', lp]) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m2 _)
      obtain ⟨m_a1, cs_a1, cs_a2, hsub_a1, hsub_a2, ev_mbt, ev_mbb⟩ :=
        expr_mentions_block_split_lam (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_t.heap_extends; have e2 := ev_b.heap_extends
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "Lam" [vt', vb', lp]]) := Heap.Extends.snoc _ _
      have hdesc_t : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) tp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) bp d → (k + 1) + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨hmf_t, htm_t⟩ := iht hext_in hdesc_t (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        hbBlk hus hpArgs hcal.1 ev_t (e2.trans (esnoc.trans hext_mb)) ev_mbt
      obtain ⟨hmf_b, htm_b⟩ := ihb (hext_in.trans e1) hdesc_b (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        hcal.2 ev_b (esnoc.trans (hext_mb.trans ev_mbt.heap_extends)) ev_mbb
      simp only [uReplaceApps, exprNoConstIn, Bool.and_eq_true, uReplaceFVars]
      exact ⟨⟨hmf_t, hmf_b⟩,
        .lam (by simp [kexprEnum]) (htm_t.mono (e2.trans esnoc)) (htm_b.mono esnoc)
          (repKLevel_heapMono₂ (hext_in.trans (e1.trans (e2.trans esnoc))) rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @forallE k addr tp bp lp T_e B_e ℓ cell ht hb rl iht ihb =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Forall xt xb xbl vt' vb' m1 cs_t m2 cs_b vk1 ld hr hh' ev_t op_add ev_b hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxb h1; injection h1 with hxbl _
      subst hxt hxb hxbl hr hh' hc
      have hvk1 : vk1 = .field ((k + 1 : Nat) : F) := evalBinOp_add_nat k 1 op_add; subst hvk1
      have hcell_mb : h_mb_in[m2.length]? = some (.construct kexprEnum "Forall" [vt', vb', lp]) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m2 _)
      obtain ⟨m_a1, cs_a1, cs_a2, hsub_a1, hsub_a2, ev_mbt, ev_mbb⟩ :=
        expr_mentions_block_split_forall (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_t.heap_extends; have e2 := ev_b.heap_extends
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "Forall" [vt', vb', lp]]) := Heap.Extends.snoc _ _
      have hdesc_t : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) tp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) bp d → (k + 1) + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨hmf_t, htm_t⟩ := iht hext_in hdesc_t (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        hbBlk hus hpArgs hcal.1 ev_t (e2.trans (esnoc.trans hext_mb)) ev_mbt
      obtain ⟨hmf_b, htm_b⟩ := ihb (hext_in.trans e1) hdesc_b (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a2 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
        hcal.2 ev_b (esnoc.trans (hext_mb.trans ev_mbt.heap_extends)) ev_mbb
      simp only [uReplaceApps, exprNoConstIn, Bool.and_eq_true, uReplaceFVars]
      exact ⟨⟨hmf_t, hmf_b⟩,
        .forallE (by simp [kexprEnum]) (htm_t.mono (e2.trans esnoc)) (htm_b.mono esnoc)
          (repKLevel_heapMono₂ (hext_in.trans (e1.trans (e2.trans esnoc))) rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @letE k addr tp vp bp T_e V_e B_e cell ht hv hb iht ihv ihb =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Let xt xv xb vt' vv' vb' m1 cs_t m2 cs_v m3 cs_b vk1 ld hr hh' ev_t ev_v op_add ev_b hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxv h1; injection h1 with hxb _
      subst hxt hxv hxb hr hh' hc
      have hvk1 : vk1 = .field ((k + 1 : Nat) : F) := evalBinOp_add_nat k 1 op_add; subst hvk1
      have hcell_mb : h_mb_in[m3.length]? = some (.construct kexprEnum "Let" [vt', vv', vb']) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m3 _)
      obtain ⟨m_a1, m_a2, cs_a1, cs_a2, cs_a3, hsub1, hsub2, hsub3, ev_mbt, ev_mbv, ev_mbb⟩ :=
        expr_mentions_block_split_let (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_t.heap_extends; have e2 := ev_v.heap_extends; have e3 := ev_b.heap_extends
      have esnoc : Heap.Extends m3 (m3 ++ [.construct kexprEnum "Let" [vt', vv', vb']]) := Heap.Extends.snoc _ _
      have hdesc_t : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) tp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_v : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) vp d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) bp d → (k + 1) + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨hcal_b, hcal_v⟩ := constsAtLevels_of_instShift hcal
      obtain ⟨Et', htm_t⟩ := abstract_ctor_holes_tm_any hΓ_ph hds_len hrc_any hnp_lt hnh_lt hbh_lt
        hget_ind hct_any hproj_any ht hext_in hdesc_t (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub1 cl h))
        hbBlk hus hpArgs ev_t (e2.trans (e3.trans (esnoc.trans hext_mb))) ev_mbt
      obtain ⟨hmf_b, htm_b⟩ := ihb (hext_in.trans (e1.trans e2)) hdesc_b
        (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub3 cl h))
        (Bytes.repAddressRef_heapMono₂ addrTy (e1.trans e2) hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e1.trans e2) hus)
        (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) (e1.trans e2) (hpArgs hne))
        hcal_b ev_b (esnoc.trans (hext_mb.trans (ev_mbt.heap_extends.trans ev_mbv.heap_extends))) ev_mbb
      cases hlb : B_e.hasLooseBVar 0 with
      | true =>
        obtain ⟨hmf_v, htm_v⟩ := ihv (hext_in.trans e1) hdesc_v (bounded_sub hbd (fun cl h => by simp [h]))
          (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub2 cl h))
          (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
          (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
          (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
          (hcal_v hlb) ev_v (e3.trans (esnoc.trans (hext_mb.trans ev_mbt.heap_extends))) ev_mbv
        have happs : uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params (instShift V_e 0 B_e) =
            instShift (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params V_e) 0
              (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params B_e) :=
          uReplaceApps_instShift_of_noConstIn hmf_v hmf_b
        have hfvs : uReplaceFVars (uNestKeyMap ds holes)
            (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params (instShift V_e 0 B_e)) =
            instShift
              (uReplaceFVars (uNestKeyMap ds holes) (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params V_e)) 0
              (uReplaceFVars (uNestKeyMap ds holes) (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params B_e)) := by
          rw [happs]; exact uReplaceFVars_instShift hkey_lbb _ _ 0
        refine ⟨?_, ?_⟩
        · rw [happs]; exact exprNoConstIn_instantiate1Lift hmf_v hmf_b
        · rw [hfvs]
          exact .letE (by simp [kexprEnum]) (htm_t.mono (e2.trans (e3.trans esnoc)))
            (htm_v.mono (e3.trans esnoc)) (htm_b.mono esnoc)
      | false =>
        obtain ⟨Ev', htm_v⟩ := abstract_ctor_holes_tm_any hΓ_ph hds_len hrc_any hnp_lt hnh_lt hbh_lt
          hget_ind hct_any hproj_any hv (hext_in.trans e1) hdesc_v (bounded_sub hbd (fun cl h => by simp [h]))
          (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub2 cl h))
          (Bytes.repAddressRef_heapMono₂ addrTy e1 hbBlk)
          (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus)
          (fun hne => repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 (hpArgs hne))
          ev_v (e3.trans (esnoc.trans (hext_mb.trans ev_mbt.heap_extends))) ev_mbv
        have his_eq : instShift V_e 0 B_e = B_e.instantiate1Lift (.sort .zero) 0 :=
          instantiate1Lift_eq_of_not_hasLooseBVar V_e (.sort .zero) hlb
        have happs : uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params (instShift V_e 0 B_e) =
            (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params B_e).instantiate1Lift (.sort .zero) 0 := by
          rw [his_eq]
          exact uReplaceApps_instShift_of_noConstIn (V := .sort .zero) rfl hmf_b
        have hlb_app : (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params B_e).hasLooseBVar 0 = false :=
          hasLooseBVar_uReplaceApps_of_false hlb
        have hlb_fv : (uReplaceFVars (uNestKeyMap ds holes)
            (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params B_e)).hasLooseBVar 0 = false :=
          hasLooseBVar_uReplaceFVars_of_false hkey_lbb hlb_app
        have hfvs : uReplaceFVars (uNestKeyMap ds holes)
            (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params (instShift V_e 0 B_e)) =
            instShift Ev' 0
              (uReplaceFVars (uNestKeyMap ds holes) (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params B_e)) := by
          rw [happs, uReplaceFVars_instShift hkey_lbb (.sort .zero) _ 0]
          exact instantiate1Lift_eq_of_not_hasLooseBVar (.sort .zero) Ev' hlb_fv
        refine ⟨?_, ?_⟩
        · rw [happs]; exact exprNoConstIn_instantiate1Lift (V := .sort .zero) rfl hmf_b
        · rw [hfvs]
          exact .letE (by simp [kexprEnum]) (htm_t.mono (e2.trans (e3.trans esnoc)))
            (htm_v.mono (e3.trans esnoc)) (htm_b.mono esnoc)
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld
  | @proj k addr ap ep a i E1 res perm cell ra re ihe =>
    intro h_in h' h_mb_in h_mb r cs cs_mb hext_in hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb
    have cell' := hext_in.getElem?_eq cell
    match Obs.«KernelModeled::abstract_ctor_holes».obs ev with
    | .Proj xs xi xe1 ve1' m1 cs1 ld hr hh' ev_e1 hc =>
      rw [loadValue_enum_cell cell'] at ld
      injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxs h1; injection h1 with hxi h1; injection h1 with hxe1 _
      subst hxs hxi hxe1 hr hh' hc
      obtain ⟨hkd_eq, hres_dst, hperm_dst⟩ := hproj_any a res perm
      have hcell_mb : h_mb_in[m1.length]? = some (.construct kexprEnum "Proj" [ap, .field i, ve1']) :=
        hext_mb.getElem?_eq (by simpa [kexprEnum] using List.getElem?_concat_length m1 _)
      obtain ⟨cs_a1, hsub_a1, ev_mbe1⟩ :=
        expr_mentions_block_split_proj (loadValue_enum_cell hcell_mb) ev_mb
      have e1 := ev_e1.heap_extends
      have esnoc : Heap.Extends m1 (m1 ++ [.construct kexprEnum "Proj" [ap, .field i, ve1']]) := Heap.Extends.snoc _ _
      have hdesc_e1 : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) ep d → k + d < 2 ^ 39 := fun d hd => by
        have h0 := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨hmf_e1, htm_e1⟩ := ihe hext_in hdesc_e1 (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hmb_sub cl (hsub_a1 cl h))
        hbBlk hus hpArgs hcal ev_e1 (esnoc.trans hext_mb) ev_mbe1
      simp only [uReplaceApps, exprNoConstIn, uReplaceFVars]
      refine ⟨hmf_e1, ?_⟩
      rw [← hkd_eq]
      have : Resolved (κ_dst (ixAddr a)) := hres_dst
      have : ProjPermitted κ_dst (ixAddr a) := hperm_dst
      exact Tm.proj (i := i) (by simp [kexprEnum])
        (Bytes.repAddressRef_heapMono₂ addrTy (hext_in.trans (e1.trans esnoc)) ra) (htm_e1.mono esnoc)
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ ld .. | .BVar_other_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Srt _ ld .. | .Lit _ ld .. | .Const_n1 _ _ _ _ _ _ _ _ ld .. | .Const_other _ _ _ _ _ _ ld ..
    | .App_n1 _ _ _ _ _ _ _ _ ld .. | .App_other _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. => rw [loadValue_enum_cell cell'] at ld; simp at ld

/-- Unified inversion of `KernelModeled::abstract_ctor_holes(e, blk, us, n_params, n_holes, pArgs, is_root, loc)`
when paired with `expr_mentions_block(r, blocks) = 0` on any extended heap `h_mb_in`. -/
theorem abstract_ctor_holes_spec
    {κ_src κ_dst : _root_.Address → KKey} {bBlk : Bytes.Address}
    {grpNames : List KKey} {us_k us_rep : List KLevel} {ds holes : List KExpr}
    {n_params n_holes base_hi : Nat} {Γ_ph Γ_dst : Nat → KExpr}
    {xblk xus xpArgs xblocks : SourceValue F} {is_root : F}
    {h : Heap F} {cs_root : List (Call F)}
    (hΓ_ph : ∀ i, Γ_ph i = .sort .zero)
    (hgrp_len : grpNames.length = n_holes)
    (hgrp_get : ∀ i < n_holes, grpNames[i]? = some (κ_src (iprjAddr (ixAddr bBlk) i)))
    (hgrp_nodup : grpNames.Nodup)
    (hds_len : ds.length = n_params)
    (hholes_len : holes.length = n_holes)
    (hds_lbb : ∀ d ∈ ds, d.looseBVarsBounded 0 = true)
    (hholes_eq : ∀ m < n_holes, holes[m]? = some (.fvar (base_hi + m) (Γ_dst (base_hi + m))))
    (hroot_or_cont :
      (is_root = 1 ∧ base_hi = n_params ∧
        ∀ p < n_params, ds[p]? = some (.fvar p (Γ_dst p))) ∨
      is_root ≠ 1)
    (hnp_lt : n_params < 72057594037927936) (hnh_lt : n_holes < 72057594037927936)
    (hbh_lt : base_hi + n_holes < 144115188075855872)
    (hget_ind : ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
        (a : Bytes.Address) (nl ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr bBlk →
          ixAddr a = iprjAddr (ixAddr bBlk) (ZMod.val i) ∧
          ZMod.val i < n_holes ∧ ZMod.val i < 72057594037927936))
    (hconst_transfer : ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F)
        (cs1 : List (Call F)),
      Heap.Extends h m1 →
      (∀ cl ∈ cs1, cl ∈ cs_root) →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, xblocks] m1 (.field 0) m2 cs1 →
      grpNames.contains (κ_src (ixAddr a)) = false ∧
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)))
    (hproj_any : ∀ (a : Bytes.Address),
      Resolved (κ_src (ixAddr a)) → ProjPermitted κ_src (ixAddr a) →
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)) ∧
      ProjPermitted κ_dst (ixAddr a))
    {loc : Nat} {E_ph : KExpr} {xe r : SourceValue F} {h' h_mb_in h_mb : Heap F}
    {cs cs_mb : List (Call F)}
    (hdesc : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) xe d → loc + d < 2 ^ 39)
    (hbd : IxVM.Consistency.Bounded cs)
    (hsub : ∀ cl ∈ cs, cl ∈ cs_root)
    (hmb_sub : ∀ cl ∈ cs_mb, cl ∈ cs_root)
    (hbBlk : Bytes.RepAddressRef addrTy h bBlk xblk)
    (hus : RepKLevelList h us_rep xus)
    (hpArgs : is_root ≠ 1 → RepList kexprListEnum (fun h A p => Tm κ_dst base_hi Γ_dst h 0 A p) h ds xpArgs)
    (hcal : ConstsAtLevels grpNames us_k E_ph)
    (hE : Tm κ_src n_params Γ_ph h loc E_ph xe)
    (ev : ObsFn W "KernelModeled::abstract_ctor_holes"
      [xe, xblk, xus, .field (n_params : F), .field (n_holes : F), xpArgs,
        .field is_root, .field (loc : F)] h r h' cs)
    (hext_mb : Heap.Extends h' h_mb_in)
    (ev_mb : ObsFn W "KernelCheck::expr_mentions_block" [r, xblocks] h_mb_in (.field 0) h_mb cs_mb) :
    exprNoConstIn grpNames (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params E_ph) = true ∧
    Tm κ_dst (base_hi + n_holes) Γ_dst h' loc
      (uReplaceFVars (uNestKeyMap ds holes)
        (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params E_ph)) r :=
  abstract_ctor_holes_spec_aux hΓ_ph hgrp_len hgrp_get hgrp_nodup hds_len hholes_len hds_lbb hholes_eq
    hroot_or_cont hnp_lt hnh_lt hbh_lt hget_ind hconst_transfer hproj_any hE (Heap.Extends.refl h)
    hdesc hbd hsub hmb_sub hbBlk hus hpArgs hcal ev hext_mb ev_mb

/-- `KernelModeled::abstract_sp_list(sp, block, blocks, param_lvls, np, n_types)` runs
`abstract_ctor_holes` (`is_root = 1`) and `expr_mentions_block = 0` on each entry of `sp`,
producing a `Tm κ_dst (n_params + n_holes) Γ_dst` list of hole-abstracted parameter arguments. -/
theorem abstract_sp_list_spec
    {κ_src κ_dst : _root_.Address → KKey} {bBlk : Bytes.Address}
    {grpNames : List KKey} {us_k us_rep : List KLevel} {ds holes : List KExpr}
    {n_params n_holes : Nat} {Γ_ph Γ_dst : Nat → KExpr}
    {xblk xblocks xus : SourceValue F} {h₀ : Heap F} {cs_root : List (Call F)}
    (hΓ_ph : ∀ i, Γ_ph i = .sort .zero)
    (hgrp_len : grpNames.length = n_holes)
    (hgrp_get : ∀ i < n_holes, grpNames[i]? = some (κ_src (iprjAddr (ixAddr bBlk) i)))
    (hgrp_nodup : grpNames.Nodup)
    (hds_len : ds.length = n_params)
    (hholes_len : holes.length = n_holes)
    (hds_root : ∀ p < n_params, ds[p]? = some (.fvar p (Γ_dst p)))
    (hholes_eq : ∀ m < n_holes, holes[m]? = some (.fvar (n_params + m) (Γ_dst (n_params + m))))
    (hnp_lt : n_params < 72057594037927936) (hnh_lt : n_holes < 72057594037927936)
    (hsum_lt : n_params + n_holes < 144115188075855872)
    (hget_ind : ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
        (a : Bytes.Address) (nl ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr bBlk →
          ixAddr a = iprjAddr (ixAddr bBlk) (ZMod.val i) ∧
          ZMod.val i < n_holes ∧ ZMod.val i < 72057594037927936))
    (hconst_transfer : ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F)
        (cs1 : List (Call F)),
      Heap.Extends h₀ m1 →
      (∀ cl ∈ cs1, cl ∈ cs_root) →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (κ_src (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, xblocks] m1 (.field 0) m2 cs1 →
      grpNames.contains (κ_src (ixAddr a)) = false ∧
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)))
    (hproj_any : ∀ (a : Bytes.Address),
      Resolved (κ_src (ixAddr a)) → ProjPermitted κ_src (ixAddr a) →
      κ_dst (ixAddr a) = κ_src (ixAddr a) ∧ Resolved (κ_dst (ixAddr a)) ∧
      ProjPermitted κ_dst (ixAddr a)) :
    ∀ {sp : List KExpr} {xsp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      IxVM.Consistency.Bounded cs →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy h bBlk xblk →
      RepKLevelList h us_rep xus →
      (∀ s ∈ sp, ConstsAtLevels grpNames us_k s) →
      RepList kexprListEnum (fun h A p => Tm κ_src n_params Γ_ph h 0 A p) h sp xsp →
      ObsFn W "KernelModeled::abstract_sp_list"
        [xsp, xblk, xblocks, xus, .field (n_params : F), .field (n_holes : F)] h r h' cs →
      RepList kexprListEnum (fun h A p => Tm κ_dst (n_params + n_holes) Γ_dst h 0 A p) h'
        (sp.map fun s => uReplaceFVars (uNestKeyMap ds holes)
          (uReplaceApps (uNestCanonSub grpNames us_k n_params) 0 n_params s)) r := by
  have hds_lbb : ∀ d ∈ ds, d.looseBVarsBounded 0 = true := by
    intro d hd
    obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.mp hd
    rw [← hget]
    have h1 := hds_root p (by omega)
    rw [List.getElem?_eq_getElem hp] at h1
    injection h1 with h2; rw [h2]; rfl
  intro sp
  induction sp with
  | nil =>
    intro xsp r h h' cs _ _ _ _ _ _ hsp ev
    match Obs.«KernelModeled::abstract_sp_list».obs ev with
    | .Nil _ hr hh' _ => subst hr hh'; exact .nil (by simp)
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hsp ld).choose_spec.choose_spec.1 (by simp)
  | cons s rest ih =>
    intro xsp r h h' cs hext₀ hbd hsub hbBlk hus hcal hsp ev
    match Obs.«KernelModeled::abstract_sp_list».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hsp ld) (by simp)
    | .Cons xs xrest vs' m1 cs1 m0 vmb m2 cs2 vrest m3 cs3 ld hm0 ev_abs ev_mb hmb0 hr hh' ev_rec hc =>
      subst hm0 hmb0 hr hh' hc
      obtain ⟨s', rest', hcons, hs_rep, hrest_rep⟩ := RepList.cons_of_load hsp ld
      injection hcons with hs' hrest'; subst hs' hrest'
      have e0 : Heap.Extends h (h ++ [.construct kexprListEnum "Nil" []]) := Heap.Extends.snoc _ _
      obtain ⟨_, htm_s⟩ := abstract_ctor_holes_spec
        hΓ_ph hgrp_len hgrp_get hgrp_nodup hds_len hholes_len hds_lbb hholes_eq
        (Or.inl ⟨rfl, rfl, hds_root⟩) hnp_lt hnh_lt (by omega) hget_ind
        (fun a ca xlvls xnode m1 m2 cs1 he => hconst_transfer a ca xlvls xnode m1 m2 cs1 ((hext₀.trans e0).trans he))
        hproj_any
        (loc := 0) (fun d hd => by
          simpa using RomBound.bounded_descent_lt hbd (List.mem_cons_self ..) (List.mem_cons_self ..) hd)
        (bounded_sub hbd (fun cl h => by simp [h]))
        (fun cl h => hsub cl (by simp [h])) (fun cl h => hsub cl (by simp [h]))
        (Bytes.repAddressRef_heapMono₂ addrTy e0 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e0 hus)
        (fun h => absurd rfl h) (hcal s (.head _)) (hs_rep.mono e0) ev_abs (Heap.Extends.refl m1) ev_mb
      have e02 : Heap.Extends h m2 := e0.trans (ev_abs.heap_extends.trans ev_mb.heap_extends)
      have htl := ih (hext₀.trans e02) (bounded_sub hbd (fun cl h => by simp [h])) (fun cl h => hsub cl (by simp [h]))
        (Bytes.repAddressRef_heapMono₂ addrTy e02 hbBlk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e02 hus)
        (fun x hx => hcal x (.tail _ hx))
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e02 hrest_rep) ev_rec
      have e_s : Heap.Extends m1 (m3 ++ [.construct kexprListEnum "Cons" [vs', vrest]]) :=
        ev_mb.heap_extends.trans (ev_rec.heap_extends.trans (Heap.Extends.snoc _ _))
      have e_r : Heap.Extends m3 (m3 ++ [.construct kexprListEnum "Cons" [vs', vrest]]) :=
        Heap.Extends.snoc _ _
      exact .cons (by simp) (htm_s.mono e_s)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e_r htl)

private theorem flat_originals_walk_prefix_spec {bBlk : Bytes.Address} {ms : List Ixon.MutConst}
    {ak : Nat} {x_all x_blk x_uo : SourceValue F} {cs_root : List (Call F)}
    (hak_le : ak ≤ ms.length) (hak_lt : ak < 72057594037927936)
    (hprefix : ∀ i < ms.length, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) :
    ∀ (cur : List Ixon.MutConst) (pos : Nat) {x_cur r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      cur = ms.drop pos → pos ≤ ms.length →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      Core.Specs.Callees.MembersRep h ms x_all →
      Core.Specs.Callees.MembersRep h cur x_cur →
      Bytes.RepAddressRef addrTy h bBlk x_blk →
      ObsFn W "KernelCheck::flat_originals_walk"
        [x_all, x_cur, x_blk, x_uo, .field (pos : F)] h r h' cs →
      ∃ (addrs : List Bytes.Address),
        addrs.length = ak - pos ∧
        RepList derivedEntryListEnum
          (fun hp a v => ∃ x_a x_f x_s x_u, v = .tuple [x_a, x_f, x_s, x_u] ∧
            Bytes.RepAddressRef addrTy hp a x_a) h' addrs r ∧
        ∀ (idx : Nat) (hidx : idx < addrs.length),
          ixAddr addrs[idx] = iprjAddr (ixAddr bBlk) (pos + idx) ∧
          Hashed cs_root (Ixon.serConstant
            ⟨.iPrj ⟨(pos + idx).toUInt64, ixAddr bBlk⟩, #[], #[], #[], #[]⟩) := by
  intro cur
  induction cur with
  | nil =>
    intro pos x_cur r h h' cs hdrop hpos _ _ hcur _ ev
    have hlen_pos : pos = ms.length := by
      have h1 : (ms.drop pos).length = 0 := by rw [← hdrop]; rfl
      rw [List.length_drop] at h1; omega
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil _ hr hh' _ =>
      subst hr hh'
      refine ⟨[], by have := hak_le; simp; omega, .nil (by simp), fun _ h => nomatch h⟩
    | .Cons_Indc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Cons_other _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hcur ld).choose_spec.choose_spec.1 (by simp)
  | cons mc rest ih =>
    intro pos x_cur r h h' cs hdrop hpos hsub hall hcur hbBlk ev
    have hpos_lt : pos < ms.length := by
      by_contra hge
      have hge' : ms.length ≤ pos := by omega
      rw [List.drop_eq_nil_of_le hge'] at hdrop; cases hdrop
    have hget_pos : ms[pos]? = some mc := by
      have h1 : (ms.drop pos)[0]? = some mc := by rw [← hdrop]; rfl
      simpa [List.getElem?_drop] using h1
    have hdrop_rest : rest = ms.drop (pos + 1) := by
      have h2 : mc :: rest = ms[pos] :: ms.drop (pos + 1) := by
        rw [hdrop, List.drop_eq_getElem_cons hpos_lt]
      injection h2
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hcur ld) (by simp)
    | .Cons_Indc xrest _ v_pa m1 cs1 _ m2 _ _ _ m3 _ v222 m4 _ v_tl m5 m6 cs_rec vpos'
        ld ev_pa ev_iprj _ hseg1 ev_plr hr hh' hm5 op_add ev_rec hc =>
      subst hr hh' hc
      obtain ⟨mc', rest', hcons, hmc_sh, hrest_rep⟩ := RepList.cons_of_load hcur ld
      injection hcons with hmc' hrest'; subst hmc' hrest'
      cases mc with
      | indc ind =>
        have hm23 : m3 = m2 := by
          cases hseg1 with
          | Induct _ _ _ _ _ _ _ _ _ _ hm _ => exact hm
          | other _ _ hm _ => exact hm
        subst hm23
        have hpos_ak : pos < ak := (hprefix pos hpos_lt).mp ⟨ind, hget_pos⟩
        have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := evalBinOp_add_nat pos 1 op_add
        subst hvpos
        obtain ⟨e_pa, _, _, mc2, a_pos, hget2, ha_pos, hix_pos, hhash_pos⟩ :=
          Ingress.projection_addr_hashed_spec hall hbBlk ev_pa
        have hval_pos : ZMod.val (pos : F) = pos :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : pos < 72057594037927936) (by decide))
        rw [hval_pos] at hget2 hix_pos hhash_pos
        rw [hget_pos] at hget2; injection hget2 with hmc2; subst hmc2
        simp only [Core.Specs.Callees.memberProjInfo] at hix_pos hhash_pos
        have e45 : Heap.Extends m4 m5 := by rw [hm5]; exact Heap.Extends.snoc _ _
        have e15 : Heap.Extends m1 m5 := ev_iprj.heap_extends.trans (ev_plr.heap_extends.trans e45)
        have e05 : Heap.Extends h m5 := e_pa.trans e15
        have e56 := ev_rec.heap_extends
        have esnoc : Heap.Extends m6 (m6 ++ [.construct derivedEntryListEnum "Cons"
            [.tuple [v_pa, .field 0, .ptr (.enum kexprListEnum) m4.length, v222], v_tl]]) :=
          Heap.Extends.snoc _ _
        obtain ⟨tl_addrs, htl_len, htl_rep, htl_spec⟩ :=
          ih (pos + 1) hdrop_rest (by omega) (fun cl hcl => hsub cl (by simp [hcl]))
            (repList_heapMono₂ Ingress.mutConstListEnum (fun _ _ _ _ _ r => r) e05 hall)
            (repList_heapMono₂ Ingress.mutConstListEnum (fun _ _ _ _ _ r => r) e05 hrest_rep)
            (Bytes.repAddressRef_heapMono₂ addrTy e05 hbBlk) ev_rec
        refine ⟨a_pos :: tl_addrs, by simp [htl_len]; omega, ?_, ?_⟩
        · exact .cons (by simp [derivedEntryListEnum])
            ⟨v_pa, .field 0, .ptr (.enum kexprListEnum) m4.length, v222, rfl,
              Bytes.repAddressRef_heapMono₂ addrTy (e15.trans (e56.trans esnoc)) ha_pos⟩
            (repList_heapMono₂ derivedEntryListEnum
              (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
                ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩) esnoc htl_rep)
        · intro idx hidx
          cases idx with
          | zero =>
            have hhash' := hashed_mono (fun cl hcl => hsub cl (by simp [hcl])) hhash_pos
            exact ⟨by simpa [iprjAddr] using hix_pos, by simpa using hhash'⟩
          | succ idx' =>
            have h0 := htl_spec idx' (by simpa using hidx)
            simpa [Nat.add_assoc, Nat.add_comm 1 idx'] using h0
      | defn _ =>
        rcases hmc_sh with ⟨_, hmc_eq⟩
        simp [Core.Specs.Callees.mutCtor] at hmc_eq
      | recr _ =>
        rcases hmc_sh with ⟨_, hmc_eq⟩
        simp [Core.Specs.Callees.mutCtor] at hmc_eq
    | .Cons_other xm xrest cs_rec vpos' ld hne op_add ev_rec hc =>
      subst hc
      obtain ⟨mc', rest', hcons, hmc_sh, hrest_rep⟩ := RepList.cons_of_load hcur ld
      injection hcons with hmc' hrest'; subst hmc' hrest'
      have hnot_lt : ¬ pos < ak := by
        intro hlt
        obtain ⟨ind, hind⟩ := (hprefix pos hpos_lt).mpr hlt
        rw [hget_pos] at hind; injection hind with hmc_eq; subst hmc_eq
        rcases hmc_sh with ⟨x, hmc_v⟩
        exact hne [x] rfl (by simpa [Core.Specs.Callees.mutCtor] using hmc_v)
      have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := evalBinOp_add_nat pos 1 op_add
      subst hvpos
      obtain ⟨tl_addrs, htl_len, htl_rep, htl_spec⟩ :=
        ih (pos + 1) hdrop_rest (by omega) (fun cl hcl => hsub cl (by simp [hcl]))
          hall hrest_rep hbBlk ev_rec
      refine ⟨tl_addrs, by omega, htl_rep, fun idx hidx => by omega⟩

/-- `KernelCheck::build_flat_originals(cblk, 0)` on an installed container block `bBlk` produces
the `ak` inductive members `iprjAddr (ixAddr bBlk) 0 ..< ak`, with `grpNames.Nodup` (via
`NoCollision` + `Core.keyOf_inj`), stored-inductive witness, and uniform constructor levels. -/
theorem build_flat_originals_muts_spec {c : ScopedCtx} {bBlk : Bytes.Address}
    {x_blk r : SourceValue F} {h h' : Heap F} {cs cs_root : List (Call F)}
    (htwf : c.t.wf = true)
    (hcont : InstalledContFacts c)
    (hhas_mem : ∃ i cm ip cv caps,
      c.env.find? (c.κ (iprjAddr (ixAddr bBlk) i)) = some (.indInfo cv caps) ∧
      Ix.Cert.recordAt c.E (iprjAddr (ixAddr bBlk) i) = some cm ∧
      cm.info = .iPrj ip ∧ ip.block = ixAddr bBlk)
    (hgood_root : Good c.toCtx cs_root)
    (hsub : ∀ cl ∈ cs, cl ∈ cs_root)
    (hbBlk : Bytes.RepAddressRef addrTy h bBlk x_blk)
    (ev : ObsFn W "KernelCheck::build_flat_originals" [x_blk, .field 0] h r h' cs) :
    ∃ (ak : Nat) (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (addrs : List Bytes.Address)
      (blkBytes : ByteArray) (hlen : addrs.length = ak),
      Hashed cs_root blkBytes ∧
      Address.blake3Pure blkBytes = ixAddr bBlk ∧
      Ixon.deConstantExact blkBytes = .ok cb ∧
      Ix.Cert.recordAt c.E (ixAddr bBlk) = some cb ∧
      cb.info = .muts ms ∧
      0 < ak ∧ ak ≤ ms.size ∧ ak < 72057594037927936 ∧
      (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) ∧
      ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bBlk) m)).Nodup ∧
      RepList derivedEntryListEnum
        (fun hp a v => ∃ x_a x_f x_s x_u, v = .tuple [x_a, x_f, x_s, x_u] ∧
          Bytes.RepAddressRef addrTy hp a x_a) h' addrs r ∧
      (∀ (i : Nat) (hi : i < ak),
        ixAddr (addrs[i]'(hlen ▸ hi)) = iprjAddr (ixAddr bBlk) i ∧
        Hashed cs_root (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr bBlk⟩, #[], #[], #[], #[]⟩) ∧
        c.κ (iprjAddr (ixAddr bBlk) i) ≠ unresolvedKey ∧
        (∃ cv caps, c.env.find? (c.κ (iprjAddr (ixAddr bBlk) i)) = some (.indInfo cv caps)) ∧
        (∃ ind, ms[i]? = some (.indc ind) ∧
          (∀ cv caps, c.env.find? (c.κ (iprjAddr (ixAddr bBlk) i)) = some (.indInfo cv caps) →
            caps.all = ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bBlk) m)) ∧
            caps.nparams = ind.params.toNat ∧
            caps.ctors = ((List.range ind.ctors.size).map fun j => c.κ (cprjAddr (ixAddr bBlk) i j))) ∧
          ∀ j < ind.ctors.size,
            ∃ cvC nPc nFj,
              c.env.find? (c.κ (cprjAddr (ixAddr bBlk) i j)) = some (.ctorInfo cvC nPc nFj) ∧
              ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
                ConstsAtLevels ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bBlk) m))
                  (cvC.levelParams.map .param) body)) := by
  match Obs.«KernelCheck::build_flat_originals».obs ev with
  | .Muts m1 cs1 _ _ _ _ x_members cs2 ev_ld ev_walk hc =>
    subst hc
    obtain ⟨e_ld, bytes, cb, hblen, hhash_b, haddr_b, hde_exact, _, _, _, _, _, _, hrep_c⟩ :=
      Ingress.load_verified_constant_decode_bounded hbBlk ev_ld
    have hgood1 : Good c.toCtx cs1 := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨ms, ak, hcb_rec, hcb_info, hak_pos, hak_le, hak_lt, hprefix, hmem_facts⟩ :=
      hcont.muts_block hhas_mem hgood1 hhash_b haddr_b hde_exact
    have hms_rep : Core.Specs.Callees.MembersRep m1 ms.toList x_members := by
      rcases hrep_c with ⟨_, _, _, _, _, hrc, hinfo_rep, _, _, _, _⟩
      injection hrc with _ _ h1; injection h1 with hinfo_eq _
      rw [hcb_info] at hinfo_rep
      obtain ⟨msPtr, hinfo_v, hms_r⟩ := hinfo_rep
      rw [hinfo_v] at hinfo_eq
      injection hinfo_eq with _ _ h2; injection h2 with hxm _; subst hxm
      have hgo : ∀ {xs : List Ixon.MutConst} {p : SourceValue F},
          RepList Ingress.mutConstListEnum Ingress.RepMutConst m1 xs p →
          Core.Specs.Callees.MembersRep m1 xs p := by
        intro xs p rep
        induction rep with
        | nil cell => exact .nil cell
        | cons cell hd _ ih => exact .cons cell hd.toMutShape ih
      exact hgo hms_r
    obtain ⟨addrs, haddrs_len, haddrs_rep, haddrs_spec⟩ :=
      flat_originals_walk_prefix_spec (bBlk := bBlk) (ms := ms.toList) (ak := ak)
        (by simpa using hak_le) hak_lt
        (by intro i hi; simpa [Array.getElem?_toList] using hprefix i (by simpa using hi))
        ms.toList 0 rfl (Nat.zero_le _)
        (fun cl hcl => hsub cl (by simp [hcl])) hms_rep hms_rep
        (Bytes.repAddressRef_heapMono₂ addrTy e_ld hbBlk) ev_walk
    simp only [Nat.sub_zero, Nat.zero_add] at haddrs_len haddrs_spec
    have hmem_at : ∀ (i : Nat) (hi : i < ak),
        c.κ (iprjAddr (ixAddr bBlk) i) ≠ unresolvedKey ∧
        (∃ cv caps, c.env.find? (c.κ (iprjAddr (ixAddr bBlk) i)) = some (.indInfo cv caps)) ∧
        (∃ ind, ms[i]? = some (.indc ind) ∧
          (∀ cv caps, c.env.find? (c.κ (iprjAddr (ixAddr bBlk) i)) = some (.indInfo cv caps) →
            caps.all = ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bBlk) m)) ∧
            caps.nparams = ind.params.toNat ∧
            caps.ctors = ((List.range ind.ctors.size).map fun j => c.κ (cprjAddr (ixAddr bBlk) i j))) ∧
          ∀ j < ind.ctors.size,
            ∃ cvC nPc nFj,
              c.env.find? (c.κ (cprjAddr (ixAddr bBlk) i j)) = some (.ctorInfo cvC nPc nFj) ∧
              ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
                ConstsAtLevels ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bBlk) m))
                  (cvC.levelParams.map .param) body) := by
      intro i hi
      obtain ⟨ind, hind⟩ := (hprefix i (by omega)).mpr hi
      obtain ⟨h1, ⟨cvM, capsM, hfindM, hallM, hnpM, hctM⟩, h3⟩ := hmem_facts i hi ind hind
      refine ⟨h1, ⟨cvM, capsM, hfindM⟩, ⟨ind, hind, ?_, h3⟩⟩
      intro cv' caps' hf'
      rw [hfindM] at hf'
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf')
      exact ⟨hallM, hnpM, hctM⟩
    have hnodup : ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bBlk) m)).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq
      simp only [List.mem_range] at hi hj
      have hri : c.κ (iprjAddr (ixAddr bBlk) i) ≠ unresolvedKey := (hmem_at i hi).1
      have hrj : c.κ (iprjAddr (ixAddr bBlk) j) ≠ unresolvedKey := (hmem_at j hj).1
      have hkey_eq : Core.keyOf c.t (iprjAddr (ixAddr bBlk) i) = Core.keyOf c.t (iprjAddr (ixAddr bBlk) j) := by
        rw [← c.key_eq hri, ← c.key_eq hrj, heq]
      have hip_eq : iprjAddr (ixAddr bBlk) i = iprjAddr (ixAddr bBlk) j := Core.keyOf_inj htwf hkey_eq
      have hhi := (haddrs_spec i (by omega)).2
      have hhj := (haddrs_spec j (by omega)).2
      have hbytes_eq :
          Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr bBlk⟩, #[], #[], #[], #[]⟩ =
          Ixon.serConstant ⟨.iPrj ⟨j.toUInt64, ixAddr bBlk⟩, #[], #[], #[], #[]⟩ := by
        by_contra hne
        exact hgood_root.1 (.inl ⟨iprjAddr (ixAddr bBlk) i, _, _, .inr (.inr ⟨hhi, rfl⟩), hhj, Ne.symm hne, hip_eq.symm⟩)
      have hci := Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj i.toUInt64 bBlk)
      have hcj := Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj j.toUInt64 bBlk)
      rw [hbytes_eq, hcj] at hci
      injection hci with hc_eq
      have hinfo_eq : Ixon.ConstantInfo.iPrj ⟨j.toUInt64, ixAddr bBlk⟩ =
          Ixon.ConstantInfo.iPrj ⟨i.toUInt64, ixAddr bBlk⟩ := congrArg Ixon.Constant.info hc_eq
      injection hinfo_eq with hp_eq
      have hu_eq : j.toUInt64 = i.toUInt64 := congrArg Ixon.InductiveProj.idx hp_eq
      have hi_lt64 : i < 18446744073709551616 := by omega
      have hj_lt64 : j < 18446744073709551616 := by omega
      have hnat : j = i := by
        have h1 : j % 18446744073709551616 = i % 18446744073709551616 := by
          simpa [Nat.toUInt64] using congrArg UInt64.toNat hu_eq
        omega
      exact hnat.symm
    refine ⟨ak, cb, ms, addrs, ⟨bytes.toArray⟩, haddrs_len,
      hashed_mono (fun cl hcl => hsub cl (by simp [hcl])) hhash_b,
      haddr_b, hde_exact, hcb_rec, hcb_info, hak_pos, hak_le, hak_lt, hprefix, hnodup, haddrs_rep, ?_⟩
    intro i hi
    obtain ⟨hix, hhash⟩ := haddrs_spec i (by omega)
    obtain ⟨hres, hfind, hind⟩ := hmem_at i hi
    exact ⟨hix, hhash, hres, hfind, hind⟩
  | .other_Induct m1 cs1 x_info _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev_ld hne _ _ _ _ _ _ _ hc =>
    subst hc
    obtain ⟨_, bytes, cb, _, hhash_b, haddr_b, hde_exact, _, _, _, _, _, _, hrep_c⟩ :=
      Ingress.load_verified_constant_decode_bounded hbBlk ev_ld
    have hgood1 : Good c.toCtx cs1 := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨ms, _, _, hcb_info, _⟩ := hcont.muts_block hhas_mem hgood1 hhash_b haddr_b hde_exact
    rcases hrep_c with ⟨_, _, _, _, _, hrc, hinfo_rep, _, _, _, _⟩
    injection hrc with _ _ h1; injection h1 with hinfo_eq _
    rw [hcb_info] at hinfo_rep
    obtain ⟨msPtr, hinfo_v, _⟩ := hinfo_rep
    rw [hinfo_v] at hinfo_eq
    exact absurd hinfo_eq (hne [msPtr] rfl)
  | .other_other m1 cs1 x_info _ _ _ _ _ _ _ _ ev_ld hne _ _ _ _ _ hc =>
    subst hc
    obtain ⟨_, bytes, cb, _, hhash_b, haddr_b, hde_exact, _, _, _, _, _, _, hrep_c⟩ :=
      Ingress.load_verified_constant_decode_bounded hbBlk ev_ld
    have hgood1 : Good c.toCtx cs1 := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨ms, _, _, hcb_info, _⟩ := hcont.muts_block hhas_mem hgood1 hhash_b haddr_b hde_exact
    rcases hrep_c with ⟨_, _, _, _, _, hrc, hinfo_rep, _, _, _, _⟩
    injection hrc with _ _ h1; injection h1 with hinfo_eq _
    rw [hcb_info] at hinfo_rep
    obtain ⟨msPtr, hinfo_v, _⟩ := hinfo_rep
    rw [hinfo_v] at hinfo_eq
    exact absurd hinfo_eq (hne [msPtr] rfl)

/-! ## Section 4: Root/Container Hole Context Builders & Field Universe Checkers -/

/-- Peeling `n` leading `Forall` binders via `KernelCheck::peel_n_foralls` on a `Tm` term
instantiates those `n` binders with `.fvar (d + i) (Γ (d + i))` (`uInstPisWith`) at depth `d + n`,
leaving the heap unchanged. -/
theorem peel_n_foralls_tm_uInst_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (n d : Nat) {E : KExpr} {pe r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 72057594037927936 →
      Tm κ d Γ h 0 E pe →
      ObsFn W "KernelCheck::peel_n_foralls" [pe, .field (n : F)] h r h' cs →
      h' = h ∧ ∃ body : KExpr,
        uInstPisWith ((List.range n).map fun i => .fvar (d + i) (Γ (d + i))) E = some body ∧
        Tm κ (d + n) Γ h 0 body r
  | 0, d, E, pe, r, h, h', cs, _, hE, ev => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, hne, _, _, _, _⟩
    · exact ⟨rfl, E, rfl, by simpa using hE⟩
    · exact absurd rfl hne
  | n + 1, d, E, pe, r, h, h', cs, hn, hE, ev => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨hv, _, _, _⟩ | ⟨_, xb, _, _, _, _, ld, op, ev_rec, _⟩
    · exfalso
      have := nat_eq_of_field_eq_bounded (a := n + 1) (b := 0) (by omega) (by decide) (by simpa using hv)
      omega
    · obtain ⟨T, B, ℓ, rfl, _, hB, _⟩ := hE.forallE_of_load ld
      rw [evalBinOp_sub_succ n op] at ev_rec
      have hB_open : Tm κ (d + 1) Γ h 0 (B.instantiate1 (.fvar d (Γ d))) xb :=
        hB.open_body rfl (fun _ _ => rfl)
      obtain ⟨hh, body, hu, hbody⟩ := peel_n_foralls_tm_uInst_spec n (d + 1) (by omega) hB_open ev_rec
      refine ⟨hh, body, ?_, ?_⟩
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Function.comp_def, Nat.add_zero, uInstPisWith]
        have hmap : ((List.range n).map fun x => Expr.fvar (md := .anon) (d + (x + 1)) (Γ (d + (x + 1)))) =
            (List.range n).map fun i => Expr.fvar (md := .anon) ((d + 1) + i) (Γ ((d + 1) + i)) := by
          apply List.map_congr_left; intro x _
          have hx : d + (x + 1) = (d + 1) + x := by omega
          rw [hx]
        rw [hmap]
        exact hu
      · rwa [show d + (n + 1) = d + 1 + n by omega]

private theorem lvEqList_eval_eq :
    ∀ {us vs : List KLevel}, LvEqList us vs →
      us.length = vs.length ∧ ∀ φ : LevelParam → Nat, us.map (Level.eval φ) = vs.map (Level.eval φ)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | [], _ :: _, h => absurd (h fun _ => 0) (by simp [Ix.Kernel.Level.EvalEqList])
  | _ :: _, [], h => absurd (h fun _ => 0) (by simp [Ix.Kernel.Level.EvalEqList])
  | _ :: _, _ :: _, h => by
    obtain ⟨hl, hm⟩ := lvEqList_eval_eq (fun φ => (h φ).2)
    exact ⟨congrArg Nat.succ hl, fun φ => by simp [(h φ).1, hm φ]⟩

theorem exprSemEq_to_exprEqPW {e₁ e₂ : KExpr} (h : ExprSemEq e₁ e₂) : ExprEqPW e₁ e₂ := by
  induction h with
  | bvar => rfl
  | fvar => rfl
  | sort hu => exact hu
  | const hus =>
    obtain ⟨hl, hm⟩ := lvEqList_eval_eq hus
    exact ⟨rfl, hl, hm⟩
  | lit => rfl
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam hpw _ _ iht ihb => exact ⟨iht, ihb, fun _ => by rw [hpw]⟩
  | forallE hpw _ _ iht ihb => exact ⟨iht, ihb, fun _ => by rw [hpw]⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ ihe => exact ⟨rfl, rfl, ihe⟩

private theorem exprEqPW_instantiate1Lift {v₁ v₂ : KExpr} (hv : ExprEqPW v₁ v₂) :
    ∀ {b₁ b₂ : KExpr} (j : Nat), ExprEqPW b₁ b₂ →
      ExprEqPW (b₁.instantiate1Lift v₁ j) (b₂.instantiate1Lift v₂ j)
  | .bvar i, .bvar i', j, h => by
    have hi : i = i' := h; subst hi
    simp only [Expr.instantiate1Lift]
    split
    · exact exprEqPW_liftLooseBVars j 0 hv
    · split <;> rfl
  | .fvar _ _, .fvar _ _, _, h => h
  | .sort _, .sort _, _, h => h
  | .const _ _, .const _ _, _, h => h
  | .lit _, .lit _, _, h => h
  | .app _ _, .app _ _, j, ⟨hf, ha⟩ =>
    ⟨exprEqPW_instantiate1Lift hv j hf, exprEqPW_instantiate1Lift hv j ha⟩
  | .lam _ _ _, .lam _ _ _, j, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_instantiate1Lift hv j ht, exprEqPW_instantiate1Lift hv (j + 1) hb, hpw⟩
  | .forallE _ _ _, .forallE _ _ _, j, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_instantiate1Lift hv j ht, exprEqPW_instantiate1Lift hv (j + 1) hb, hpw⟩
  | .letE _ _ _ _, .letE _ _ _ _, j, ⟨ht, hval, hb⟩ =>
    ⟨exprEqPW_instantiate1Lift hv j ht, exprEqPW_instantiate1Lift hv j hval,
      exprEqPW_instantiate1Lift hv (j + 1) hb⟩
  | .proj _ _ _, .proj _ _ _, j, ⟨hs, hi, he⟩ =>
    ⟨hs, hi, exprEqPW_instantiate1Lift hv j he⟩

/-- Every `Tm` heap term has a `TmExact` twin agreeing up to `ExprEqPW`. -/
private theorem tm_to_tmExact_eqPW {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p : SourceValue F}
    (rep : Tm κ d Γ h k E p) :
    ∃ E_ex, ExprEqPW E E_ex ∧ TmExact κ d Γ h k E_ex p := by
  induction rep with
  | bvarLocal cell hs hi => exact ⟨.bvar _, rfl, .bvarLocal cell hs hi⟩
  | bvarFree cell hs hk hd => exact ⟨.fvar _ _, rfl, .bvarFree cell hs hk hd⟩
  | sort cell rl hu => exact ⟨.sort _, hu, .sort cell rl⟩
  | const cell ra rls hus =>
    obtain ⟨hl, hm⟩ := lvEqList_eval_eq hus
    exact ⟨.const _ _, ⟨rfl, hl, hm⟩, .const cell ra rls⟩
  | app cell _ _ ihf iha =>
    obtain ⟨Ef, hEf, rf⟩ := ihf
    obtain ⟨Ea, hEa, ra⟩ := iha
    exact ⟨.app Ef Ea, ⟨hEf, hEa⟩, .app cell rf ra⟩
  | lam cell _ _ rl iht ihb =>
    obtain ⟨Et, hEt, rt⟩ := iht
    obtain ⟨Eb, hEb, rb⟩ := ihb
    exact ⟨.lam Et Eb _, ⟨hEt, hEb, fun _ => rfl⟩, .lam cell rt rb rl⟩
  | forallE cell _ _ rl iht ihb =>
    obtain ⟨Et, hEt, rt⟩ := iht
    obtain ⟨Eb, hEb, rb⟩ := ihb
    exact ⟨.forallE Et Eb _, ⟨hEt, hEb, fun _ => rfl⟩, .forallE cell rt rb rl⟩
  | letE cell _ _ _ iht ihv ihb =>
    obtain ⟨Et, _, rt⟩ := iht
    obtain ⟨Ev, hEv, rv⟩ := ihv
    obtain ⟨Eb, hEb, rb⟩ := ihb
    exact ⟨instShift Ev 0 Eb, exprEqPW_instantiate1Lift hEv 0 hEb, .letE cell rt rv rb⟩
  | litNat cell rl hc => exact ⟨.lit _, rfl, .litNat cell rl hc⟩
  | litStr cell rb hs => exact ⟨.lit _, rfl, .litStr cell rb hs⟩
  | proj cell ra _ ihe =>
    obtain ⟨Ee, hEe, re⟩ := ihe
    exact ⟨.proj _ _ Ee, ⟨rfl, rfl, hEe⟩, .proj cell ra re⟩

/-- Every constant or projection head in `E` satisfies `KeyIn S κ` (ignoring `.fvar` types). -/
private def ExprConstAddrIn (S : _root_.Address → Prop) (κ : _root_.Address → KKey) : KExpr → Prop
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => True
  | .const k _ => KeyIn S κ k
  | .app f a => ExprConstAddrIn S κ f ∧ ExprConstAddrIn S κ a
  | .lam t b _ | .forallE t b _ => ExprConstAddrIn S κ t ∧ ExprConstAddrIn S κ b
  | .letE t v b _ => ExprConstAddrIn S κ t ∧ ExprConstAddrIn S κ v ∧ ExprConstAddrIn S κ b
  | .proj k _ e => KeyIn S κ k ∧ ExprConstAddrIn S κ e

private theorem exprConstAddrIn_liftLooseBVars {S : _root_.Address → Prop} {κ : _root_.Address → KKey} :
    ∀ {e : KExpr} {s c : Nat}, ExprConstAddrIn S κ e → ExprConstAddrIn S κ (e.liftLooseBVars s c)
  | .bvar _, _, _, _ => by unfold Expr.liftLooseBVars; split <;> trivial
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .lit _, _, _, _ => trivial
  | .const _ _, _, _, h => h
  | .app _ _, _, _, ⟨hf, ha⟩ => ⟨exprConstAddrIn_liftLooseBVars hf, exprConstAddrIn_liftLooseBVars ha⟩
  | .lam _ _ _, _, _, ⟨ht, hb⟩ | .forallE _ _ _, _, _, ⟨ht, hb⟩ =>
    ⟨exprConstAddrIn_liftLooseBVars ht, exprConstAddrIn_liftLooseBVars hb⟩
  | .letE _ _ _ _, _, _, ⟨ht, hv, hb⟩ =>
    ⟨exprConstAddrIn_liftLooseBVars ht, exprConstAddrIn_liftLooseBVars hv, exprConstAddrIn_liftLooseBVars hb⟩
  | .proj _ _ _, _, _, ⟨hk, he⟩ => ⟨hk, exprConstAddrIn_liftLooseBVars he⟩

private theorem exprConstAddrIn_instantiate1Lift {S : _root_.Address → Prop} {κ : _root_.Address → KKey}
    {v : KExpr} (hv : ExprConstAddrIn S κ v) :
    ∀ {b : KExpr} {j : Nat}, ExprConstAddrIn S κ b → ExprConstAddrIn S κ (b.instantiate1Lift v j)
  | .bvar _, _, _ => by
    unfold Expr.instantiate1Lift; split
    · exact exprConstAddrIn_liftLooseBVars hv
    · split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app _ _, _, ⟨hf, ha⟩ =>
    ⟨exprConstAddrIn_instantiate1Lift hv hf, exprConstAddrIn_instantiate1Lift hv ha⟩
  | .lam _ _ _, _, ⟨ht, hb⟩ | .forallE _ _ _, _, ⟨ht, hb⟩ =>
    ⟨exprConstAddrIn_instantiate1Lift hv ht, exprConstAddrIn_instantiate1Lift hv hb⟩
  | .letE _ _ _ _, _, ⟨ht, hval, hb⟩ =>
    ⟨exprConstAddrIn_instantiate1Lift hv ht, exprConstAddrIn_instantiate1Lift hv hval,
      exprConstAddrIn_instantiate1Lift hv hb⟩
  | .proj _ _ _, _, ⟨hk, he⟩ => ⟨hk, exprConstAddrIn_instantiate1Lift hv he⟩

private theorem tmExact_exprConstAddrIn {S : _root_.Address → Prop}
    {κ_src κ_full : _root_.Address → KKey}
    (hk_ok : ∀ a : Bytes.Address, κ_src (ixAddr a) ≠ unresolvedKey →
      KeyIn S κ_full (κ_src (ixAddr a)))
    {d : Nat} {Γ : Nat → KExpr} {h : Heap F} {k : Nat} {E : KExpr} {p : SourceValue F}
    (rep : TmExact κ_src d Γ h k E p) : ExprConstAddrIn S κ_full E := by
  induction rep with
  | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ | litNat _ _ _ | litStr _ _ _ => trivial
  | @const _ _ _ _ a _ res _ _ _ => exact hk_ok a res.ne
  | app _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ ihv ihb => exact exprConstAddrIn_instantiate1Lift ihv ihb
  | @proj _ _ _ _ a _ _ res _ _ _ _ ihe => exact ⟨hk_ok a res.ne, ihe⟩

private theorem addrIn_substHolesConcrete {S : _root_.Address → Prop} {κ : _root_.Address → KKey}
    {nP hi loc : Nat} {targets : List KExpr}
    (hts : ∀ t ∈ targets, AddrIn S κ t) :
    ∀ (k : Nat) {e : KExpr}, ExprConstAddrIn S κ e → e.fvarsBelow (hi + loc) →
      AddrIn S κ (substHolesConcrete nP hi targets loc k e)
  | _, .bvar _, _, _ | _, .sort _, _, _ | _, .lit _, _, _ => trivial
  | k, .fvar idx _, _, hfv => by
    have hlt : idx < hi + loc := hfv
    simp only [substHolesConcrete]
    split
    · trivial
    · split
      · refine addrIn_liftLooseBVars (k + loc) ?_
        rw [List.getD_eq_getElem?_getD]
        cases hg : targets[idx - nP]? with
        | none => trivial
        | some t => exact hts t (List.mem_of_getElem? hg)
      · trivial
  | _, .const _ _, h, _ => h
  | k, .app _ _, ⟨hf, ha⟩, ⟨hff, hfa⟩ =>
    ⟨addrIn_substHolesConcrete hts k hf hff, addrIn_substHolesConcrete hts k ha hfa⟩
  | k, .lam _ _ _, ⟨ht, hb⟩, ⟨hft, hfb⟩ | k, .forallE _ _ _, ⟨ht, hb⟩, ⟨hft, hfb⟩ =>
    ⟨addrIn_substHolesConcrete hts k ht hft, addrIn_substHolesConcrete hts (k + 1) hb hfb⟩
  | k, .letE _ _ _ _, ⟨ht, hv, hb⟩, ⟨hft, hfv, hfb⟩ =>
    ⟨addrIn_substHolesConcrete hts k ht hft, addrIn_substHolesConcrete hts k hv hfv,
      addrIn_substHolesConcrete hts (k + 1) hb hfb⟩
  | k, .proj _ _ _, ⟨hk, he⟩, hfe => ⟨hk, addrIn_substHolesConcrete hts k he hfe⟩

/-- Reinterpret `TmExact κ_src nP Γ h k E p` as an open exact term at opening depth `0` under
`Core.keyOf t`, closing its `nP` parameter fvars to local bvars (`substHolesConcrete nP nP [] 0 k E`). -/
private theorem tmExact_close_to_open {κ_src : _root_.Address → KKey} {t : Ix.Kernel.RoleTable}
    (hkey : ∀ a, κ_src a ≠ unresolvedKey → κ_src a = Core.keyOf t a)
    {nP : Nat} {Γ : Nat → KExpr} {h : Heap F} {k : Nat} {E : KExpr} {p : SourceValue F}
    (rep : TmExact κ_src nP Γ h k E p) :
    TmExact (Core.keyOf t) 0 ghost0 h (k + nP) (substHolesConcrete nP nP [] 0 k E) p := by
  induction rep with
  | bvarLocal cell hs hi =>
    exact .bvarLocal cell hs (by omega)
  | @bvarFree k₀ addr iv cell hs hk hd =>
    have hfv_lt : fvIdx nP k₀ (ZMod.val iv) < nP := by unfold fvIdx; omega
    have hidx : k₀ + 0 + (nP - 1 - fvIdx nP k₀ (ZMod.val iv)) = ZMod.val iv := by unfold fvIdx; omega
    simp only [substHolesConcrete, hfv_lt, ↓reduceIte, hidx]
    exact .bvarLocal cell hs (by omega)
  | sort cell rl => exact .sort cell rl
  | @const k₀ addr ap lsp a ls res cell ra rls =>
    have hkeq : κ_src (ixAddr a) = Core.keyOf t (ixAddr a) := hkey _ res.ne
    simp only [substHolesConcrete, hkeq]
    exact .const cell ra rls
  | app cell _ _ ihf iha => exact .app cell ihf iha
  | lam cell _ _ rl iht ihb =>
    exact .lam cell iht (by simpa [Nat.add_assoc, Nat.add_comm 1 nP] using ihb) rl
  | forallE cell _ _ rl iht ihb =>
    exact .forallE cell iht (by simpa [Nat.add_assoc, Nat.add_comm 1 nP] using ihb) rl
  | @letE k₀ addr tp vp bp T V B cell _ _ _ iht ihv ihb =>
    have h1 := substHolesConcrete_instantiate1Lift (md := .anon) nP nP [] 0 V B k₀ 0
    simp only [Nat.add_zero] at h1
    rw [h1]
    exact .letE cell iht ihv (by simpa [Nat.add_assoc, Nat.add_comm 1 nP] using ihb)
  | litNat cell rl hc => exact .litNat cell rl hc
  | litStr cell rb hs => exact .litStr cell rb hs
  | @proj k₀ addr ap ep a iv E' res _ cell ra _ ihe =>
    have hkeq : κ_src (ixAddr a) = Core.keyOf t (ixAddr a) := hkey _ res.ne
    simp only [substHolesConcrete, hkeq]
    exact .proj cell ra ihe

/-- `KernelModeled::bvars_desc(top, n)` builds `[.bvar (top - 1), …, .bvar (top - n)]` as `TmOExact`. -/
private theorem bvars_desc_tmOExact_spec {κ : _root_.Address → KKey} :
    ∀ (n top : Nat) {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
      n ≤ top → top < 4611686018427387904 →
      ObsFn W "KernelModeled::bvars_desc" [.field (top : F), .field (n : F)] h r h' cs →
      RepList kexprListEnum (TmOExact κ) h' (bvarsDesc top n) r
  | 0, top, h, h', r, cs, _, _, ev => by
    match Obs.«KernelModeled::bvars_desc».obs ev with
    | .n0 _ hr hh' _ => subst hr hh'; exact .nil (by simp [kexprListEnum])
    | .other _ _ _ _ _ _ _ hne .. => exact absurd rfl hne
  | n + 1, top, h, h', r, cs, hle, htop, ev => by
    match Obs.«KernelModeled::bvars_desc».obs ev with
    | .n0 h0 .. =>
      exfalso
      have := nat_eq_of_field_eq_bounded (a := n + 1) (b := 0) (by omega) (by decide) (by simpa using h0)
      omega
    | .other v_tl m1 v_b m2 cs1 v_t1 v_n1 _ hr hh' hm1 op_b op_t op_n ev_rec hc =>
      subst hr hh' hm1 hc
      have hvb : v_b = .field ((top - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op_b
      have hvt : v_t1 = .field ((top - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op_t
      have hvn : v_n1 = .field (n : F) := evalBinOp_sub_succ n op_n
      subst hvb hvt hvn
      have htl := bvars_desc_tmOExact_spec (κ := κ) n (top - 1) (by omega) (by omega) ev_rec
      have e_rec : Heap.Extends (h ++ [.construct kexprEnum "BVar" [.field ((top - 1 : Nat) : F)]])
          (m2 ++ [.construct kexprListEnum "Cons" [.ptr (.enum kexprEnum) h.length, v_tl]]) :=
        ev_rec.heap_extends.trans (Heap.Extends.snoc _ _)
      have hval_b : ZMod.val ((top - 1 : Nat) : F) = top - 1 :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : top - 1 < 4611686018427387904) (by decide))
      have hb_tm : TmOExact κ (m2 ++ [.construct kexprListEnum "Cons" [.ptr (.enum kexprEnum) h.length, v_tl]])
          (.bvar (top - 1)) (.ptr (.enum kexprEnum) h.length) := by
        refine ⟨top, ?_⟩
        have hcell : (m2 ++ [.construct kexprListEnum "Cons" [.ptr (.enum kexprEnum) h.length, v_tl]])[h.length]? =
            some (.construct kexprEnum "BVar" [.field ((top - 1 : Nat) : F)]) :=
          e_rec.getElem?_eq (by simp [kexprEnum])
        have h0 : TmExact κ 0 ghost0 _ top (.bvar (ZMod.val ((top - 1 : Nat) : F))) (.ptr (.enum kexprEnum) h.length) :=
          .bvarLocal hcell (by rw [hval_b]; omega) (by rw [hval_b]; omega)
        rwa [hval_b] at h0
      exact .cons (by simp [kexprListEnum]) hb_tm
        (tmOExactList_mono (Heap.Extends.snoc _ _) htl)

/-- `KernelWhnf::apply_spine` on `TmOExact` (without requiring `NotLet` on the head). -/
private theorem apply_spine_tmOExact {κ : _root_.Address → KKey} :
    ∀ {Sp : List KExpr} {H : KExpr} {xh xsp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      TmOExact κ h H xh →
      RepList kexprListEnum (TmOExact κ) h Sp xsp →
      ObsFn W "KernelWhnf::apply_spine" [xh, xsp] h r h' cs →
      TmOExact κ h' (Expr.mkAppN H Sp) r := by
  intro Sp
  induction Sp with
  | nil =>
    intro H xh xsp r h h' cs hH hSp ev
    rcases Obs.«KernelWhnf::apply_spine».obs ev with ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, ld, _, _, _⟩
    · exact hH
    · exact absurd (RepList.cons_of_load hSp ld).choose_spec.choose_spec.1 (by simp)
  | cons A As ih =>
    intro H xh xsp r h h' cs hH hSp ev
    rcases Obs.«KernelWhnf::apply_spine».obs ev with ⟨ld, _, _, _⟩ | ⟨xa, xrest, _, _, ld, hm, ev', _⟩
    · exact absurd (RepList.nil_of_load hSp ld) (by simp)
    · obtain ⟨A', As', hcons, hA, hAs⟩ := RepList.cons_of_load hSp ld
      injection hcons with h1 h2; subst h1 h2; subst hm
      have ext : Heap.Extends h (h ++ [.construct kexprEnum "App" [xh, xa]]) := Heap.Extends.snoc _ _
      obtain ⟨k1, r1⟩ := hH
      obtain ⟨k2, r2⟩ := hA
      have happ : TmOExact κ (h ++ [.construct kexprEnum "App" [xh, xa]]) (.app H A)
          (.ptr (.enum kexprEnum) h.length) :=
        ⟨max k1 k2, .app (by simp [kexprEnum])
          (tmExact_depth_le (r1.mono ext) _ (Nat.le_max_left _ _))
          (tmExact_depth_le (r2.mono ext) _ (Nat.le_max_right _ _))⟩
      exact ih happ (tmOExactList_mono ext hAs) ev'

private theorem subst_holes_concrete_tmExact_aux
    {κ_src : _root_.Address → KKey} {t : Ix.Kernel.RoleTable}
    {nP hi loc : Nat} {Γ : Nat → KExpr} {targets_ex : List KExpr}
    {x_hole_vals : SourceValue F} {h₀ : Heap F}
    (hkey : ∀ a, κ_src a ≠ unresolvedKey → κ_src a = Core.keyOf t a)
    (hnP_le : nP ≤ hi) (hhi_loc_lt : hi + loc < 144115188075855872)
    (ht_len : targets_ex.length = hi - nP)
    (hvals₀ : RepList kexprListEnum (TmOExact (Core.keyOf t)) h₀ targets_ex.reverse x_hole_vals)
    {k : Nat} {E_ex : KExpr} {p : SourceValue F}
    (hE : TmExact κ_src (hi + loc) Γ h₀ k E_ex p) :
    ∀ {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      (∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) p d → k + d < 2 ^ 39) →
      IxVM.Consistency.Bounded cs →
      ObsFn W "KernelModeled::subst_holes_concrete"
        [p, .field ((hi - nP : Nat) : F), x_hole_vals, .field ((k + loc : Nat) : F)] h r h' cs →
      TmOExact (Core.keyOf t) h' (substHolesConcrete nP hi targets_ex loc k E_ex) r := by
  induction hE with
  | @bvarLocal k₀ addr iv cell hsm hi_lt =>
    intro h h' r cs hext hdesc _ ev
    have hk_lt : k₀ < 2 ^ 39 := by simpa using hdesc 0 (.here cell (by simp [Value.type, kexprEnum]))
    have hloc_lt : k₀ + loc < 4611686018427387904 := by omega
    have hval_loc : ZMod.val ((k₀ + loc : Nat) : F) = k₀ + loc :=
      ZMod.val_natCast_of_lt (Nat.lt_trans hloc_lt (by decide))
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .BVar_n1 x_j m1 cs1 ld ev_lt hr hh' hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1; injection h1 with hxj _; subst hxj
      exact ⟨k₀, .bvarLocal (ev_lt.heap_extends.getElem?_eq (hext.getElem?_eq cell)) hsm hi_lt⟩
    | .BVar_other_n1 x_j v1 _ _ _ _ _ _ _ _ _ _ ld ev_lt hne ..
    | .BVar_other_other x_j v1 _ _ _ _ _ _ _ ld ev_lt hne .. =>
      exfalso
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1; injection h1 with hxj _; subst hxj
      obtain ⟨a1, b1, ha1, hb1, _, _, hres, _⟩ := Lib.less_than_fields_spec ev_lt
      rcases Value.field.inj ha1 with rfl; rcases Value.field.inj hb1 with rfl
      rw [hval_loc] at hres
      have hlt : ZMod.val iv < k₀ + loc := by omega
      simp only [hlt, ↓reduceIte] at hres
      exact hne hres
    | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld .. | .App _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @bvarFree k₀ addr iv cell hsm hk hd =>
    intro h h' r cs hext hdesc hbd ev
    have hk_lt : k₀ < 2 ^ 39 := by simpa using hdesc 0 (.here cell (by simp [Value.type, kexprEnum]))
    have hloc_lt : k₀ + loc < 4611686018427387904 := by omega
    have hsum_lt : k₀ + loc + (hi - nP) < 4611686018427387904 := by omega
    have hval_loc : ZMod.val ((k₀ + loc : Nat) : F) = k₀ + loc :=
      ZMod.val_natCast_of_lt (Nat.lt_trans hloc_lt (by decide))
    have hval_sum : ZMod.val ((k₀ + loc + (hi - nP) : Nat) : F) = k₀ + loc + (hi - nP) :=
      ZMod.val_natCast_of_lt (Nat.lt_trans hsum_lt (by decide))
    let idx := fvIdx (hi + loc) k₀ (ZMod.val iv)
    have hidx_def : idx = hi + loc - 1 - (ZMod.val iv - k₀) := rfl
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .BVar_n1 x_j m1 cs1 ld ev_lt hr hh' hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1; injection h1 with hxj _; subst hxj
      obtain ⟨a1, b1, ha1, hb1, _, _, hres, _⟩ := Lib.less_than_fields_spec ev_lt
      rcases Value.field.inj ha1 with rfl; rcases Value.field.inj hb1 with rfl
      rw [hval_loc] at hres
      have hlt_loc : ZMod.val iv < k₀ + loc := by
        by_contra hge
        simp only [hge, ↓reduceIte] at hres
        exact absurd (Value.field.inj hres) one_ne_zero
      have h1 : ¬ (idx < nP) := by omega
      have h2 : ¬ (idx < hi) := by omega
      have h3 : idx < hi + loc := by omega
      have hbv : k₀ + (hi + loc - 1 - idx) = ZMod.val iv := by omega
      dsimp only [idx] at h1 h2 h3 hbv
      simp only [substHolesConcrete, h1, h2, h3, ↓reduceIte, hbv]
      exact ⟨k₀ + loc, .bvarLocal (ev_lt.heap_extends.getElem?_eq (hext.getElem?_eq cell)) hsm hlt_loc⟩
    | .BVar_other_n1 x_j v1 m1 cs1 m2 cs2 v_sum cs_lift v_lk m_lk cs_lk v_sub
        ld ev_lt1 hne1 op_sum ev_lt2 op_sub ev_lk ev_lift hc =>
      subst hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1; injection h1 with hxj _; subst hxj
      obtain ⟨a1, b1, ha1, hb1, _, _, hres1, _⟩ := Lib.less_than_fields_spec ev_lt1
      rcases Value.field.inj ha1 with rfl; rcases Value.field.inj hb1 with rfl
      rw [hval_loc] at hres1
      have hge_loc : k₀ + loc ≤ ZMod.val iv := by
        by_contra hlt; push Not at hlt
        simp only [hlt, ↓reduceIte] at hres1
        exact hne1 hres1
      have hvsum : v_sum = .field ((k₀ + loc + (hi - nP) : Nat) : F) :=
        evalBinOp_add_nat (k₀ + loc) (hi - nP) op_sum
      subst hvsum
      obtain ⟨a2, b2, ha2, hb2, _, _, hres2, _⟩ := Lib.less_than_fields_spec ev_lt2
      rcases Value.field.inj ha2 with rfl; rcases Value.field.inj hb2 with rfl
      rw [hval_sum] at hres2
      have hlt_sum : ZMod.val iv < k₀ + loc + (hi - nP) := by
        by_contra hge
        simp only [hge, ↓reduceIte] at hres2
        exact absurd (Value.field.inj hres2) one_ne_zero
      have hiv_cast : (.field iv : SourceValue F) = .field ((ZMod.val iv : Nat) : F) := by
        simp [ZMod.natCast_zmod_val]
      rw [hiv_cast] at op_sub
      have hvsub : v_sub = .field ((ZMod.val iv - (k₀ + loc) : Nat) : F) :=
        evalBinOp_sub_nat hge_loc op_sub
      subst hvsub
      have e_lk_in : Heap.Extends h₀ m2 :=
        hext.trans (ev_lt1.heap_extends.trans ev_lt2.heap_extends)
      have hvals_m2 := tmOExactList_mono e_lk_in hvals₀
      obtain ⟨⟨tgt, htgt_get, htgt_rep⟩, hm_lk⟩ :=
        Lib.Lists.lookup_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
          (R := TmOExact (Core.keyOf t))
          (by rw [Obs.Names.«Lists::lookup<&KernelTypes::KExprNode>».symbol]; exact ev_lk)
          (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hvals_m2)
      subst hm_lk
      have hval_sub : ZMod.val ((ZMod.val iv - (k₀ + loc) : Nat) : F) = ZMod.val iv - (k₀ + loc) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : ZMod.val iv - (k₀ + loc) < 4611686018427387904) (by decide))
      rw [hval_sub] at htgt_get
      have h1 : ¬ (idx < nP) := by omega
      have h2 : idx < hi := by omega
      have hrev : targets_ex.reverse[ZMod.val iv - (k₀ + loc)]? = targets_ex[idx - nP]? := by
        rw [List.getElem?_reverse (by omega)]
        congr 1; omega
      rw [hrev] at htgt_get
      have htgt_getD : targets_ex.getD (idx - nP) (.sort .zero) = tgt := by
        rw [List.getD_eq_getElem?_getD, htgt_get]; rfl
      have hbd_lift : IxVM.Consistency.Bounded cs_lift :=
        bounded_sub hbd (fun cl hcl => by simp [hcl])
      have hlift := expr_lift_tmOExact hloc_lt (by decide : (0 : Nat) < 4611686018427387904)
        hbd_lift htgt_rep (by simpa using ev_lift)
      dsimp only [idx] at h1 h2 htgt_getD
      simp only [substHolesConcrete, h1, h2, ↓reduceIte, htgt_getD]
      exact hlift
    | .BVar_other_other x_j v1 m1 cs1 v2 m2 cs2 v_sum v_sub ld ev_lt1 hne1 op_sum ev_lt2 hne2
        hr hh' op_sub hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1; injection h1 with hxj _; subst hxj
      obtain ⟨a1, b1, ha1, hb1, _, _, hres1, _⟩ := Lib.less_than_fields_spec ev_lt1
      rcases Value.field.inj ha1 with rfl; rcases Value.field.inj hb1 with rfl
      rw [hval_loc] at hres1
      have hge_loc : k₀ + loc ≤ ZMod.val iv := by
        by_contra hlt; push Not at hlt
        simp only [hlt, ↓reduceIte] at hres1
        exact hne1 hres1
      have hvsum : v_sum = .field ((k₀ + loc + (hi - nP) : Nat) : F) :=
        evalBinOp_add_nat (k₀ + loc) (hi - nP) op_sum
      subst hvsum
      obtain ⟨a2, b2, ha2, hb2, _, _, hres2, _⟩ := Lib.less_than_fields_spec ev_lt2
      rcases Value.field.inj ha2 with rfl; rcases Value.field.inj hb2 with rfl
      rw [hval_sum] at hres2
      have hge_sum : k₀ + loc + (hi - nP) ≤ ZMod.val iv := by
        by_contra hlt; push Not at hlt
        simp only [hlt, ↓reduceIte] at hres2
        exact hne2 hres2
      have hiv_cast : (.field iv : SourceValue F) = .field ((ZMod.val iv : Nat) : F) := by
        simp [ZMod.natCast_zmod_val]
      rw [hiv_cast] at op_sub
      have hvsub : v_sub = .field ((ZMod.val iv - (hi - nP) : Nat) : F) :=
        evalBinOp_sub_nat (by omega) op_sub
      subst hvsub
      have h1 : idx < nP := by omega
      have hbv : k₀ + loc + (nP - 1 - idx) = ZMod.val iv - (hi - nP) := by omega
      dsimp only [idx] at h1 hbv
      simp only [substHolesConcrete, h1, ↓reduceIte, hbv]
      have hval_b : ZMod.val ((ZMod.val iv - (hi - nP) : Nat) : F) = ZMod.val iv - (hi - nP) :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : ZMod.val iv - (hi - nP) < 4611686018427387904) (by decide))
      let m_out := m2 ++ [.construct kexprEnum "BVar" [.field ((ZMod.val iv - (hi - nP) : Nat) : F)]]
      have h0 : TmExact (Core.keyOf t) 0 ghost0 m_out (ZMod.val iv - (hi - nP) + 1)
          (.bvar (ZMod.val ((ZMod.val iv - (hi - nP) : Nat) : F)))
          (.ptr (.enum kexprEnum) m2.length) :=
        .bvarLocal (by simp [m_out, kexprEnum]) (by rw [hval_b]; omega) (by rw [hval_b]; omega)
      rw [hval_b] at h0
      exact ⟨ZMod.val iv - (hi - nP) + 1, by simpa [m_out, kexprEnum] using h0⟩
    | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld .. | .App _ _ _ _ _ _ _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | sort cell rl =>
    intro h h' r cs hext _ _ ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Srt _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨0, .sort (hext.getElem?_eq cell) (repKLevel_heapMono₂ hext rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Lit _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @const k₀ addr ap lsp a ls res cell ra rls =>
    intro h h' r cs hext _ _ ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Const _ _ _ hr hh' _ =>
      subst hr hh'
      have hkeq : κ_src (ixAddr a) = Core.keyOf t (ixAddr a) := hkey _ res.ne
      simp only [substHolesConcrete, hkeq]
      exact ⟨0, .const (hext.getElem?_eq cell)
        (Bytes.repAddressRef_heapMono₂ addrTy hext ra)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ hext rls)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Lit _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | litNat cell rl hc =>
    intro h h' r cs hext _ _ ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Lit _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨0, .litNat (hext.getElem?_eq cell)
        (repList_heapMono₂ limbListEnum (fun _ _ _ _ _ h => h) hext rl) hc⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | litStr cell rb hs =>
    intro h h' r cs hext _ _ ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Lit _ _ hr hh' _ =>
      subst hr hh'
      exact ⟨0, .litStr (hext.getElem?_eq cell)
        (repList_heapMono₂ byteListEnum (fun _ _ _ _ _ h => h) hext rb) hs⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @app k₀ addr fp ap Ef Ea cell _ _ ihf iha =>
    intro h h' r cs hext hdesc hbd ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .App x_f x_a vf va m1 cs1 m2 cs2 ld hr hh' ev1 ev2 hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxf h1; injection h1 with hxa _; subst hxf hxa
      have hdesc_f : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) fp d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_a : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) ap d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨k1, rf⟩ := ihf hext hdesc_f (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev1
      obtain ⟨k2, ra⟩ := iha (hext.trans ev1.heap_extends) hdesc_a
        (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev2
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "App" [vf, va]]) := Heap.Extends.snoc _ _
      exact ⟨max k1 k2, .app (by simp [kexprEnum])
        (tmExact_depth_le (rf.mono (ev2.heap_extends.trans esnoc)) _ (Nat.le_max_left _ _))
        (tmExact_depth_le (ra.mono esnoc) _ (Nat.le_max_right _ _))⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld ..
    | .Lam _ _ _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @lam k₀ addr tp bp lp T B ℓ cell _ _ rl iht ihb =>
    intro h h' r cs hext hdesc hbd ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Lam x_t x_b x_bl vt vb m1 cs1 m2 cs2 v_l1 ld hr hh' ev1 op_l1 ev2 hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxb h1; injection h1 with hxl _; subst hxt hxb hxl
      have hvl1 : v_l1 = .field (((k₀ + 1) + loc : Nat) : F) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 loc] using evalBinOp_add_nat (k₀ + loc) 1 op_l1
      subst hvl1
      have hdesc_t : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) tp d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) bp d → (k₀ + 1) + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨k1, rt⟩ := iht hext hdesc_t (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev1
      obtain ⟨k2, rb⟩ := ihb (hext.trans ev1.heap_extends) hdesc_b
        (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev2
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "Lam" [vt, vb, lp]]) := Heap.Extends.snoc _ _
      exact ⟨max k1 k2, .lam (by simp [kexprEnum])
        (tmExact_depth_le (rt.mono (ev2.heap_extends.trans esnoc)) _ (Nat.le_max_left _ _))
        (tmExact_depth_le (rb.mono esnoc) _ (by omega))
        (repKLevel_heapMono₂ (hext.trans (ev1.heap_extends.trans (ev2.heap_extends.trans esnoc))) rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Forall _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @forallE k₀ addr tp bp lp T B ℓ cell _ _ rl iht ihb =>
    intro h h' r cs hext hdesc hbd ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Forall x_t x_b x_bl vt vb m1 cs1 m2 cs2 v_l1 ld hr hh' ev1 op_l1 ev2 hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxb h1; injection h1 with hxl _; subst hxt hxb hxl
      have hvl1 : v_l1 = .field (((k₀ + 1) + loc : Nat) : F) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 loc] using evalBinOp_add_nat (k₀ + loc) 1 op_l1
      subst hvl1
      have hdesc_t : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) tp d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) bp d → (k₀ + 1) + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨k1, rt⟩ := iht hext hdesc_t (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev1
      obtain ⟨k2, rb⟩ := ihb (hext.trans ev1.heap_extends) hdesc_b
        (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev2
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprEnum "Forall" [vt, vb, lp]]) := Heap.Extends.snoc _ _
      exact ⟨max k1 k2, .forallE (by simp [kexprEnum])
        (tmExact_depth_le (rt.mono (ev2.heap_extends.trans esnoc)) _ (Nat.le_max_left _ _))
        (tmExact_depth_le (rb.mono esnoc) _ (by omega))
        (repKLevel_heapMono₂ (hext.trans (ev1.heap_extends.trans (ev2.heap_extends.trans esnoc))) rl)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @letE k₀ addr tp vp bp T V B cell _ _ _ iht ihv ihb =>
    intro h h' r cs hext hdesc hbd ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Let x_t x_v x_b vt vv vb m1 cs1 m2 cs2 m3 cs3 v_l1 ld hr hh' ev1 ev2 op_l1 ev3 hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxt h1; injection h1 with hxv h1; injection h1 with hxb _; subst hxt hxv hxb
      have hvl1 : v_l1 = .field (((k₀ + 1) + loc : Nat) : F) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 loc] using evalBinOp_add_nat (k₀ + loc) 1 op_l1
      subst hvl1
      have hdesc_t : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) tp d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_v : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) vp d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      have hdesc_b : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) bp d → (k₀ + 1) + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨k1, rt⟩ := iht hext hdesc_t (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev1
      obtain ⟨k2, rv⟩ := ihv (hext.trans ev1.heap_extends) hdesc_v
        (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev2
      obtain ⟨k3, rb⟩ := ihb (hext.trans (ev1.heap_extends.trans ev2.heap_extends)) hdesc_b
        (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev3
      have esnoc : Heap.Extends m3 (m3 ++ [.construct kexprEnum "Let" [vt, vv, vb]]) := Heap.Extends.snoc _ _
      have h1 := substHolesConcrete_instantiate1Lift (md := .anon) nP hi targets_ex loc V B k₀ 0
      simp only [Nat.add_zero] at h1
      rw [h1]
      exact ⟨max (max k1 k2) k3, .letE (by simp [kexprEnum])
        (tmExact_depth_le (rt.mono (ev2.heap_extends.trans (ev3.heap_extends.trans esnoc))) _ (by omega))
        (tmExact_depth_le (rv.mono (ev3.heap_extends.trans esnoc)) _ (by omega))
        (tmExact_depth_le (rb.mono esnoc) _ (by omega))⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Proj _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld
  | @proj k₀ addr ap ep a iv E' res _ cell ra _ ihe =>
    intro h h' r cs hext hdesc hbd ev
    match Obs.«KernelModeled::subst_holes_concrete».obs ev with
    | .Proj x_s x_i x_e1 ve1 m1 cs1 ld hr hh' ev1 hc =>
      subst hr hh' hc
      have hld := loadValue_enum_cell (hext.getElem?_eq cell)
      rw [hld] at ld; injection ld with h1; injection h1 with _ _ h1
      injection h1 with hxs h1; injection h1 with hxi h1; injection h1 with hxe _; subst hxs hxi hxe
      have hdesc_e : ∀ d, RomBound.HeapDescent h₀ (.enum kexprEnum) ep d → k₀ + d < 2 ^ 39 :=
        fun d hd => by have := hdesc (d + 1) (.down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hd); omega
      obtain ⟨k1, re⟩ := ihe hext hdesc_e (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev1
      have esnoc : Heap.Extends m1 (m1 ++ [.construct kexprEnum "Proj" [ap, .field iv, ve1]]) := Heap.Extends.snoc _ _
      have hkeq : κ_src (ixAddr a) = Core.keyOf t (ixAddr a) := hkey _ res.ne
      simp only [substHolesConcrete, hkeq]
      exact ⟨k1, .proj (by simp [kexprEnum])
        (Bytes.repAddressRef_heapMono₂ addrTy (hext.trans (ev1.heap_extends.trans esnoc)) ra)
        (re.mono esnoc)⟩
    | .BVar_n1 _ _ _ ld .. | .BVar_other_n1 _ _ _ _ _ _ _ _ _ _ _ _ ld ..
    | .BVar_other_other _ _ _ _ _ _ _ _ _ ld .. | .Srt _ ld .. | .Lit _ ld .. | .Const _ _ ld ..
    | .App _ _ _ _ _ _ _ _ ld .. | .Lam _ _ _ _ _ _ _ _ _ _ ld ..
    | .Forall _ _ _ _ _ _ _ _ _ _ ld .. | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      rw [loadValue_enum_cell (hext.getElem?_eq cell)] at ld; simp at ld

/-- `KernelModeled::subst_holes_concrete` on a `Tm cS₀.κ (hi + loc) Γ h 0 E p` term: produces
an open exact term `E_conc` (`TmOExact (Core.keyOf cS₀.t)`) `ExprEqPW`-aligned with
`substHolesConcrete nP hi targets loc 0 E` and preserving `AddrIn`. -/
private theorem subst_holes_concrete_tm_spec
    {cS₀ : ScopedCtx} {S : _root_.Address → Prop}
    {nP hi loc : Nat} {Γ : Nat → KExpr} {targets targets_ex : List KExpr}
    {E : KExpr} {p x_hole_vals r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnP_le : nP ≤ hi) (hhi_loc_lt : hi + loc < 144115188075855872)
    (ht_len : targets_ex.length = hi - nP)
    (hts_eq : ∀ i < hi - nP, ExprEqPW (targets.getD i (.sort .zero)) (targets_ex.getD i (.sort .zero)))
    (haddr_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn S (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (hts_addr : ∀ t ∈ targets_ex, AddrIn S (Core.keyOf cS₀.t) t)
    (hvals : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h targets_ex.reverse x_hole_vals)
    (hE : Tm cS₀.κ (hi + loc) Γ h 0 E p)
    (hdesc : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) p d → d < 2 ^ 39)
    (hbd : IxVM.Consistency.Bounded cs)
    (ev : ObsFn W "KernelModeled::subst_holes_concrete"
      [p, .field ((hi - nP : Nat) : F), x_hole_vals, .field (loc : F)] h r h' cs) :
    ∃ E_conc : KExpr,
      ExprEqPW (substHolesConcrete nP hi targets loc 0 E) E_conc ∧
      TmOExact (Core.keyOf cS₀.t) h' E_conc r ∧
      AddrIn S (Core.keyOf cS₀.t) E_conc := by
  obtain ⟨E_ex, hE_eq, hE_ex⟩ := tm_to_tmExact_eqPW hE
  have htm_conc := subst_holes_concrete_tmExact_aux (t := cS₀.t)
    (fun a ha => cS₀.key_eq ha) hnP_le hhi_loc_lt ht_len hvals hE_ex
    (Heap.Extends.refl h) (fun d hd => by simpa using hdesc d hd) hbd (by simpa using ev)
  refine ⟨substHolesConcrete nP hi targets_ex loc 0 E_ex,
    exprEqPW_substHolesConcrete hts_eq 0 hE_eq, htm_conc, ?_⟩
  refine addrIn_substHolesConcrete hts_addr 0 ?_ (tm_fvarsBelow hE_ex.toTm)
  exact tmExact_exprConstAddrIn (fun a ha => by rw [cS₀.key_eq ha]; exact haddr_κ₀ a ha) hE_ex

/-- `KernelModeled::subst_holes_list` on a `Tm cS₀.κ hi Γ h 0` list of parameter arguments. -/
private theorem subst_holes_list_tm_spec
    {cS₀ : ScopedCtx} {S : _root_.Address → Prop}
    {nP hi : Nat} {Γ : Nat → KExpr} {targets targets_ex : List KExpr}
    {x_hole_vals : SourceValue F}
    (hnP_le : nP ≤ hi) (hhi_lt : hi < 144115188075855872)
    (ht_len : targets_ex.length = hi - nP)
    (hts_eq : ∀ i < hi - nP, ExprEqPW (targets.getD i (.sort .zero)) (targets_ex.getD i (.sort .zero)))
    (haddr_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn S (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (hts_addr : ∀ t ∈ targets_ex, AddrIn S (Core.keyOf cS₀.t) t) :
    ∀ {es : List KExpr} {x_es r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h targets_ex.reverse x_hole_vals →
      RepList kexprListEnum (fun hp A p => Tm cS₀.κ hi Γ hp 0 A p) h es x_es →
      IxVM.Consistency.Bounded cs →
      ObsFn W "KernelModeled::subst_holes_list"
        [x_es, .field ((hi - nP : Nat) : F), x_hole_vals] h r h' cs →
      ∃ es_conc : List KExpr,
        es_conc.length = es.length ∧
        (∀ i < es.length, ExprEqPW
          (substHolesConcrete nP hi targets 0 0 (es.getD i (.sort .zero)))
          (es_conc.getD i (.sort .zero))) ∧
        (∀ e ∈ es_conc, AddrIn S (Core.keyOf cS₀.t) e) ∧
        RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h' es_conc r := by
  intro es
  induction es with
  | nil =>
    intro x_es r h h' cs _ hes _ ev
    match Obs.«KernelModeled::subst_holes_list».obs ev with
    | .Nil _ hr hh' _ =>
      subst hr hh'
      exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), .nil (by simp [kexprListEnum])⟩
    | .Cons _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hes ld).choose_spec.choose_spec.1 (by simp)
  | cons e rest ih =>
    intro x_es r h h' cs hvals hes hbd ev
    match Obs.«KernelModeled::subst_holes_list».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hes ld) (by simp)
    | .Cons xe xrest ve vrest m1 cs1 m2 cs2 ld hr hh' ev1 ev2 hc =>
      subst hr hh' hc
      obtain ⟨e', rest', hcons, he_rep, hrest_rep⟩ := RepList.cons_of_load hes ld
      injection hcons with he' hrest'; subst he' hrest'
      have hdesc : ∀ d, RomBound.HeapDescent h (.enum kexprEnum) xe d → d < 2 ^ 39 := fun d hd =>
        RomBound.bounded_descent_lt hbd (List.mem_cons_self ..) (List.mem_cons_self ..) hd
      have hbd1 : IxVM.Consistency.Bounded cs1 := bounded_sub hbd (fun cl hcl => by simp [hcl])
      obtain ⟨e_conc, he_eq, he_tm, he_addr⟩ := subst_holes_concrete_tm_spec (loc := 0)
        hnP_le (by omega) ht_len hts_eq haddr_κ₀ hts_addr hvals (by simpa using he_rep)
        hdesc hbd1 (by simpa using ev1)
      have e1 := ev1.heap_extends
      obtain ⟨rest_conc, hlen_r, hrest_eq, hrest_addr, hrest_tm⟩ := ih
        (tmOExactList_mono e1 hvals)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 hrest_rep)
        (bounded_sub hbd (fun cl hcl => by simp [hcl])) ev2
      have esnoc : Heap.Extends m2 (m2 ++ [.construct kexprListEnum "Cons" [ve, vrest]]) := Heap.Extends.snoc _ _
      refine ⟨e_conc :: rest_conc, by simp [hlen_r], ?_, ?_,
        .cons (by simp [kexprListEnum]) (he_tm.mono (ev2.heap_extends.trans esnoc))
          (tmOExactList_mono esnoc hrest_tm)⟩
      · intro i hi'
        cases i with
        | zero => exact he_eq
        | succ i' => exact hrest_eq i' (by simpa using hi')
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he_addr
        · exact hrest_addr x hx

/-- `KernelCheck::kexpr_struct_eq` returning `1` on two `TmOExact` heap terms certifies `ExprEqPW`. -/
private theorem kexpr_struct_eq_tmOExact_one {κ : _root_.Address → KKey}
    {Ea Eb : KExpr} {pa pb : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : TmOExact κ h Ea pa) (hb : TmOExact κ h Eb pb)
    (ev : ObsFn W "KernelCheck::kexpr_struct_eq" [pa, pb] h (.field 1) h' cs) :
    ExprEqPW Ea Eb := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  exact exprSemEq_to_exprEqPW (kexpr_struct_eq_tm_one
    (tmExact_depth_le hka (max ka kb) (Nat.le_max_left _ _)).toTm
    (tmExact_depth_le hkb (max ka kb) (Nat.le_max_right _ _)).toTm ev)

/-- `KernelModeled::build_root_holes` constructs the root hole typing context `Γ_root` (extending
`ΓP` with the peeled member formers `nP ..< nP + k`), the reversed index-arity list
`(members.map ModeledMemberData.nIdx).reverse`, and the reversed concrete root hole target list
`(rootHoleTargets memberNames (lps.map .param) nP).reverse`. -/
theorem build_root_holes_spec {cS₀ cS₁ : ScopedCtx} {b₀ : Bytes.Address}
    {memberNames : List KKey} {lps : List LevelParam} {nP : Nat} {ΓP : Nat → KExpr}
    {members : List ModeledMemberData} {x_pl : SourceValue F} {cs_root : List (Call F)}
    (hmem_len : members.length = memberNames.length)
    (hmem_keyOf : ∀ i < memberNames.length, memberNames[i]? = some (Core.keyOf cS₀.t (iprjAddr (ixAddr b₀) i)))
    (hlps : lps = List.range lps.length)
    (hlps_mems : ∀ M ∈ members, M.cv.levelParams = lps)
    (hnP_lt : nP < 72057594037927936)
    (hsum_lt : nP + members.length < 144115188075855872)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members) :
    ∀ (as_suf : List Bytes.Address) (pos : Nat) (acc_ars : List Nat) (acc_vals : List KExpr)
      (Γ_acc : Nat → KExpr)
      {x_ta x_acc_types x_acc_ars x_acc_vals r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      pos + as_suf.length = members.length →
      (∀ t_idx a, as_suf[t_idx]? = some a → ixAddr a = iprjAddr (ixAddr b₀) (pos + t_idx)) →
      (∀ i < nP, Γ_acc i = ΓP i) →
      IxVM.Consistency.Bounded cs →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      RepKLevelList h (lps.map .param) x_pl →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_suf x_ta →
      TypesRep cS₀.κ Γ_acc h (nP + pos) x_acc_types →
      GhostScoped Γ_acc (nP + pos) →
      RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h acc_ars x_acc_ars →
      RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h acc_vals x_acc_vals →
      ObsFn W "KernelModeled::build_root_holes"
        [x_ta, .field (nP : F), x_pl, .field (pos : F), x_acc_types, x_acc_ars, x_acc_vals]
        h r h' cs →
      ∃ (Γ_root : Nat → KExpr) (x_rt x_ra x_rv : SourceValue F),
        r = .tuple [x_rt, x_ra, x_rv] ∧
        (∀ i < nP + pos, Γ_root i = Γ_acc i) ∧
        (∀ t_idx < as_suf.length, ∃ M,
          members[pos + t_idx]? = some M ∧
          uInstPisWith ((List.range nP).map fun p => .fvar p (ΓP p)) M.cvA.type =
            some (Γ_root (nP + pos + t_idx))) ∧
        TypesRep cS₀.κ Γ_root h' (nP + members.length) x_rt ∧
        GhostScoped Γ_root (nP + members.length) ∧
        RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h'
          (((members.drop pos).map ModeledMemberData.nIdx).reverse ++ acc_ars) x_ra ∧
        RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h'
          (((rootHoleTargets memberNames (lps.map .param) nP).drop pos).reverse ++ acc_vals) x_rv := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro pos acc_ars acc_vals Γ_acc x_ta x_acc_types x_acc_ars x_acc_vals r h h' cs
      hpos _ _ _ _ _ hta hty hsc hars hvals ev
    match Obs.«KernelModeled::build_root_holes».obs ev with
    | .Nil _ hr hh' _ =>
      subst hr hh'
      have hpos_eq : pos = members.length := by simpa using hpos
      have hrt_len : (rootHoleTargets memberNames (lps.map .param) nP).length = members.length := by
        simp [rootHoleTargets, hmem_len]
      rw [hpos_eq, List.drop_length, show (rootHoleTargets memberNames (lps.map .param) nP).drop members.length = []
        from List.drop_of_length_le (by omega)]
      exact ⟨Γ_acc, x_acc_types, x_acc_ars, x_acc_vals, rfl, fun _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), by simpa [hpos_eq] using hty, by simpa [hpos_eq] using hsc,
        by simpa using hars, by simpa using hvals⟩
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hta ld).choose_spec.choose_spec.1 (by simp)
  | cons a_pos rest ih =>
    intro pos acc_ars acc_vals Γ_acc x_ta x_acc_types x_acc_ars x_acc_vals r h h' cs
      hpos hiprj hΓ_eq hbd hsub hpl hta hty hsc hars hvals ev
    match Obs.«KernelModeled::build_root_holes».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hta ld) (by simp)
    | .Cons x_t x_rest m1 p1 cs1 _ x_ty _ x_ni _ _ _ _ v_peel m2 cs2 v_lift m3 cs3
        v_val m4 cs4 v_bv m_c m_bv cs_bv cs_rec vpos' m_ty m_ar m_vl
        ld ev_ci ld_ci ev_peel ev_lift hm_c ev_bv ev_app op_add hm_ty hm_ar hm_vl ev_rec hc =>
      subst hc
      obtain ⟨a', rest', hcons, ha_pos, hrest_rep⟩ := RepList.cons_of_load hta ld
      injection hcons with ha' hrest'; subst ha' hrest'
      have hpos_lt : pos < members.length := by simp at hpos; omega
      have ha_ix : ixAddr a_pos = iprjAddr (ixAddr b₀) pos := by
        simpa using hiprj 0 a_pos rfl
      obtain ⟨M, hM_get, hvs, _, hload_m⟩ := hmload pos hpos_lt
      obtain ⟨nl, ty', np', ni', nc', mblk, b_m, hld_m, _, _, _, hv_cS₀, _, hnp', hni', _⟩ :=
        hload_m x_t p1 a_pos h m1 cs1 (fun cl hcl => hsub cl (by simp [hcl])) ha_pos ha_ix ev_ci
      rw [hld_m] at ld_ci
      injection ld_ci with h1; injection h1 with _ _ h1
      injection h1 with _ h1; injection h1 with hty' h1; injection h1 with _ h1
      injection h1 with hni_eq _; rcases hty' with rfl; rcases hni_eq with rfl
      have hM_lps : M.cvA.levelParams = List.range lps.length := by
        rw [hvs.2.1, hlps_mems M (List.mem_of_getElem? hM_get)]; exact hlps
      have hty_tm0 : Tm cS₀.κ 0 ΓP m1 0 M.cvA.type ty' := by
        have h0 := (hv_cS₀.2.2.2 0 ΓP).toTm
        rwa [hM_lps, posOf_range] at h0
      obtain ⟨hm2, body_m, hinst_m, hbody_tm⟩ :=
        peel_n_foralls_tm_uInst_spec (Γ := ΓP) nP 0 (by omega) hty_tm0 ev_peel
      rw [Nat.zero_add] at hbody_tm
      have hbody_acc : Tm cS₀.κ nP Γ_acc m2 0 body_m v_peel :=
        hm2 ▸ hbody_tm.congr_ghost hΓ_eq
      have hbd_lift : IxVM.Consistency.Bounded cs3 := bounded_sub hbd (fun cl hcl => by simp [hcl])
      have hv_pos : ZMod.val (pos : F) = pos :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : pos < 144115188075855872) (by decide))
      have hlifted : Tm cS₀.κ (nP + pos) Γ_acc m3 0 body_m v_lift := by
        have h0 := SubstAux.gall cS₀.κ .expr_lift _ _ _ _ _ ev_lift v_peel (pos : F) (0 : F)
          rfl hbd_lift (by rw [hv_pos]; omega) 0 pos (by rw [hv_pos]; omega) nP Γ_acc body_m
          (by simpa [ZMod.val_zero] using hbody_acc)
        simpa [ZMod.val_zero] using h0
      have e1 := ev_ci.heap_extends
      have e2 := ev_lift.heap_extends
      have e_c : Heap.Extends m3 m_c := by rw [hm_c]; exact Heap.Extends.snoc _ _
      have e_bv := ev_bv.heap_extends
      have e_app := ev_app.heap_extends
      have e34 : Heap.Extends m3 m4 := e_c.trans (e_bv.trans e_app)
      have e02 : Heap.Extends h m2 := hm2 ▸ e1
      have e03 : Heap.Extends h m3 := e02.trans e2
      have e04 : Heap.Extends h m4 := e03.trans e34
      have e_ty : Heap.Extends m4 m_ty := by rw [hm_ty]; exact Heap.Extends.snoc _ _
      have e_ar : Heap.Extends m_ty m_ar := by rw [hm_ar]; exact Heap.Extends.snoc _ _
      have e_vl : Heap.Extends m_ar m_vl := by rw [hm_vl]; exact Heap.Extends.snoc _ _
      have e0_vl : Heap.Extends h m_vl := e04.trans (e_ty.trans (e_ar.trans e_vl))
      have hmem_pos : memberNames.getD pos default = Core.keyOf cS₀.t (ixAddr a_pos) := by
        rw [ha_ix, List.getD_eq_getElem?_getD, hmem_keyOf pos (by omega), Option.getD_some]
      have hconst_tm : TmOExact (Core.keyOf cS₀.t) m_bv
          (.const (memberNames.getD pos default) (lps.map .param))
          (.ptr (.enum kexprEnum) m3.length) := by
        rw [hmem_pos]
        refine ⟨0, .const (e_bv.getElem?_eq (by rw [hm_c]; simp [kexprEnum]))
          (Bytes.repAddressRef_heapMono₂ addrTy (e03.trans (e_c.trans e_bv)) ha_pos)
          (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e03.trans (e_c.trans e_bv)) hpl)⟩
      have hbv_tm : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) m_bv (bvarsDesc nP nP) v_bv :=
        bvars_desc_tmOExact_spec nP nP (Nat.le_refl _) (by omega) ev_bv
      have hval_tm : TmOExact (Core.keyOf cS₀.t) m4
          (Expr.mkAppN (.const (memberNames.getD pos default) (lps.map .param)) (bvarsDesc nP nP)) v_val :=
        apply_spine_tmOExact hconst_tm hbv_tm ev_app
      obtain ⟨_, hty_next, hsc_next⟩ := push_binder_types (hlifted.mono e34) (hty.mono e04) hsc
      rw [← hm_ty] at hty_next
      have hty_vl : TypesRep cS₀.κ (Ghost.extend Γ_acc (nP + pos) body_m) m_vl (nP + (pos + 1))
          (.ptr (.enum kexprListEnum) m4.length) := by
        simpa [Nat.add_assoc] using hty_next.mono (e_ar.trans e_vl)
      have hsc_vl : GhostScoped (Ghost.extend Γ_acc (nP + pos) body_m) (nP + (pos + 1)) := by
        simpa [Nat.add_assoc] using hsc_next
      have hars_ar : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m_ar
          (M.nIdx :: acc_ars) (.ptr (.enum fieldListEnum) m_ty.length) := by
        rw [hm_ar]
        exact .cons (by simp [fieldListEnum]) hni'
          (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) (e04.trans (e_ty.trans (Heap.Extends.snoc _ _))) hars)
      have hars_vl := repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e_vl hars_ar
      have hvals_vl : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) m_vl
          (Expr.mkAppN (.const (memberNames.getD pos default) (lps.map .param)) (bvarsDesc nP nP) :: acc_vals)
          (.ptr (.enum kexprListEnum) m_ar.length) := by
        rw [hm_vl]
        exact .cons (by simp [kexprListEnum])
          (hval_tm.mono (e_ty.trans (e_ar.trans (Heap.Extends.snoc _ _))))
          (tmOExactList_mono (e04.trans (e_ty.trans (e_ar.trans (Heap.Extends.snoc _ _)))) hvals)
      have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := evalBinOp_add_nat pos 1 op_add
      subst hvpos
      obtain ⟨Γ_root, x_rt, x_ra, x_rv, hr_eq, hΓ_root_below, hΓ_root_rest, hty_rt, hsc_rt, hars_rt, hvals_rt⟩ :=
        ih (pos + 1) (M.nIdx :: acc_ars)
          (Expr.mkAppN (.const (memberNames.getD pos default) (lps.map .param)) (bvarsDesc nP nP) :: acc_vals)
          (Ghost.extend Γ_acc (nP + pos) body_m)
          (by simp at hpos; omega)
          (fun t_idx a ha => by
            have h0 := hiprj (t_idx + 1) a ha
            simpa [Nat.add_assoc, Nat.add_comm 1 t_idx] using h0)
          (fun i hi => by rw [Ghost.extend_below Γ_acc (nP + pos) body_m i (by omega)]; exact hΓ_eq i hi)
          (bounded_sub hbd (fun cl hcl => by simp [hcl]))
          (fun cl hcl => hsub cl (by simp [hcl]))
          (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e0_vl hpl)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e0_vl hrest_rep)
          hty_vl hsc_vl hars_vl hvals_vl ev_rec
      have hdrop_eq : ((members.drop pos).map ModeledMemberData.nIdx).reverse ++ acc_ars =
          ((members.drop (pos + 1)).map ModeledMemberData.nIdx).reverse ++ (M.nIdx :: acc_ars) := by
        rw [List.drop_eq_getElem_cons hpos_lt]
        have hM_el : members[pos] = M := by
          rw [List.getElem?_eq_getElem hpos_lt] at hM_get; exact Option.some.inj hM_get
        simp [hM_el, List.append_assoc]
      have hdrop_vals : ((rootHoleTargets memberNames (lps.map .param) nP).drop pos).reverse ++ acc_vals =
          ((rootHoleTargets memberNames (lps.map .param) nP).drop (pos + 1)).reverse ++
            (Expr.mkAppN (.const (memberNames.getD pos default) (lps.map .param)) (bvarsDesc nP nP) :: acc_vals) := by
        have hlt_rt : pos < (rootHoleTargets memberNames (lps.map .param) nP).length := by
          simp [rootHoleTargets, ← hmem_len, hpos_lt]
        rw [List.drop_eq_getElem_cons hlt_rt]
        simp [rootHoleTargets, List.append_assoc]
      refine ⟨Γ_root, x_rt, x_ra, x_rv, hr_eq, ?_, ?_, hty_rt, hsc_rt, ?_, ?_⟩
      · intro i hi
        exact (hΓ_root_below i (by omega)).trans (Ghost.extend_below Γ_acc (nP + pos) body_m i hi)
      · intro t_idx ht_idx
        cases t_idx with
        | zero =>
          refine ⟨M, by simpa using hM_get, ?_⟩
          have h0 := hΓ_root_below (nP + pos) (by omega)
          rw [Ghost.extend_at] at h0
          simpa [Nat.add_zero, h0] using hinst_m
        | succ t' =>
          obtain ⟨M', hM', hinst'⟩ := hΓ_root_rest t' (by simpa using ht_idx)
          refine ⟨M', ?_, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1 t'] using hM'
          · simpa [Nat.add_assoc, Nat.add_comm 1 t'] using hinst'
      · rwa [hdrop_eq]
      · rwa [hdrop_vals]

/-- `KernelModeled::check_aux_field_universes` verifies that the `nf` leading field domains of `E`
have sorts bounded by `resSort`, yielding `openPisAtFvars nf E d` and `BlockFieldSortsJ` for
`isProp = false` at any starting depth `d`. -/
theorem check_aux_field_universes_spec {c : ScopedCtx} {resSort : KLevel}
    {x_rc x_lvl0 : SourceValue F}
    (hef : CoreEnvFacts c.toCtx) (hlf : ScopedLoadFacts c) :
    ∀ (nf d : Nat) {Γ : Nat → KExpr} {E : KExpr} {x_ty x_types r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      nf < 72057594037927936 →
      RCRep c.t c.lim h x_rc →
      TypesRep c.κ Γ h d x_types →
      GhostScoped Γ d →
      RepKLevel h resSort x_lvl0 →
      Tm c.κ d Γ h 0 E x_ty →
      CoreGood c cs →
      ObsFn W "KernelModeled::check_aux_field_universes"
        [x_rc, x_ty, .field (nf : F), x_lvl0, x_types] h r h' cs →
      ∃ (fvs : List KExpr) (rest : KExpr) (sorts : List KLevel),
        openPisAtFvars nf E d = some (fvs, rest) ∧
        BlockFieldSortsJ rulesJ c.env false resSort d fvs [] nf sorts false := by
  intro nf
  induction nf with
  | zero =>
    intro d Γ E x_ty x_types r h h' cs _ _ _ _ _ _ _ ev
    match Obs.«KernelModeled::check_aux_field_universes».obs ev with
    | .n0 .. => exact ⟨[], E, [], rfl, rfl, fun _ h => nomatch h⟩
    | .other _ _ _ _ _ _ _ _ _ _ _ _ hne .. => exact absurd rfl hne
  | succ nf ih =>
    intro d Γ E x_ty x_types r h h' cs hnf hrc hty hsc hres hE hgood ev
    match Obs.«KernelModeled::check_aux_field_universes».obs ev with
    | .n0 h0 .. =>
      exfalso
      have := nat_eq_of_field_eq_bounded (a := nf + 1) (b := 0) (by omega) (by decide) (by simpa using h0)
      omega
    | .other x_dom x_body _ v_u m1 cs1 _ m2 cs2 cs3 vnf' m3
        _ ld ev_es ev_leq hleq1 op_sub hm3 ev_rec hc =>
      subst hc hleq1
      obtain ⟨T, B, ℓ, rfl, hT, hB, _⟩ := hE.forallE_of_load ld
      have hcg1 : CoreGood c cs1 := hgood.sub (fun cl hcl => by simp [hcl])
      obtain ⟨stype, u, ℓ_u, hinf, hred, hℓ_rep, hu_eq⟩ :=
        scoped_core_ensure_sort hrc hty hsc hef hlf hcg1 ev_es hT
      have e1 := ev_es.heap_extends
      have hbd2 : IxVM.Consistency.Bounded cs2 := bounded_sub hgood.bounded (fun cl hcl => by simp [hcl])
      have hle_ℓ : ∀ φ, Level.eval φ ℓ_u ≤ Level.eval φ resSort :=
        Levels.levels.1 v_u x_lvl0 m1 m2 cs2 ℓ_u resSort ev_leq hbd2 hℓ_rep (repKLevel_heapMono₂ e1 hres)
      have hle_u : ∀ φ, Level.eval φ u ≤ Level.eval φ resSort := fun φ => by
        rw [hu_eq φ]; exact hle_ℓ φ
      have e2 := ev_leq.heap_extends
      have e12 := e1.trans e2
      obtain ⟨_, hty_next, hsc_next⟩ := push_binder_types (hT.mono e12) (hty.mono e12) hsc
      rw [← hm3] at hty_next
      have e3 : Heap.Extends m2 m3 := by rw [hm3]; exact Heap.Extends.snoc _ _
      have e03 := e12.trans e3
      have hB_open : Tm c.κ (d + 1) (Ghost.extend Γ d T) m3 0 (B.instantiate1 (.fvar d T)) x_body :=
        (hB.open_body (Ghost.extend_at Γ d T) (Ghost.extend_below Γ d T)).mono e03
      have hvnf : vnf' = .field (nf : F) := by
        simpa using evalBinOp_sub_nat (a := nf + 1) (b := 1) (by omega) op_sub
      subst hvnf
      obtain ⟨fvs', rest, sorts', hop', hbfs'⟩ :=
        ih (d + 1) (by omega) (hrc.mono e03) hty_next hsc_next (repKLevel_heapMono₂ e03 hres)
          hB_open (hgood.sub (fun cl hcl => by simp [hcl])) ev_rec
      refine ⟨.fvar d T :: fvs', rest, u :: sorts', by simp [openPisAtFvars, hop'],
        by simp [hbfs'.1], ?_⟩
      intro i hi
      cases i with
      | zero =>
        exact ⟨.fvar d T, stype, u, rfl, rfl, by simpa [rulesJ, Expr.fvarTypeD] using hinf,
          by simpa [rulesJ] using hred, fun _ => hle_u, fun hf => Bool.noConfusion hf⟩
      | succ i' =>
        obtain ⟨fv, ty_i, u_i, hfv, hu_i, hinf_i, hred_i, hle_i, _⟩ := hbfs'.2 i' (by omega)
        rw [show d + 1 + i' = d + (i' + 1) by omega] at hinf_i hred_i
        exact ⟨fv, ty_i, u_i, by simpa using hfv, by simpa using hu_i, hinf_i, hred_i, hle_i,
          fun hf => Bool.noConfusion hf⟩

/-- Prop-universe (`isProp = true`) constructor field sorts from `Infer` + `openPisAtFvars` at any
starting depth `d`. -/
theorem blockFieldSortsJ_prop_of_infer {env : Env .anon} {resSort : KLevel}
    {d nF : Nat} {e ty : KExpr} {fvs : List KExpr} {rest : KExpr}
    (hinf : Infer env .full d e ty)
    (hop : openPisAtFvars nF e d = some (fvs, rest)) :
    ∃ sorts : List KLevel,
      BlockFieldSortsJ rulesJ env true resSort d fvs [] nF sorts false := by
  have hall := infer_openPisAtFvars_sorts nF hinf hop
  let sortOf : Nat → KLevel := fun i =>
    if hi : i < nF then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hall i hi)))
    else .zero
  refine ⟨(List.range nF).map sortOf, by simp, fun i hi => ?_⟩
  have hspec : ∃ fv sdom, fvs[i]? = some fv ∧
      Infer env .full (d + i) fv.fvarTypeD sdom ∧
      Red env (d + i) sdom (.sort (sortOf i)) := by
    simp only [sortOf, hi, ↓reduceDIte]
    exact ⟨_, _, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hall i hi)))⟩
  obtain ⟨fv, sdom, hfv, hinf_i, hred_i⟩ := hspec
  refine ⟨fv, sdom, sortOf i, hfv, ?_, hinf_i, hred_i, fun hf => Bool.noConfusion hf, fun hf => Bool.noConfusion hf⟩
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some]

/-- `KernelModeled::prepare_cont_holes` validates every member of a container inductive block `bCblk`
at level instantiation `us` and parameter arguments `pArgs`, building the extended context `Γ_cont`,
index-arity list `cIdxs`, instantiated-former list `instTys`, and concrete target list `newVals`. -/
theorem prepare_cont_holes_spec {c : ScopedCtx} {bCblk : Bytes.Address}
    {us us_heap : List KLevel} {pArgs c_sp_ex : List KExpr} {nP base_hi : Nat} {resSort : KLevel}
    {Γ_base : Nat → KExpr}
    {x_block x_blocks x_cblk x_pArgs x_c_sp x_us x_lvl0 : SourceValue F}
    (hnP_le : nP ≤ base_hi) (hbh_lt : base_hi < 144115188075855872)
    (hus_eq : LvEqList us us_heap)
    (hcont : InstalledContFacts c) (hlf : ScopedLoadFacts c) :
    ∀ (as_suf : List Bytes.Address) (pos : Nat) (acc_ars : List Nat) (acc_vals : List KExpr)
      (Γ_acc : Nat → KExpr)
      {x_members x_acc_types x_acc_ars x_acc_vals r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      pos + as_suf.length < 72057594037927936 →
      (∀ a ∈ as_suf, c.κ (ixAddr a) ≠ unresolvedKey) →
      (∀ i < base_hi, Γ_acc i = Γ_base i) →
      CoreGood c cs →
      Bytes.RepAddressRef addrTy h bCblk x_cblk →
      RepList derivedEntryListEnum
        (fun hp a v => ∃ x_a x_f x_s x_u, v = .tuple [x_a, x_f, x_s, x_u] ∧
          Bytes.RepAddressRef addrTy hp a x_a) h as_suf x_members →
      RepList kexprListEnum (fun hp A p => Tm c.κ base_hi Γ_base hp 0 A p) h pArgs x_pArgs →
      RepList kexprListEnum (TmOExact (Core.keyOf c.t)) h c_sp_ex x_c_sp →
      RepKLevelList h us_heap x_us →
      RepKLevel h resSort x_lvl0 →
      TypesRep c.κ Γ_acc h (base_hi + pos) x_acc_types →
      GhostScoped Γ_acc (base_hi + pos) →
      RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h acc_ars x_acc_ars →
      RepList kexprListEnum (TmOExact (Core.keyOf c.t)) h acc_vals x_acc_vals →
      ObsFn W "KernelModeled::prepare_cont_holes"
        [x_block, x_blocks, x_cblk, x_members, x_pArgs, x_c_sp, x_us,
          .field (nP : F), .field (base_hi : F), x_lvl0, .field (pos : F),
          x_acc_types, x_acc_ars, x_acc_vals] h r h' cs →
      ∃ (Γ_cont : Nat → KExpr) (cIdxs : List Nat) (instTys : List KExpr)
        (x_ct x_ca x_cv : SourceValue F) (hlen_i : cIdxs.length = as_suf.length)
        (hlen_t : instTys.length = as_suf.length),
        r = .tuple [x_ct, x_ca, x_cv] ∧
        (∀ i < base_hi + pos, Γ_cont i = Γ_acc i) ∧
        (∀ (t_idx : Nat) (ht : t_idx < as_suf.length),
          Γ_cont (base_hi + pos + t_idx) = instTys[t_idx]'(hlen_t ▸ ht)) ∧
        TypesRep c.κ Γ_cont h' (base_hi + pos + as_suf.length) x_ct ∧
        GhostScoped Γ_cont (base_hi + pos + as_suf.length) ∧
        RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h' (cIdxs.reverse ++ acc_ars) x_ca ∧
        RepList kexprListEnum (TmOExact (Core.keyOf c.t)) h'
          ((as_suf.map fun a => Expr.mkAppN (.const (Core.keyOf c.t (ixAddr a)) us_heap) c_sp_ex).reverse ++ acc_vals) x_cv ∧
        ∀ (t_idx : Nat) (ht : t_idx < as_suf.length),
          ∃ cv caps ibs sM,
            c.env.find? (c.κ (ixAddr (as_suf[t_idx]'ht))) = some (.indInfo cv caps) ∧
            cv.levelParams = List.range us.length ∧
            uInstPisWith pArgs (cv.type.instantiateLevelParams cv.levelParams us) =
              some (instTys[t_idx]'(hlen_t ▸ ht)) ∧
            (instTys[t_idx]'(hlen_t ▸ ht)).stripPis (cIdxs[t_idx]'(hlen_i ▸ ht)) =
              some (ibs, .sort sM) ∧
            (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ resSort) ∧
            (∀ b ∈ ibs, exprNoFvarIn nP base_hi b.1 = true) ∧
            cIdxs[t_idx]'(hlen_i ▸ ht) < 72057594037927936 ∧
            (∀ cm cb ms ind p,
              Ix.Cert.recordAt c.E (ixAddr (as_suf[t_idx]'ht)) = some cm →
              cm.info = .iPrj p →
              Ix.Cert.recordAt c.E p.block = some cb →
              cb.info = .muts ms →
              ms[p.idx.toNat]? = some (.indc ind) →
              ((pArgs.length : Nat) : F) = (ind.params.toNat : F) ∧
              ((cIdxs[t_idx]'(hlen_i ▸ ht) : Nat) : F) = (ind.indices.toNat : F)) := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro pos acc_ars acc_vals Γ_acc x_members x_acc_types x_acc_ars x_acc_vals r h h' cs
      _ _ _ _ _ hmem _ _ _ _ hty hsc hars hvals ev
    match Obs.«KernelModeled::prepare_cont_holes».obs ev with
    | .Nil _ hr hh' _ =>
      subst hr hh'
      exact ⟨Γ_acc, [], [], x_acc_types, x_acc_ars, x_acc_vals, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simpa using hty,
        by simpa using hsc, by simpa using hars, by simpa using hvals,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hmem ld).choose_spec.choose_spec.1 (by simp)
  | cons a_pos rest ih =>
    intro pos acc_ars acc_vals Γ_acc x_members x_acc_types x_acc_ars x_acc_vals r h h' cs
      hpos_lt hres_all hΓ_eq hgood hbCblk hmem hpArgs hc_sp hus_heap hres hty hsc hars hvals ev
    match Obs.«KernelModeled::prepare_cont_holes».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hmem ld) (by simp)
    | .Cons x_rest x_aux _ _ _ m1 p1 cs1 x_anl x_aty x_anp x_ani _ _ x_ablk _
        v_aeq m2 cs2 v_lus m3 cs3 v_lpa m4 cs4 v_il m5 cs5 v_ifp m6 cs6
        v_sM m7 cs7 v_leq m8 cs8 v_lift m9 cs9 v_app m10 cs10 m_c cs_rec vpos' m_ty m_ar m_vl
        ld ev_ci ld_ci _ ev_aeq haeq1 ev_lus hlus ev_lpa hlpa ev_il ev_ifp ev_cid ev_leq hleq1
        ev_lift hm_c ev_app op_add hm_ty hm_ar hm_vl ev_rec hc =>
      subst hc haeq1 hlus hlpa hleq1
      obtain ⟨a', rest', hcons, ⟨x_a', _, _, _, htup, ha_pos⟩, hrest_rep⟩ := RepList.cons_of_load hmem ld
      injection hcons with ha' hrest'; subst ha' hrest'
      injection htup with hl_t; injection hl_t with hxa _; subst hxa
      have hcg1 : CoreGood c cs1 := hgood.sub (fun cl hcl => by simp [hcl])
      have hall_ci : c.allowedTop "Ingress::get_ci" [x_aux] h :=
        hgood.allowedTop (List.mem_cons_self ..)
      obtain ⟨ci, hfind_ci, hci_rep⟩ :=
        hlf.getCI x_aux p1 h m1 cs1 a_pos ev_ci hall_ci (hres_all a_pos (.head _)) hcg1 ha_pos
      rcases hci_rep with ⟨ci_val, hld_ci, hci_v⟩
      rw [ld_ci] at hld_ci; injection hld_ci with hci_veq
      match hci_v with
      | .induct (cv := cv) (caps := caps) hv hcounts hkey =>
        injection hci_veq with _ _ hargs_eq
        injection hargs_eq with hnl_eq hargs_eq; injection hargs_eq with hty_eq hargs_eq
        injection hargs_eq with hnp_eq hargs_eq; injection hargs_eq with hni_eq hargs_eq
        injection hargs_eq with hnc_eq hargs_eq; injection hargs_eq with hu_eq hargs_eq
        injection hargs_eq with hblk_eq hargs_eq; injection hargs_eq with hidx_eq _
        subst hnl_eq hty_eq hnp_eq hni_eq hnc_eq hu_eq hblk_eq hidx_eq
        obtain ⟨nPc, nIc, nCc, hnp_eq, hni_eq, hnc_eq, hnp_lt, hni_lt, hnc_lt⟩ := hcounts
        subst hnp_eq hni_eq
        have hlps_pos : cv.levelParams = List.range cv.levelParams.length := hcont.ind_pos_lps hfind_ci
        have e1 := ev_ci.heap_extends
        have e2 := ev_aeq.heap_extends
        have e3 := ev_lus.heap_extends
        have e4 := ev_lpa.heap_extends
        have e5 := ev_il.heap_extends
        have e6 := ev_ifp.heap_extends
        have e7 := ev_cid.heap_extends
        have e8 := ev_leq.heap_extends
        have e9 := ev_lift.heap_extends
        have e_c : Heap.Extends m9 m_c := by rw [hm_c]; exact Heap.Extends.snoc _ _
        have e10 := ev_app.heap_extends
        have e_ty : Heap.Extends m10 m_ty := by rw [hm_ty]; exact Heap.Extends.snoc _ _
        have e_ar : Heap.Extends m_ty m_ar := by rw [hm_ar]; exact Heap.Extends.snoc _ _
        have e_vl : Heap.Extends m_ar m_vl := by rw [hm_vl]; exact Heap.Extends.snoc _ _
        have e12 := e1.trans e2
        have e13 := e12.trans e3
        have e14 := e13.trans e4
        have e15 := e14.trans e5
        have e16 := e15.trans e6
        have e17 := e16.trans e7
        have e18 := e17.trans e8
        have e19 := e18.trans e9
        have e910 := e_c.trans e10
        have e010 := e19.trans e910
        have e0vl := e010.trans (e_ty.trans (e_ar.trans e_vl))
        have hus_m2 : RepKLevelList m2 us_heap x_us :=
          repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e12 hus_heap
        obtain ⟨hus_len_f, _⟩ := Lib.Lists.length_spec
          (t := .ptr (.named "KernelTypes::KLevelNode" [])) (R := RepKLevel)
          (by rw [Obs.Names.«Lists::length<&KernelTypes::KLevelNode>».symbol]; exact ev_lus) hus_m2
        have hus_lt39 : us_heap.length < 2 ^ 39 :=
          RomBound.bounded_length_lt hgood.bounded
            (c := { name := Obs.Names.«Lists::length<&KernelTypes::KLevelNode>», args := [x_us], heap := m2 })
            (by simp) (List.mem_cons_self ..) hus_m2
        have hus_heq_len : us.length = us_heap.length := lvEqList_length hus_eq
        have hus_len_eq : us.length = cv.levelParams.length :=
          nat_eq_of_field_eq_bounded (by omega) (by have := hv.2.1; omega)
            (by rw [hus_heq_len, ← hus_len_f, hv.1])
        have hlps_us : cv.levelParams = List.range us.length := by rw [hlps_pos, hus_len_eq]
        have hty_tm0 : Tm c.κ 0 Γ_base m4 0 cv.type x_aty := by
          have h0 := (hv.2.2.2 0 Γ_base).mono (e2.trans (e3.trans e4))
          rwa [hlps_pos, posOf_range] at h0
        have hbd_il : IxVM.Consistency.Bounded cs5 := bounded_sub hgood.bounded (fun cl hcl => by simp [hcl])
        have hus_m4 : LvListRep m4 us x_us :=
          ⟨us_heap, repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e14 hus_heap, hus_eq⟩
        have hinst_lvls : Tm c.κ 0 Γ_base m5 0 (cv.type.instantiateLevelParams cv.levelParams us) v_il := by
          have h0 := SubstAux.gall c.κ .expr_inst_levels _ _ _ _ _ ev_il x_aty x_us rfl hbd_il
            Γ_base 0 cv.type us hty_tm0 hus_m4
          rwa [← hlps_us] at h0
        have hbd_ifp : IxVM.Consistency.Bounded cs6 := bounded_sub hgood.bounded (fun cl hcl => by simp [hcl])
        obtain ⟨instTy, hu_inst, hinst_tm⟩ :=
          inst_former_params_spec hbd_ifp (hinst_lvls.of_depth_zero base_hi)
            (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e15 hpArgs) ev_ifp
        have hbd_cid : IxVM.Consistency.Bounded cs7 := bounded_sub hgood.bounded (fun cl hcl => by simp [hcl])
        obtain ⟨ibs, sM, sRep, hstrip, hsRep, hsM_eq, hibs_no⟩ :=
          check_index_doms_no_holes_spec hnP_le hbh_lt nIc 0 (by omega) hbd_cid hinst_tm ev_cid
        have hbd_leq : IxVM.Consistency.Bounded cs8 := bounded_sub hgood.bounded (fun cl hcl => by simp [hcl])
        have hsRep_eq : ∀ φ, Level.eval φ sRep = Level.eval φ resSort :=
          Levels.levels.2.1 v_sM x_lvl0 m7 m8 cs8 sRep resSort ev_leq hbd_leq hsRep
            (repKLevel_heapMono₂ e17 hres)
        have hsM_res : ∀ φ, Level.eval φ sM = Level.eval φ resSort := fun φ =>
          (hsM_eq φ).trans (hsRep_eq φ)
        have hinst_acc : Tm c.κ base_hi Γ_acc m8 0 instTy v_ifp :=
          (hinst_tm.mono (e7.trans e8)).congr_ghost hΓ_eq
        have hbd_lift : IxVM.Consistency.Bounded cs9 := bounded_sub hgood.bounded (fun cl hcl => by simp [hcl])
        have hv_pos : ZMod.val (pos : F) = pos :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : pos < 72057594037927936) (by decide))
        have hlifted : Tm c.κ (base_hi + pos) Γ_acc m9 0 instTy v_lift := by
          have h0 := SubstAux.gall c.κ .expr_lift _ _ _ _ _ ev_lift v_ifp (pos : F) (0 : F)
            rfl hbd_lift (by rw [hv_pos]; omega) 0 pos (by rw [hv_pos]; omega) base_hi Γ_acc instTy
            (by simpa [ZMod.val_zero] using hinst_acc)
          simpa [ZMod.val_zero] using h0
        have hconst_tm : TmOExact (Core.keyOf c.t) m_c
            (.const (Core.keyOf c.t (ixAddr a_pos)) us_heap) (.ptr (.enum kexprEnum) m9.length) :=
          ⟨0, .const (by rw [hm_c]; simp [kexprEnum])
            (Bytes.repAddressRef_heapMono₂ addrTy (e19.trans e_c) ha_pos)
            (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e19.trans e_c) hus_heap)⟩
        have hval_tm : TmOExact (Core.keyOf c.t) m10
            (Expr.mkAppN (.const (Core.keyOf c.t (ixAddr a_pos)) us_heap) c_sp_ex) v_app :=
          apply_spine_tmOExact hconst_tm (tmOExactList_mono (e19.trans e_c) hc_sp) ev_app
        obtain ⟨_, hty_next, hsc_next⟩ := push_binder_types (hlifted.mono e910) (hty.mono e010) hsc
        rw [← hm_ty] at hty_next
        have hty_vl : TypesRep c.κ (Ghost.extend Γ_acc (base_hi + pos) instTy) m_vl
            (base_hi + (pos + 1)) (.ptr (.enum kexprListEnum) m10.length) := by
          simpa [Nat.add_assoc] using hty_next.mono (e_ar.trans e_vl)
        have hsc_vl : GhostScoped (Ghost.extend Γ_acc (base_hi + pos) instTy)
            (base_hi + (pos + 1)) := by
          simpa [Nat.add_assoc] using hsc_next
        have hars_ar : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m_ar
            (nIc :: acc_ars) (.ptr (.enum fieldListEnum) m_ty.length) := by
          rw [hm_ar]
          exact .cons (by simp [fieldListEnum]) rfl
            (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) (e010.trans (e_ty.trans (Heap.Extends.snoc _ _))) hars)
        have hars_vl := repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e_vl hars_ar
        have hvals_vl : RepList kexprListEnum (TmOExact (Core.keyOf c.t)) m_vl
            (Expr.mkAppN (.const (Core.keyOf c.t (ixAddr a_pos)) us_heap) c_sp_ex :: acc_vals)
            (.ptr (.enum kexprListEnum) m_ar.length) := by
          rw [hm_vl]
          exact .cons (by simp [kexprListEnum])
            (hval_tm.mono (e_ty.trans (e_ar.trans (Heap.Extends.snoc _ _))))
            (tmOExactList_mono (e010.trans (e_ty.trans (e_ar.trans (Heap.Extends.snoc _ _)))) hvals)
        have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := evalBinOp_add_nat pos 1 op_add
        subst hvpos
        obtain ⟨Γ_cont, cIdxs', instTys', x_ct, x_ca, x_cv, hlen_i', hlen_t', hr_eq,
            hΓ_below, hΓ_rest, hty_ct, hsc_ct, hars_ct, hvals_ct, hmem_rest⟩ :=
          ih (pos + 1) (nIc :: acc_ars)
            (Expr.mkAppN (.const (Core.keyOf c.t (ixAddr a_pos)) us_heap) c_sp_ex :: acc_vals)
            (Ghost.extend Γ_acc (base_hi + pos) instTy)
            (by simp at hpos_lt; omega)
            (fun a ha => hres_all a (.tail _ ha))
            (fun i hi => by rw [Ghost.extend_below Γ_acc (base_hi + pos) instTy i (by omega)]; exact hΓ_eq i hi)
            (hgood.sub (fun cl hcl => by simp [hcl]))
            (Bytes.repAddressRef_heapMono₂ addrTy e0vl hbCblk)
            (repList_heapMono₂ derivedEntryListEnum
              (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
                ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩) e0vl hrest_rep)
            (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e0vl hpArgs)
            (tmOExactList_mono e0vl hc_sp)
            (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e0vl hus_heap)
            (repKLevel_heapMono₂ e0vl hres)
            hty_vl hsc_vl hars_vl hvals_vl ev_rec
        refine ⟨Γ_cont, nIc :: cIdxs', instTy :: instTys', x_ct, x_ca, x_cv,
          by simp [hlen_i'], by simp [hlen_t'], hr_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          exact (hΓ_below i (by omega)).trans (Ghost.extend_below Γ_acc (base_hi + pos) instTy i hi)
        · intro t_idx ht_idx
          cases t_idx with
          | zero =>
            have h0 := hΓ_below (base_hi + pos) (by omega)
            rw [Ghost.extend_at] at h0
            simpa [Nat.add_zero] using h0
          | succ t' =>
            have h0 := hΓ_rest t' (by simpa using ht_idx)
            simpa [Nat.add_assoc, Nat.add_comm 1 t'] using h0
        · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hty_ct
        · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hsc_ct
        · simpa [List.reverse_cons, List.append_assoc] using hars_ct
        · simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hvals_ct
        · intro t_idx ht_idx
          cases t_idx with
          | zero =>
            refine ⟨cv, caps, ibs, sM, hfind_ci, hlps_us, hu_inst, hstrip, hsM_res, hibs_no, hni_lt, ?_⟩
            intro cm cb ms ind p hcm hpi hcb hms hind
            obtain ⟨_, _, _, _, _, hld_ind, _⟩ :=
              hlf.indRecord x_aux p1 h m1 cs1 a_pos cm cb p ms ind ev_ci hcg1.raw ha_pos hcm hpi hcb hms hind
            have hp_len_f : (Value.field (nPc : F) : SourceValue F) = Value.field (pArgs.length : F) := by
              have hpa_m3 : RepList kexprListEnum (fun hp A p => Tm c.κ base_hi Γ_base hp 0 A p) m3 pArgs x_pArgs :=
                repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e13 hpArgs
              exact (Lib.Lists.length_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
                (R := fun hp A p => Tm c.κ base_hi Γ_base hp 0 A p)
                (by rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev_lpa)
                (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hpa_m3)).1
            rw [ld_ci] at hld_ind
            injection hld_ind with h1; injection h1 with _ _ h1
            injection h1 with _ h1; injection h1 with _ h1; injection h1 with hnp_f h1; injection h1 with hni_f _
            exact ⟨(Value.field.inj hp_len_f).symm.trans (Value.field.inj hnp_f), Value.field.inj hni_f⟩
          | succ t' => exact hmem_rest t' (by simpa using ht_idx)
      | .axio _ | .opaq _ | .defn _ _ | .thm _ _ | .quot _ _ | .ctor _ _ _ _ _ | .recr _ _ _ _ _ _ _ _ _ _ _ =>
        simp [kciEnum] at hci_veq


/-! ## Section 5: Mutual Strong Induction (`check_modeled_pos_aug` / `check_modeled_pos_fields` /
`check_cont_group` / `check_cont_group_go` / `check_aux_ctors`) -/

private theorem scopedKey_inj {c : ScopedCtx} (hef : CoreEnvFacts c.toCtx) {a₁ a₂ : _root_.Address}
    (hres : c.κ a₁ ≠ unresolvedKey) (heq : c.κ a₁ = c.κ a₂) : a₁ = a₂ := by
  have hres₂ : c.κ a₂ ≠ unresolvedKey := heq ▸ hres
  have hkey : Core.keyOf c.t a₁ = Core.keyOf c.t a₂ := by
    rw [← c.key_eq hres, ← c.key_eq hres₂, heq]
  exact Core.keyOf_inj hef.tableWf hkey

private theorem env_find_ind_name {env : Env .anon} {k : KKey}
    {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (h : env.find? k = some (.indInfo cv caps)) : cv.name = k := by
  have h0 := List.find?_some h
  simpa [Ix.Kernel.ConstantInfo.name, Ix.Kernel.ConstantInfo.toConstantVal] using h0

private abbrev derivedEntryTy : Generic.Ty :=
  .tuple [(.ptr (.array .field 32)), .field,
    (.ptr (.named "Lists::Node" [(.ptr (.named "KernelTypes::KExprNode" []))])),
    (.ptr (.named "Lists::Node" [(.ptr (.named "KernelTypes::KLevelNode" []))]))]

private theorem klevelList_length_spec {us : List KLevel} {l r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KLevelNode>» [l] h r h' cs)
    (hl : RepKLevelList h us l) : r = .field (us.length : F) ∧ h' = h :=
  Lib.Lists.length_spec (t := .ptr (.named "KernelTypes::KLevelNode" [])) (R := RepKLevel)
    (by rw [Obs.Names.«Lists::length<&KernelTypes::KLevelNode>».symbol]; exact ev) hl

private theorem kexprList_length_spec {α : Type} {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [l] h r h' cs)
    (hl : RepList kexprListEnum R h xs l) : r = .field (xs.length : F) ∧ h' = h :=
  Lib.Lists.length_spec (t := .ptr (.named "KernelTypes::KExprNode" [])) (R := R)
    (by rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)

private theorem kexprList_take_spec {α : Type} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {xs : List α} {l r : SourceValue F} {n : Nat}
    {h h' : Heap F} {cs : List (Call F)}
    (hn : n < 18446744069414584321)
    (ev : ObsFn W Obs.Names.«Lists::take<&KernelTypes::KExprNode>» [l, .field (n : F)] h r h' cs)
    (hl : RepList kexprListEnum R h xs l) :
    n ≤ xs.length ∧ RepList kexprListEnum R h' (xs.take n) r := by
  have hval : ZMod.val (n : F) = n := ZMod.val_natCast_of_lt hn
  have h0 := Lib.Lists.take_spec (t := .ptr (.named "KernelTypes::KExprNode" [])) hR
    (by rw [Obs.Names.«Lists::take<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)
  rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, hval] at h0
  exact h0

private theorem kexprList_drop_spec {α : Type} {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {l r : SourceValue F} {n : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hn : n < 18446744069414584321)
    (ev : ObsFn W Obs.Names.«Lists::drop<&KernelTypes::KExprNode>» [l, .field (n : F)] h r h' cs)
    (hl : RepList kexprListEnum R h xs l) :
    n ≤ xs.length ∧ RepList kexprListEnum R h (xs.drop n) r ∧ h' = h := by
  have hval : ZMod.val (n : F) = n := ZMod.val_natCast_of_lt hn
  have h0 := Lib.Lists.drop_spec (t := .ptr (.named "KernelTypes::KExprNode" [])) (R := R) n hval
    (by rw [Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)
  rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, hval] at h0
  exact h0

private theorem fieldList_lookup_spec {xs : List Nat} {l r : SourceValue F} {i : Nat}
    {h h' : Heap F} {cs : List (Call F)}
    (hi : i < 18446744069414584321)
    (ev : ObsFn W Obs.Names.«Lists::lookup<Field>» [l, .field (i : F)] h r h' cs)
    (hl : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h xs l) :
    (∃ x, xs[i]? = some x ∧ r = .field (x : F)) ∧ h' = h := by
  have hval : ZMod.val (i : F) = i := ZMod.val_natCast_of_lt hi
  have h0 := Lib.Lists.lookup_spec (α := Nat) (t := .field) (R := fun _ n v => v = .field (n : F))
    (by rw [Obs.Names.«Lists::lookup<Field>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<Field>».symbol]; exact hl)
  rw [hval] at h0
  exact h0

private theorem derivedEntryList_length_spec {α : Type} {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [l] h r h' cs)
    (hl : RepList derivedEntryListEnum R h xs l) : r = .field (xs.length : F) ∧ h' = h :=
  Lib.Lists.length_spec (t := derivedEntryTy) (R := R)
    (by rw [Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact hl)

private theorem collect_spine_tm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {E : KExpr} {e hd sp : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hbd : IxVM.Consistency.Bounded cs)
    (hE : Tm κ d Γ h 0 E e)
    (ev : ObsFn W "KernelTypes::collect_spine" [e] h (.tuple [hd, sp]) h' cs) :
    ∃ (H : KExpr) (As : List KExpr),
      Tm κ d Γ h' 0 H hd ∧
      RepList kexprListEnum (fun hp A p => Tm κ d Γ hp 0 A p) h' As sp ∧
      E = Expr.mkAppN H As := by
  obtain ⟨hd', sp', H, As, htup, hH, hAs, hmk⟩ :=
    SubstAux.gall κ .collect_spine _ _ _ _ _ ev e rfl hbd d Γ 0 E hE
  injection htup with hl; injection hl with h1 hl; injection hl with h2 _
  subst h1 h2
  exact ⟨H, As, hH, hAs, hmk⟩

private theorem apply_spine_tm_spec {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} :
    ∀ {As : List KExpr} {H : KExpr} {hd sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Tm κ d Γ h 0 H hd →
      RepList kexprListEnum (fun hp A p => Tm κ d Γ hp 0 A p) h As sp →
      ObsFn W "KernelWhnf::apply_spine" [hd, sp] h r h' cs →
      Tm κ d Γ h' 0 (Expr.mkAppN H As) r := by
  intro As
  induction As with
  | nil =>
    intro H hd sp r h h' cs hH hAs ev
    rcases Obs.«KernelWhnf::apply_spine».obs ev with ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, _, ld, _, _, _⟩
    · exact hH
    · exact absurd (RepList.cons_of_load hAs ld).choose_spec.choose_spec.1 (by simp)
  | cons A rest ih =>
    intro H hd sp r h h' cs hH hAs ev
    rcases Obs.«KernelWhnf::apply_spine».obs ev with ⟨ld, _, _, _⟩ | ⟨xa, xrest, _, _, ld, rfl, ev', -⟩
    · exact absurd (RepList.nil_of_load hAs ld) (by simp)
    · obtain ⟨A', rest', hcons, hA, hrest⟩ := RepList.cons_of_load hAs ld
      injection hcons with hA' hrest'; subst hA' hrest'
      have ext : Heap.Extends h (h ++ [.construct kexprEnum "App" [hd, xa]]) := Heap.Extends.snoc _ _
      exact ih (Tm.store_app hH hA)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext hrest) ev'

private theorem constsAtLevels_of_uPhApp {names : List KKey} {us : List KLevel} {k : Nat} :
    ∀ {rem : Nat} {e : KExpr} {g : KKey} {vs : List KLevel},
      uPhApp? k e rem = some (g, vs) →
      (names.contains g = true → vs = us) →
      ConstsAtLevels names us e
  | 0, .const g' vs', g, vs, h, hok => by
    simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    intro hmem; exact hok (List.contains_iff_mem.mpr hmem)
  | 0, .bvar _, _, _, h, _ | 0, .fvar _ _, _, _, h, _ | 0, .sort _, _, _, h, _
  | 0, .app _ _, _, _, h, _ | 0, .lam _ _ _, _, _, h, _ | 0, .forallE _ _ _, _, _, h, _
  | 0, .letE _ _ _ _, _, _, h, _ | 0, .lit _, _, _, h, _ | 0, .proj _ _ _, _, _, h, _ => by
    simp [uPhApp?] at h
  | rem + 1, .app f a, g, vs, h, hok => by
    cases a with
    | fvar i _ =>
      simp only [uPhApp?] at h
      split at h
      · exact ⟨constsAtLevels_of_uPhApp h hok, trivial⟩
      · simp at h
    | _ => simp [uPhApp?] at h
  | rem + 1, .bvar _, _, _, h, _ | rem + 1, .fvar _ _, _, _, h, _ | rem + 1, .sort _, _, _, h, _
  | rem + 1, .const _ _, _, _, h, _ | rem + 1, .lam _ _ _, _, _, h, _ | rem + 1, .forallE _ _ _, _, _, h, _
  | rem + 1, .letE _ _ _ _, _, _, h, _ | rem + 1, .lit _, _, _, h, _ | rem + 1, .proj _ _ _, _, _, h, _ => by
    simp [uPhApp?] at h

/-- If `uNestOcc names 0 0` is `false` on `uReplaceApps (uNestCanonSub names us n) k n e`, then
every occurrence of a member in `names` inside `e` carries exact universe levels `us`. -/
private theorem constsAtLevels_of_uNestOcc_false {names : List KKey} {us : List KLevel} {n : Nat} :
    ∀ {k : Nat} {e : KExpr},
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) k n e) = false →
      ConstsAtLevels names us e
  | _, .bvar _ | _, .fvar _ _ | _, .sort _ | _, .lit _ => fun _ => trivial
  | k, .const g ls => fun h => by
    simp only [uReplaceApps, uAppHole?] at h
    cases hn : n with
    | zero =>
      simp only [hn, uPhApp?, Option.bind_some] at h
      cases hsub : uNestCanonSub names us 0 g ls with
      | some res =>
        unfold uNestCanonSub at hsub
        split at hsub
        · next hls => exact fun _ => beq_iff_eq.mp hls
        · simp at hsub
      | none =>
        rw [hsub] at h
        simp only [Option.getD_none, uNestOcc] at h
        intro hmem; exact absurd ((List.contains_iff_mem.mpr hmem).symm.trans h) (by decide)
    | succ n' =>
      simp only [hn, uPhApp?, Option.bind_none, Option.getD_none, uNestOcc] at h
      intro hmem; exact absurd ((List.contains_iff_mem.mpr hmem).symm.trans h) (by decide)
  | k, .app f a => fun h => by
    simp only [uReplaceApps, uAppHole?] at h
    cases hph : uPhApp? k (.app f a) n with
    | some gv =>
      rcases gv with ⟨g, vs⟩
      rw [hph] at h
      cases hsub : uNestCanonSub names us n g vs with
      | some res =>
        unfold uNestCanonSub at hsub
        split at hsub
        · next hvs => exact constsAtLevels_of_uPhApp hph (fun _ => beq_iff_eq.mp hvs)
        · simp at hsub
      | none =>
        simp only [hsub, Option.bind_some, Option.getD_none, uNestOcc, Bool.or_eq_false_iff] at h
        exact ⟨constsAtLevels_of_uNestOcc_false h.1, constsAtLevels_of_uNestOcc_false h.2⟩
    | none =>
      simp only [hph, Option.bind_none, Option.getD_none, uNestOcc, Bool.or_eq_false_iff] at h
      exact ⟨constsAtLevels_of_uNestOcc_false h.1, constsAtLevels_of_uNestOcc_false h.2⟩
  | k, .lam t b _ => fun h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uNestOcc_false h.1, constsAtLevels_of_uNestOcc_false h.2⟩
  | k, .forallE t b _ => fun h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uNestOcc_false h.1, constsAtLevels_of_uNestOcc_false h.2⟩
  | k, .letE t v b _ => fun h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uNestOcc_false h.1.1, constsAtLevels_of_uNestOcc_false h.1.2,
      constsAtLevels_of_uNestOcc_false h.2⟩
  | k, .proj s i e => fun h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact constsAtLevels_of_uNestOcc_false (e := e) h.2

/-- Container `hget_ind` witness for `abstract_ctor_holes_spec` inside `check_aux_ctors`. -/
private theorem container_hget_ind {c : ScopedCtx} {bCblk : Bytes.Address}
    {ak : Nat} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {blkBytes : ByteArray}
    {cs_root : List (Call F)}
    (hef : CoreEnvFacts c.toCtx) (hlf : ScopedLoadFacts c)
    (hgood_root : CoreGood c cs_root)
    (hhash_blk : Hashed cs_root blkBytes)
    (haddr_blk : Address.blake3Pure blkBytes = ixAddr bCblk)
    (hde_blk : Ixon.deConstantExact blkBytes = .ok cb)
    (hcb_info : cb.info = .muts ms)
    (hak_lt : ak < 72057594037927936)
    (hprefix : ∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) :
    ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (c.κ (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr bCblk →
          ixAddr a = iprjAddr (ixAddr bCblk) (ZMod.val i) ∧
          ZMod.val i < ak ∧ ZMod.val i < 72057594037927936) := by
  intro ca ptr m1 m2 cs1 a nl ty np ni nc u blk iidx hsub ha hres ev_ci ld_ci
  have hcg1 : CoreGood c cs1 := hgood_root.sub (fun cl hcl => hsub cl (List.mem_cons_of_mem _ hcl))
  have hall_ci : c.allowedTop "Ingress::get_ci" [ca] m1 :=
    hgood_root.allowedTop (hsub _ (List.mem_cons_self ..))
  obtain ⟨_, blkBytes', _, cb', xs', ind', b, iv, _, _, _, _,
      hhash_blk', haddr_blk', hde_blk', _, hb, hidx_eq, _, _, hcb'_info, hind'⟩ :=
    Ingress.inductRecord_raw_of_get_ci ev_ci hcg1.bounded ha ld_ci
  obtain ⟨ci, hfind_ci, hci_rep⟩ := hlf.getCI ca ptr m1 m2 cs1 a ev_ci hall_ci hres.ne hcg1 ha
  rcases hci_rep with ⟨ci_v, hld_ci, hci_v⟩
  rw [ld_ci] at hld_ci; injection hld_ci with hveq
  match hci_v with
  | .induct (cv := cv) (caps := caps) _ _ hkey =>
    injection hveq with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with hblk_eq hargs; injection hargs with hidx_k _; subst hblk_eq hidx_k
    obtain ⟨b_k, i_k, hb_k, hi_k, hcv_name⟩ := hkey
    have hcv_eq : cv.name = c.κ (ixAddr a) := env_find_ind_name hfind_ci
    rw [hcv_eq] at hcv_name
    have ha_eq : ixAddr a = iprjAddr (ixAddr b_k) (ZMod.val i_k) :=
      scopedKey_inj hef hres.ne hcv_name
    have hb_eq : ixAddr b_k = ixAddr b := repAddressRef_ixAddr_unique hb_k hb
    rw [hidx_eq] at hi_k; injection hi_k with hiv; subst hiv
    refine ⟨b, iv, hb, hidx_eq, ?_⟩
    intro hbb
    have hhash_b'_root : Hashed cs_root blkBytes' :=
      hashed_mono (fun cl hcl => hsub cl (List.mem_cons_of_mem _ hcl)) hhash_blk'
    have hblk_bytes_eq : blkBytes' = blkBytes := by
      by_contra hne
      exact hgood_root.noCollision (.inl ⟨ixAddr bCblk, _, _,
        .inr (.inr ⟨hhash_blk, haddr_blk⟩), hhash_b'_root, hne, haddr_blk'.trans hbb⟩)
    rw [hblk_bytes_eq, hde_blk] at hde_blk'
    injection hde_blk' with hcb_eq; subst hcb_eq
    rw [hcb_info] at hcb'_info; injection hcb'_info with hxs_eq; subst hxs_eq
    have hiv_lt_ms : ZMod.val iv < ms.size := (Array.getElem?_eq_some_iff.mp hind').1
    have hiv_lt_ak : ZMod.val iv < ak := (hprefix (ZMod.val iv) hiv_lt_ms).mp ⟨ind', hind'⟩
    exact ⟨by rw [ha_eq, hb_eq, hbb], hiv_lt_ak, by omega⟩
  | .axio _ | .opaq _ | .defn _ _ | .thm _ _ | .quot _ _ | .ctor _ _ _ _ _ | .recr _ _ _ _ _ _ _ _ _ _ _ =>
    simp [kciEnum] at hveq

/-- Container `hconst_transfer` witness for `abstract_ctor_holes_spec` inside `check_aux_ctors`. -/
private theorem container_hconst_transfer_aux {c : ScopedCtx} {bCblk : Bytes.Address}
    {ak : Nat} {x_cblk x_cblocks : SourceValue F} {cs_root : List (Call F)}
    (hef : CoreEnvFacts c.toCtx) (hlf : ScopedLoadFacts c)
    (hgood_root : CoreGood c cs_root)
    (hmem_info : ∀ i < ak,
      Hashed cs_root (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr bCblk⟩, #[], #[], #[], #[]⟩) ∧
      (∃ cv caps, c.env.find? (c.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps))) :
    ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F)),
      (∀ cl ∈ cs1, cl ∈ cs_root) →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) m1 [bCblk] x_cblocks →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (c.κ (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, x_cblocks] m1 (.field 0) m2 cs1 →
      ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bCblk) m)).contains (c.κ (ixAddr a)) = false ∧
      c.κ (ixAddr a) = c.κ (ixAddr a) ∧ Resolved (c.κ (ixAddr a)) := by
  intro a ca xlvls xnode m1 m2 cs1 hsub hbas ld_e ha hres ev_mb
  refine ⟨?_, rfl, hres⟩
  match Obs.«KernelCheck::expr_mentions_block».obs ev_mb with
  | .Const xca _ cs_peer ld_e' ev_peer hc =>
    subst hc
    rw [ld_e] at ld_e'; injection ld_e' with h1; injection h1 with _ _ h1
    injection h1 with hca _; subst hca
    match Obs.«KernelCheck::caddr_is_peer».obs ev_peer with
    | .Induct (m2 := m_ci) (p9 := ptr) (cs15 := cs_ci) (x_ba := x_ba)
        (ev17 := ev_ci) (ld11 := ld_ci) (ev94 := ev_in) (hc111 := hc_p) .. =>
      subst hc_p
      have hcg_ci : CoreGood c cs_ci := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
      have hall_ci : c.allowedTop "Ingress::get_ci" [ca] m1 :=
        hgood_root.allowedTop (hsub _ (by simp))
      obtain ⟨rawBytes, _, cm, _, _, _, b', iv, hhash_raw, haddr_raw, hde_raw, _,
          _, _, _, _, hb', _, _, hcm_info, _, _⟩ :=
        Ingress.inductRecord_raw_of_get_ci ev_ci hcg_ci.bounded ha ld_ci
      have hbas' := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_ci.heap_extends hbas
      obtain ⟨_, hres_in⟩ := addr_list_contains_singleton_spec hbas' hb' ev_in
      rcases hres_in with ⟨h01, _⟩ | ⟨_, hne_blk⟩
      · exact absurd (Value.field.inj h01) zero_ne_one
      · cases hcnt : ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bCblk) m)).contains (c.κ (ixAddr a)) with
        | false => rfl
        | true =>
          exfalso
          have hmem := List.contains_iff_mem.mp hcnt
          simp only [List.mem_map, List.mem_range] at hmem
          obtain ⟨m, hm_lt, hm_eq⟩ := hmem
          have ha_eq : ixAddr a = iprjAddr (ixAddr bCblk) m :=
            scopedKey_inj hef hres.ne hm_eq.symm
          have hhash_m := (hmem_info m hm_lt).1
          have hhash_raw_root : Hashed cs_root rawBytes :=
            hashed_mono (fun cl hcl => hsub cl (by simp [hcl])) hhash_raw
          have hbytes_eq : rawBytes = Ixon.serConstant ⟨.iPrj ⟨m.toUInt64, ixAddr bCblk⟩, #[], #[], #[], #[]⟩ := by
            by_contra hne
            exact hgood_root.noCollision (.inl ⟨iprjAddr (ixAddr bCblk) m, _, _,
              .inr (.inr ⟨hhash_m, rfl⟩), hhash_raw_root, hne, haddr_raw.trans ha_eq⟩)
          have hde_m := Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj m.toUInt64 bCblk)
          rw [hbytes_eq, hde_m] at hde_raw
          injection hde_raw with hcm_eq
          have hinfo_eq := congrArg Ixon.Constant.info hcm_eq
          rw [hcm_info] at hinfo_eq
          injection hinfo_eq with hp_eq
          exact hne_blk (congrArg Ixon.InductiveProj.block hp_eq).symm
    | .other (v1 := v1) (m2 := m_ci) (p9 := ptr) (cs15 := cs_ci)
        (ev17 := ev_ci) (ld11 := ld_ci) (hne112 := hne_ind) (hc118 := hc_p) .. =>
      subst hc_p
      have hcg_ci : CoreGood c cs_ci := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
      cases hcnt : ((List.range ak).map fun m => c.κ (iprjAddr (ixAddr bCblk) m)).contains (c.κ (ixAddr a)) with
      | false => rfl
      | true =>
        exfalso
        have hmem := List.contains_iff_mem.mp hcnt
        simp only [List.mem_map, List.mem_range] at hmem
        obtain ⟨m, hm_lt, hm_eq⟩ := hmem
        have ha_eq : ixAddr a = iprjAddr (ixAddr bCblk) m :=
          scopedKey_inj hef hres.ne hm_eq.symm
        obtain ⟨_, rawBytes, cm, _, hhash_raw, haddr_raw, hde_raw, _, _, _, hraw_res⟩ :=
          Ingress.get_ci_spec hcg_ci.bounded ha ev_ci
        have hhash_m := (hmem_info m hm_lt).1
        have hhash_raw_root : Hashed cs_root rawBytes :=
          hashed_mono (fun cl hcl => hsub cl (by simp [hcl])) hhash_raw
        have hbytes_eq : rawBytes = Ixon.serConstant ⟨.iPrj ⟨m.toUInt64, ixAddr bCblk⟩, #[], #[], #[], #[]⟩ := by
          by_contra hne
          exact hgood_root.noCollision (.inl ⟨iprjAddr (ixAddr bCblk) m, _, _,
            .inr (.inr ⟨hhash_m, rfl⟩), hhash_raw_root, hne, haddr_raw.trans ha_eq⟩)
        have hde_m := Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj m.toUInt64 bCblk)
        rw [hbytes_eq, hde_m] at hde_raw
        injection hde_raw with hcm_eq; subst hcm_eq
        rcases hraw_res with ⟨_, _, _, _, _, v_ind, _, _, _, _, _, _, hld_ind,
          _, _, _, _, _, _, _, _, _, _, hv_ind, _⟩
        rw [ld_ci] at hld_ind; injection hld_ind with hv1; subst hv1
        exact hne_ind [_, _, _, _, _, _, _, _] rfl hv_ind
  | .BVar _ ld' .. | .Srt _ ld' .. | .Lit _ ld' .. | .App_n1 _ _ _ _ ld' ..
  | .App_other _ _ _ _ _ _ ld' .. | .Lam_n1 _ _ _ _ _ ld' .. | .Lam_other _ _ _ _ _ _ _ ld' ..
  | .Forall_n1 _ _ _ _ _ ld' .. | .Forall_other _ _ _ _ _ _ _ ld' ..
  | .Let_n1 _ _ _ _ _ ld' .. | .Let_other_n1 _ _ _ _ _ _ _ _ ld' ..
  | .Let_other_other _ _ _ _ _ _ _ _ _ _ ld' .. | .Proj _ _ _ _ ld' .. =>
    rw [ld_e] at ld'; simp at ld'

private theorem exprNoFvarIn_of_fvarsBelow {lo hi d : Nat} {e : KExpr}
    (hfb : e.fvarsBelow d) (hle : d ≤ lo) :
    exprNoFvarIn lo hi e = true := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar j _ =>
    have hj : j < d := hfb
    simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega
  | app f a ihf iha =>
    simp [exprNoFvarIn, ihf hfb.1, iha hfb.2]
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    simp [exprNoFvarIn, iht hfb.1, ihb hfb.2]
  | letE t v b _ iht ihv ihb =>
    simp [exprNoFvarIn, iht hfb.1, ihv hfb.2.1, ihb hfb.2.2]
  | proj _ _ e ihe => exact ihe hfb

private theorem exprNoFvarIn_mkAppN {lo hi : Nat} :
    ∀ {f : KExpr} {as : List KExpr},
      exprNoFvarIn lo hi f = true →
      (∀ a ∈ as, exprNoFvarIn lo hi a = true) →
      exprNoFvarIn lo hi (Expr.mkAppN f as) = true
  | _, [], hf, _ => hf
  | f, a :: rest, hf, has =>
    exprNoFvarIn_mkAppN (f := .app f a) (as := rest)
      (by simp [exprNoFvarIn, hf, has a (.head _)])
      (fun x hx => has x (.tail _ hx))

private theorem typesRep_to_len {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {d : Nat} {x_types : SourceValue F},
      TypesRep κ Γ h d x_types →
      ∃ d₀, d₀ ≤ d ∧ RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (d - d₀) ()) x_types
  | d, _, .nil cell =>
    ⟨d, Nat.le_refl _, by rw [Nat.sub_self]; exact .nil cell⟩
  | d + 1, _, .cons cell _ rr => by
    obtain ⟨d₀, hd₀, hrep⟩ := typesRep_to_len rr
    refine ⟨d₀, by omega, ?_⟩
    have hsub : d + 1 - d₀ = (d - d₀) + 1 := by omega
    rw [hsub, List.replicate_succ]
    exact .cons cell trivial hrep

private theorem typesLen_mono {h₁ h₂ : Heap F} {n : Nat} {p : SourceValue F}
    (ext : Heap.Extends h₁ h₂)
    (h : RepList kexprListEnum (fun _ _ _ => True) h₁ (List.replicate n ()) p) :
    RepList kexprListEnum (fun _ _ _ => True) h₂ (List.replicate n ()) p :=
  repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ _ => trivial) ext h

private theorem depth_lt_of_typesLen {h h_cl : Heap F} {d d₀ : Nat} {x_types : SourceValue F}
    {cs_root : List (Call F)} {cl : Call F}
    (hbd : IxVM.Consistency.Bounded cs_root)
    (hd₀ : d₀ ≤ d) (hd₀_lt : d₀ < 72057594037927936)
    (hext : Heap.Extends h h_cl)
    (hcl : cl ∈ cs_root) (harg : x_types ∈ cl.args) (hheap : cl.heap = h_cl)
    (hlen : RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (d - d₀) ()) x_types) :
    d < 144115188075855872 := by
  have hlt := RomBound.bounded_length_lt hbd hcl harg (hheap ▸ typesLen_mono hext hlen)
  simp only [List.length_replicate] at hlt
  omega

private theorem build_root_holes_typesLen {d₀ nP : Nat} {x_pl : SourceValue F}
    (hd₀ : d₀ ≤ nP) :
    ∀ (as_suf : List Bytes.Address) (pos : Nat)
      {x_ta x_acc_types x_acc_ars x_acc_vals x_rt x_ra x_rv : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_suf x_ta →
      RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (nP + pos - d₀) ()) x_acc_types →
      ObsFn W "KernelModeled::build_root_holes"
        [x_ta, .field (nP : F), x_pl, .field (pos : F), x_acc_types, x_acc_ars, x_acc_vals]
        h (.tuple [x_rt, x_ra, x_rv]) h' cs →
      RepList kexprListEnum (fun _ _ _ => True) h'
        (List.replicate (nP + pos + as_suf.length - d₀) ()) x_rt := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro pos x_ta x_acc_types x_acc_ars x_acc_vals x_rt x_ra x_rv h h' cs hta hlen ev
    match Obs.«KernelModeled::build_root_holes».obs ev with
    | .Nil _ hr hh' _ =>
      subst hh'
      injection hr with hl; injection hl with h1 _; subst h1
      simpa using hlen
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hta ld).choose_spec.choose_spec.1 (by simp)
  | cons a_pos rest ih =>
    intro pos x_ta x_acc_types x_acc_ars x_acc_vals x_rt x_ra x_rv h h' cs hta hlen ev
    match Obs.«KernelModeled::build_root_holes».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hta ld) (by simp)
    | .Cons _ x_rest m1 _ _ _ _ _ _ _ _ _ _ _ m2 _ v_lift m3 _ _ m4 _ _ m_c _ _ _ vpos' m_ty m_ar m_vl
        ld ev_ci _ ev_peel ev_lift hm_c ev_bv ev_app op_add hm_ty hm_ar hm_vl ev_rec _ =>
      obtain ⟨_, rest', hcons, _, hrest⟩ := RepList.cons_of_load hta ld
      injection hcons with _ hrest'; subst hrest'
      have e_c : Heap.Extends m3 m_c := by rw [hm_c]; exact Heap.Extends.snoc _ _
      have e04 : Heap.Extends h m4 :=
        ev_ci.heap_extends.trans (ev_peel.heap_extends.trans
          (ev_lift.heap_extends.trans (e_c.trans (ev_bv.heap_extends.trans ev_app.heap_extends))))
      have e_ty : Heap.Extends m4 m_ty := by rw [hm_ty]; exact Heap.Extends.snoc _ _
      have e_ar : Heap.Extends m_ty m_ar := by rw [hm_ar]; exact Heap.Extends.snoc _ _
      have e_vl : Heap.Extends m_ar m_vl := by rw [hm_vl]; exact Heap.Extends.snoc _ _
      have hlen_ty : RepList kexprListEnum (fun _ _ _ => True) m_ty
          (List.replicate (nP + (pos + 1) - d₀) ()) (.ptr (.enum kexprListEnum) m4.length) := by
        have hsub : nP + (pos + 1) - d₀ = (nP + pos - d₀) + 1 := by omega
        rw [hsub, List.replicate_succ, hm_ty]
        have hcell : (m4 ++ [.construct kexprListEnum "Cons" [v_lift, x_acc_types]])[m4.length]? =
            some (.construct kexprListEnum "Cons" [v_lift, x_acc_types]) := by simp [kexprListEnum]
        exact .cons hcell trivial (typesLen_mono (e04.trans (Heap.Extends.snoc _ _)) hlen)
      have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := evalBinOp_add_nat pos 1 op_add
      subst hvpos
      have hrec := ih (pos + 1)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          (e04.trans (e_ty.trans (e_ar.trans e_vl))) hrest)
        (typesLen_mono (e_ar.trans e_vl) hlen_ty) ev_rec
      have heq : nP + (pos + 1) + rest.length - d₀ = nP + pos + (a_pos :: rest).length - d₀ := by
        simp; omega
      rwa [heq] at hrec

private theorem prepare_cont_holes_typesLen {d₀ nP base_hi : Nat}
    {x_block x_blocks x_cblk x_pArgs x_c_sp x_us x_lvl0 : SourceValue F}
    (hd₀ : d₀ ≤ base_hi) :
    ∀ (as_suf : List Bytes.Address) (pos : Nat)
      {x_members x_acc_types x_acc_ars x_acc_vals x_ct x_ca x_cv : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      RepList derivedEntryListEnum
        (fun hp a v => ∃ x_a x_f x_s x_u, v = .tuple [x_a, x_f, x_s, x_u] ∧
          Bytes.RepAddressRef addrTy hp a x_a) h as_suf x_members →
      RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (base_hi + pos - d₀) ()) x_acc_types →
      ObsFn W "KernelModeled::prepare_cont_holes"
        [x_block, x_blocks, x_cblk, x_members, x_pArgs, x_c_sp, x_us,
          .field (nP : F), .field (base_hi : F), x_lvl0, .field (pos : F),
          x_acc_types, x_acc_ars, x_acc_vals]
        h (.tuple [x_ct, x_ca, x_cv]) h' cs →
      RepList kexprListEnum (fun _ _ _ => True) h'
        (List.replicate (base_hi + pos + as_suf.length - d₀) ()) x_ct := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro pos x_members x_acc_types x_acc_ars x_acc_vals x_ct x_ca x_cv h h' cs hmem hlen ev
    match Obs.«KernelModeled::prepare_cont_holes».obs ev with
    | .Nil _ hr hh' _ =>
      subst hh'
      injection hr with hl; injection hl with h1 _; subst h1
      simpa using hlen
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hmem ld).choose_spec.choose_spec.1 (by simp)
  | cons a_pos rest ih =>
    intro pos x_members x_acc_types x_acc_ars x_acc_vals x_ct x_ca x_cv h h' cs hmem hlen ev
    match Obs.«KernelModeled::prepare_cont_holes».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hmem ld) (by simp)
    | .Cons x_rest _ _ _ _ m1 _ _ _ _ _ _ _ _ _ _ _ m2 _ _ m3 _ _ m4 _ _ m5 _ _ m6 _ _ m7 _ _ m8 _
        v_lift m9 _ _ m10 _ m_c _ vpos' m_ty m_ar m_vl
        ld ev_ci _ _ ev_aeq _ ev_lus _ ev_lpa _ ev_il ev_ifp ev_cid ev_leq _ ev_lift
        hm_c ev_app op_add hm_ty hm_ar hm_vl ev_rec _ =>
      obtain ⟨_, rest', hcons, _, hrest⟩ := RepList.cons_of_load hmem ld
      injection hcons with _ hrest'; subst hrest'
      have e_c : Heap.Extends m9 m_c := by rw [hm_c]; exact Heap.Extends.snoc _ _
      have e010 : Heap.Extends h m10 :=
        ev_ci.heap_extends.trans (ev_aeq.heap_extends.trans (ev_lus.heap_extends.trans
          (ev_lpa.heap_extends.trans (ev_il.heap_extends.trans (ev_ifp.heap_extends.trans
            (ev_cid.heap_extends.trans (ev_leq.heap_extends.trans
              (ev_lift.heap_extends.trans (e_c.trans ev_app.heap_extends)))))))))
      have e_ty : Heap.Extends m10 m_ty := by rw [hm_ty]; exact Heap.Extends.snoc _ _
      have e_ar : Heap.Extends m_ty m_ar := by rw [hm_ar]; exact Heap.Extends.snoc _ _
      have e_vl : Heap.Extends m_ar m_vl := by rw [hm_vl]; exact Heap.Extends.snoc _ _
      have hlen_ty : RepList kexprListEnum (fun _ _ _ => True) m_ty
          (List.replicate (base_hi + (pos + 1) - d₀) ()) (.ptr (.enum kexprListEnum) m10.length) := by
        have hsub : base_hi + (pos + 1) - d₀ = (base_hi + pos - d₀) + 1 := by omega
        rw [hsub, List.replicate_succ, hm_ty]
        have hcell : (m10 ++ [.construct kexprListEnum "Cons" [v_lift, x_acc_types]])[m10.length]? =
            some (.construct kexprListEnum "Cons" [v_lift, x_acc_types]) := by simp [kexprListEnum]
        exact .cons hcell trivial (typesLen_mono (e010.trans (Heap.Extends.snoc _ _)) hlen)
      have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := evalBinOp_add_nat pos 1 op_add
      subst hvpos
      have hrec := ih (pos + 1)
        (repList_heapMono₂ derivedEntryListEnum
          (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
            ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩)
          (e010.trans (e_ty.trans (e_ar.trans e_vl))) hrest)
        (typesLen_mono (e_ar.trans e_vl) hlen_ty) ev_rec
      have heq : base_hi + (pos + 1) + rest.length - d₀ = base_hi + pos + (a_pos :: rest).length - d₀ := by
        simp; omega
      rwa [heq] at hrec

/-- Fixed outer invariants shared across all 5 mutually recursive Pass 3 / Pass 4 functions. -/
private structure PosShared where
  cS₀ : ScopedCtx
  b₀ : Bytes.Address
  memberNames : List KKey
  nP : Nat
  nIdxs : List Nat
  resSort : KLevel
  rootTargets : List KExpr
  wsGoal : KExpr → KExpr → Prop
  addrOk : _root_.Address → Prop
  Γ_root : Nat → KExpr
  d₀ : Nat
  x_rc : SourceValue F
  x_block : SourceValue F
  x_blocks : SourceValue F
  x_derived : SourceValue F
  x_lvl0 : SourceValue F
  x_types_root : SourceValue F
  x_root_ars : SourceValue F
  x_root_vals : SourceValue F
  h_root : Heap F
  cs_root : List (Call F)
  hnIdx_len : nIdxs.length = memberNames.length
  hnIdx_lt : ∀ ni ∈ nIdxs, ni < 72057594037927936
  hd₀_le : d₀ ≤ nP
  hnP_lt : nP < 72057594037927936
  hroot_hi_lt : nP + memberNames.length < 144115188075855872
  hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none
  hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
    memberNames.contains (cS₀.κ (ixAddr a)) = false
  haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
    KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a))
  haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T
  hwt : ∀ {xty xtys r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {E : KExpr},
    Heap.Extends h_root h →
    (∀ cl ∈ cs, cl ∈ cs_root) →
    TmOExact (Core.keyOf cS₀.t) h E xty →
    AddrIn addrOk (Core.keyOf cS₀.t) E →
    ObsFn W "KernelCheck::whnf_tele" [x_rc, xty, xtys] h r h' cs →
    ∃ ws : KExpr, wsGoal E ws ∧ TmOExact (Core.keyOf cS₀.t) h' ws r
  hroot_targets_len : rootTargets.length = memberNames.length
  hroot_targets_addrIn : ∀ t ∈ rootTargets, AddrIn addrOk (Core.keyOf cS₀.t) t
  hef₀ : CoreEnvFacts cS₀.toCtx
  hlf₀ : ScopedLoadFacts cS₀
  hcont₀ : InstalledContFacts cS₀
  hgood_root : CoreGood cS₀ cs_root
  hrc : RCRep cS₀.t cS₀.lim h_root x_rc
  hb₀ : Bytes.RepAddressRef addrTy h_root b₀ x_block
  hlvl0 : RepKLevel h_root resSort x_lvl0
  hty_root : TypesRep cS₀.κ Γ_root h_root (nP + memberNames.length) x_types_root
  hlen_root : RepList kexprListEnum (fun _ _ _ => True) h_root
    (List.replicate (nP + memberNames.length - d₀) ()) x_types_root
  hsc_root : GhostScoped Γ_root (nP + memberNames.length)
  hars_root : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h_root
    nIdxs.reverse x_root_ars
  hvals_root : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h_root
    rootTargets.reverse x_root_vals

private def PosShared.rootCtx (S : PosShared) : ModeledPosCtx .anon :=
  ⟨S.memberNames, S.nP, S.nIdxs, [], some S.resSort⟩

/-- Per-frame state relating a `ModeledPosCtx` and its concrete hole `targets` to its heap
`x_types_base`, `x_holes_ar`, and `x_hole_vals`. -/
private structure CtxState (S : PosShared) (ctx : ModeledPosCtx .anon) (targets : List KExpr)
    (Γ_base : Nat → KExpr) (h : Heap F) (x_types_base x_holes_ar x_hole_vals : SourceValue F) : Prop where
  names_eq : ctx.names = S.memberNames
  nP_eq : ctx.nP = S.nP
  nIdxs_eq : ctx.nIdxs = S.nIdxs
  sort_eq : ctx.sort = some S.resSort
  hi_lt : ctx.hi < 144115188075855872
  holeAr_lt : ∀ m < ctx.totalHoles, ctx.holeAr m < 72057594037927936
  agree_root : ∀ i < S.nP + S.memberNames.length, Γ_base i = S.Γ_root i
  ty_base : TypesRep S.cS₀.κ Γ_base h ctx.hi x_types_base
  len_base : RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (ctx.hi - S.d₀) ()) x_types_base
  sc_base : GhostScoped Γ_base ctx.hi
  ars_rep : ∃ holes_ar : List Nat,
    holes_ar.length = ctx.totalHoles ∧
    (∀ m < ctx.totalHoles, holes_ar[ctx.totalHoles - 1 - m]? = some (ctx.holeAr m)) ∧
    RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h holes_ar x_holes_ar
  targets_len : targets.length = ctx.totalHoles
  vals_rep : ∃ targets_ex : List KExpr,
    targets_ex.length = ctx.totalHoles ∧
    (∀ m < ctx.totalHoles, ExprEqPW (targets.getD m (.sort .zero)) (targets_ex.getD m (.sort .zero))) ∧
    (∀ t ∈ targets_ex, AddrIn S.addrOk (Core.keyOf S.cS₀.t) t) ∧
    RepList kexprListEnum (TmOExact (Core.keyOf S.cS₀.t)) h targets_ex.reverse x_hole_vals

private theorem CtxState.mono {S : PosShared} {ctx : ModeledPosCtx .anon} {targets : List KExpr}
    {Γ_base : Nat → KExpr} {h₁ h₂ : Heap F} {x_tb x_ha x_hv : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (st : CtxState S ctx targets Γ_base h₁ x_tb x_ha x_hv) :
    CtxState S ctx targets Γ_base h₂ x_tb x_ha x_hv where
  names_eq := st.names_eq
  nP_eq := st.nP_eq
  nIdxs_eq := st.nIdxs_eq
  sort_eq := st.sort_eq
  hi_lt := st.hi_lt
  holeAr_lt := st.holeAr_lt
  agree_root := st.agree_root
  ty_base := st.ty_base.mono ext
  len_base := typesLen_mono ext st.len_base
  sc_base := st.sc_base
  ars_rep :=
    let ⟨ha, hl, hg, hr⟩ := st.ars_rep
    ⟨ha, hl, hg, repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) ext hr⟩
  targets_len := st.targets_len
  vals_rep :=
    let ⟨tex, hl, heq, haddr, hr⟩ := st.vals_rep
    ⟨tex, hl, heq, haddr, tmOExactList_mono ext hr⟩

private theorem CtxState.root (S : PosShared) {h : Heap F} (ext : Heap.Extends S.h_root h) :
    CtxState S S.rootCtx S.rootTargets S.Γ_root h S.x_types_root S.x_root_ars S.x_root_vals where
  names_eq := rfl
  nP_eq := rfl
  nIdxs_eq := rfl
  sort_eq := rfl
  hi_lt := by simpa [PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k] using S.hroot_hi_lt
  holeAr_lt := fun m hm => by
    have hmk : m < S.nIdxs.length := by
      simpa [PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, S.hnIdx_len] using hm
    have h1 : S.rootCtx.holeAr m = S.nIdxs.getD m 0 :=
      ModeledPosCtx.holeAr_lt_k (by simpa [PosShared.rootCtx, ModeledPosCtx.k, S.hnIdx_len] using hmk)
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmk, Option.getD_some]
    exact S.hnIdx_lt _ (List.getElem_mem hmk)
  agree_root := fun _ _ => rfl
  ty_base := by simpa [PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k] using S.hty_root.mono ext
  len_base := by simpa [PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k] using typesLen_mono ext S.hlen_root
  sc_base := by simpa [PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k] using S.hsc_root
  ars_rep := by
    refine ⟨S.nIdxs.reverse, by simp [PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, S.hnIdx_len],
      ?_, repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) ext S.hars_root⟩
    intro m hm
    have hmk : m < S.nIdxs.length := by
      simpa [PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, S.hnIdx_len] using hm
    have hrev : S.nIdxs.reverse[S.nIdxs.length - 1 - m]? = S.nIdxs[m]? := by
      rw [List.getElem?_reverse (by omega)]
      congr 1; omega
    have hth : S.rootCtx.totalHoles = S.nIdxs.length := by
      simp [PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, S.hnIdx_len]
    rw [hth, hrev, List.getElem?_eq_getElem hmk]
    congr 1
    have h1 : S.rootCtx.holeAr m = S.nIdxs.getD m 0 :=
      ModeledPosCtx.holeAr_lt_k (by simpa [PosShared.rootCtx, ModeledPosCtx.k, S.hnIdx_len] using hmk)
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmk, Option.getD_some]
  targets_len := by simp [PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, S.hroot_targets_len]
  vals_rep :=
    ⟨S.rootTargets, by simp [PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, S.hroot_targets_len],
      fun _ _ => ExprEqPW.refl _, S.hroot_targets_addrIn, tmOExactList_mono ext S.hvals_root⟩

private theorem CtxState.resetCont_eq {S : PosShared} {ctx : ModeledPosCtx .anon} {targets : List KExpr}
    {Γ_base : Nat → KExpr} {h : Heap F} {x_tb x_ha x_hv : SourceValue F}
    (st : CtxState S ctx targets Γ_base h x_tb x_ha x_hv) :
    ctx.resetCont = S.rootCtx := by
  cases ctx with
  | mk names nP nIdxs extraArs sort =>
    simp only [ModeledPosCtx.resetCont, PosShared.rootCtx]
    have h1 := st.names_eq; have h2 := st.nP_eq; have h3 := st.nIdxs_eq; have h4 := st.sort_eq
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4; rfl

private theorem CtxState.pushCont {S : PosShared} {ctxBase : ModeledPosCtx .anon}
    {baseTargets baseTargets_ex newTargets newTargets_ex : List KExpr}
    {Γ_base Γ_cont : Nat → KExpr} {cIdxs base_ars : List Nat} {h : Heap F}
    {x_tb x_ha x_hv x_ct x_ca x_cv : SourceValue F}
    (st : CtxState S ctxBase baseTargets Γ_base h x_tb x_ha x_hv)
    (hlen_ba : base_ars.length = ctxBase.totalHoles)
    (hget_ba : ∀ m < ctxBase.totalHoles, base_ars[ctxBase.totalHoles - 1 - m]? = some (ctxBase.holeAr m))
    (hhi_lt : ctxBase.hi + cIdxs.length < 144115188075855872)
    (hc_lt : ∀ c (hc : c < cIdxs.length), cIdxs[c] < 72057594037927936)
    (hagree : ∀ i < ctxBase.hi, Γ_cont i = Γ_base i)
    (hty : TypesRep S.cS₀.κ Γ_cont h (ctxBase.hi + cIdxs.length) x_ct)
    (hlen : RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (ctxBase.hi + cIdxs.length - S.d₀) ()) x_ct)
    (hsc : GhostScoped Γ_cont (ctxBase.hi + cIdxs.length))
    (hars : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h (cIdxs.reverse ++ base_ars) x_ca)
    (hlen_bex : baseTargets_ex.length = ctxBase.totalHoles)
    (heq_base : ∀ m < ctxBase.totalHoles,
      ExprEqPW (baseTargets.getD m (.sort .zero)) (baseTargets_ex.getD m (.sort .zero)))
    (haddr_base : ∀ t ∈ baseTargets_ex, AddrIn S.addrOk (Core.keyOf S.cS₀.t) t)
    (hlen_nt : newTargets.length = cIdxs.length)
    (hlen_nex : newTargets_ex.length = cIdxs.length)
    (heq_new : ∀ c < cIdxs.length,
      ExprEqPW (newTargets.getD c (.sort .zero)) (newTargets_ex.getD c (.sort .zero)))
    (haddr_new : ∀ t ∈ newTargets_ex, AddrIn S.addrOk (Core.keyOf S.cS₀.t) t)
    (hvals : RepList kexprListEnum (TmOExact (Core.keyOf S.cS₀.t)) h
      (newTargets_ex.reverse ++ baseTargets_ex.reverse) x_cv) :
    CtxState S (ctxBase.pushCont cIdxs) (baseTargets ++ newTargets) Γ_cont h x_ct x_ca x_cv where
  names_eq := st.names_eq
  nP_eq := st.nP_eq
  nIdxs_eq := st.nIdxs_eq
  sort_eq := st.sort_eq
  hi_lt := by rw [ModeledPosCtx.hi_pushCont]; exact hhi_lt
  holeAr_lt := fun m hm => by
    rw [ModeledPosCtx.totalHoles_pushCont] at hm
    by_cases hlt : m < ctxBase.totalHoles
    · rw [ModeledPosCtx.holeAr_pushCont_lt ctxBase cIdxs hlt]; exact st.holeAr_lt m hlt
    · have hm_eq : m = ctxBase.totalHoles + (m - ctxBase.totalHoles) := by omega
      rw [hm_eq, ModeledPosCtx.holeAr_pushCont_add, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hc_lt (m - ctxBase.totalHoles) (by omega)
  agree_root := fun i hi => by
    have hhi_root : S.nP + S.memberNames.length ≤ ctxBase.hi := by
      simp only [ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k, st.nP_eq, st.names_eq]
      omega
    exact (hagree i (by omega)).trans (st.agree_root i hi)
  ty_base := by rw [ModeledPosCtx.hi_pushCont]; exact hty
  len_base := by rw [ModeledPosCtx.hi_pushCont]; exact hlen
  sc_base := by rw [ModeledPosCtx.hi_pushCont]; exact hsc
  ars_rep := by
    refine ⟨cIdxs.reverse ++ base_ars, ?_, ?_, hars⟩
    · rw [List.length_append, List.length_reverse, hlen_ba, ModeledPosCtx.totalHoles_pushCont]; omega
    · intro m hm
      rw [ModeledPosCtx.totalHoles_pushCont] at hm
      rw [ModeledPosCtx.totalHoles_pushCont]
      by_cases hlt : m < ctxBase.totalHoles
      · have hge : cIdxs.reverse.length ≤ ctxBase.totalHoles + cIdxs.length - 1 - m := by
          rw [List.length_reverse]; omega
        rw [List.getElem?_append_right hge, List.length_reverse]
        have hidx : ctxBase.totalHoles + cIdxs.length - 1 - m - cIdxs.length = ctxBase.totalHoles - 1 - m := by omega
        rw [hidx, hget_ba m hlt, ModeledPosCtx.holeAr_pushCont_lt ctxBase cIdxs hlt]
      · have hlt_rev : ctxBase.totalHoles + cIdxs.length - 1 - m < cIdxs.reverse.length := by
          rw [List.length_reverse]; omega
        rw [List.getElem?_append_left hlt_rev, List.getElem?_reverse (by rw [List.length_reverse] at hlt_rev; exact hlt_rev)]
        have hidx : cIdxs.length - 1 - (ctxBase.totalHoles + cIdxs.length - 1 - m) = m - ctxBase.totalHoles := by omega
        rw [hidx, List.getElem?_eq_getElem (by omega)]
        congr 1
        have h1 := ModeledPosCtx.holeAr_pushCont_add ctxBase cIdxs (c := m - ctxBase.totalHoles)
        have hm_eq : ctxBase.totalHoles + (m - ctxBase.totalHoles) = m := by omega
        rw [hm_eq] at h1
        rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  targets_len := by
    rw [List.length_append, st.targets_len, hlen_nt, ModeledPosCtx.totalHoles_pushCont]
  vals_rep := by
    refine ⟨baseTargets_ex ++ newTargets_ex,
      by rw [List.length_append, hlen_bex, hlen_nex, ModeledPosCtx.totalHoles_pushCont], ?_, ?_,
      by rwa [List.reverse_append]⟩
    · intro m hm
      rw [ModeledPosCtx.totalHoles_pushCont] at hm
      by_cases hlt : m < ctxBase.totalHoles
      · have h1 : (baseTargets ++ newTargets).getD m (.sort .zero) = baseTargets.getD m (.sort .zero) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [st.targets_len]; exact hlt)]
        have h2 : (baseTargets_ex ++ newTargets_ex).getD m (.sort .zero) = baseTargets_ex.getD m (.sort .zero) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_bex]; exact hlt)]
        rw [h1, h2]
        exact heq_base m hlt
      · have hge1 : baseTargets.length ≤ m := by rw [st.targets_len]; omega
        have h1 : (baseTargets ++ newTargets).getD m (.sort .zero) =
            newTargets.getD (m - ctxBase.totalHoles) (.sort .zero) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1, st.targets_len,
            List.getD_eq_getElem?_getD]
        have hge2 : baseTargets_ex.length ≤ m := by rw [hlen_bex]; omega
        have h2 : (baseTargets_ex ++ newTargets_ex).getD m (.sort .zero) =
            newTargets_ex.getD (m - ctxBase.totalHoles) (.sort .zero) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge2, hlen_bex,
            List.getD_eq_getElem?_getD]
        rw [h1, h2]
        exact heq_new (m - ctxBase.totalHoles) (by omega)
    · intro t ht
      rcases List.mem_append.mp ht with h1 | h2
      · exact haddr_base t h1
      · exact haddr_new t h2

/-! ### Mutual strong-induction predicates (`P_aug`, `P_fields`, `P_group`, `P_group_go`, `P_aux_ctors`) -/

private def P_aug (S : PosShared) (n : Nat) : Prop :=
  ∀ {ctx : ModeledPosCtx .anon} {targets : List KExpr} {Γ_base Γ : Nat → KExpr} {depth : Nat}
    {forb : List Nat} {dom ws : KExpr}
    {x_dom x_ws x_holes_ar x_types x_forb x_types_base x_hole_vals r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    Heap.Extends S.h_root h →
    (∀ cl ∈ cs, cl ∈ S.cs_root) →
    CtxState S ctx targets Γ_base h x_types_base x_holes_ar x_hole_vals →
    ctx.hi ≤ depth →
    depth < 144115188075855872 →
    (∀ i < ctx.hi, Γ i = Γ_base i) →
    TypesRep S.cS₀.κ Γ h depth x_types →
    RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (depth - S.d₀) ()) x_types →
    GhostScoped Γ depth →
    (∀ f ∈ forb, ctx.hi ≤ f ∧ f < depth) →
    RepList fieldListEnum (fun _ (x : Nat) v => v = .field (x : F)) h forb x_forb →
    Tm S.cS₀.κ depth Γ h 0 dom x_dom →
    TmOExact (Core.keyOf S.cS₀.t) h ws x_ws →
    ObsFn W "KernelModeled::check_modeled_pos_aug"
      [S.x_rc, x_dom, x_ws, S.x_block, S.x_blocks, S.x_derived,
        .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
        .field (ctx.hi : F), x_holes_ar, .field (depth : F), x_types, x_forb,
        S.x_lvl0, x_types_base, S.x_types_root, S.x_root_ars, x_hole_vals, S.x_root_vals]
      h r h' cs →
    ∃ domNf : KExpr,
      (r = .field 0 ∨ r = .field 1) ∧
      ModeledPosFieldD rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx targets depth dom domNf ∧
      (r = .field 0 → exprNoFvarIn S.nP ctx.hi domNf = true) ∧
      (∀ f ∈ forb, exprNoFvarIn f (f + 1) domNf = true) ∧
      ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (depth - ctx.hi) 0 domNf) ws

private def P_fields (S : PosShared) (n : Nat) : Prop :=
  ∀ {ctx : ModeledPosCtx .anon} {targets : List KExpr} {Γ_base Γ : Nat → KExpr}
    {base nf j target_m : Nat} {forb : List Nat} {cur : KExpr}
    {x_ty x_holes_ar x_types x_forb x_types_base x_hole_vals r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    Heap.Extends S.h_root h →
    (∀ cl ∈ cs, cl ∈ S.cs_root) →
    CtxState S ctx targets Γ_base h x_types_base x_holes_ar x_hole_vals →
    ctx.hi ≤ base →
    base + j < 144115188075855872 →
    nf < 72057594037927936 →
    target_m < ctx.totalHoles →
    (∀ i < ctx.hi, Γ i = Γ_base i) →
    TypesRep S.cS₀.κ Γ h (base + j) x_types →
    RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (base + j - S.d₀) ()) x_types →
    GhostScoped Γ (base + j) →
    (∀ f ∈ forb, ctx.hi ≤ f ∧ f < base + j) →
    RepList fieldListEnum (fun _ (x : Nat) v => v = .field (x : F)) h forb x_forb →
    Tm S.cS₀.κ (base + j) Γ h 0 cur x_ty →
    ObsFn W "KernelModeled::check_modeled_pos_fields"
      [S.x_rc, x_ty, .field (nf : F), .field ((ctx.totalHoles - 1 - target_m : Nat) : F),
        .field (ctx.holeAr target_m : F), S.x_block, S.x_blocks, S.x_derived,
        .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
        .field (ctx.hi : F), x_holes_ar, .field ((base + j : Nat) : F), x_types, x_forb,
        S.x_lvl0, x_types_base, S.x_types_root, S.x_root_ars, x_hole_vals, S.x_root_vals]
      h r h' cs →
    ∃ (ords : List Bool) (domNfs resArgs : List KExpr),
      ords.length = nf ∧ domNfs.length = nf ∧
      ModeledPosTeleD rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx targets
        base nf j cur ords domNfs target_m resArgs ∧
      (∀ nf' ∈ domNfs, ∀ f ∈ forb, exprNoFvarIn f (f + 1) nf' = true) ∧
      (∀ a ∈ resArgs, ∀ f ∈ forb, exprNoFvarIn f (f + 1) a = true)

private def P_group (S : PosShared) (n : Nat) : Prop :=
  ∀ {ctxBase : ModeledPosCtx .anon} {baseTargets : List KExpr} {Γ_base : Nat → KExpr}
    {bCblk : Bytes.Address} {us : List KLevel} {pArgs c_sp_ex : List KExpr}
    {x_cblk x_pArgs x_c_sp x_us x_base_ars x_base_types x_base_vals r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    Heap.Extends S.h_root h →
    (∀ cl ∈ cs, cl ∈ S.cs_root) →
    CtxState S ctxBase baseTargets Γ_base h x_base_types x_base_ars x_base_vals →
    (∃ i cm ip cv caps,
      S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) ∧
      Ix.Cert.recordAt S.cS₀.E (iprjAddr (ixAddr bCblk) i) = some cm ∧
      cm.info = .iPrj ip ∧ ip.block = ixAddr bCblk) →
    Bytes.RepAddressRef addrTy h bCblk x_cblk →
    RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ_base hp 0 A p) h pArgs x_pArgs →
    c_sp_ex.length = pArgs.length →
    (∀ i < pArgs.length, ExprEqPW
      (substHolesConcrete ctxBase.nP ctxBase.hi baseTargets 0 0 (pArgs.getD i (.sort .zero)))
      (c_sp_ex.getD i (.sort .zero))) →
    (∀ e ∈ c_sp_ex, AddrIn S.addrOk (Core.keyOf S.cS₀.t) e) →
    RepList kexprListEnum (TmOExact (Core.keyOf S.cS₀.t)) h c_sp_ex x_c_sp →
    LvListRep h us x_us →
    ObsFn W "KernelModeled::check_cont_group"
      [S.x_rc, S.x_block, S.x_blocks, x_cblk, x_pArgs, x_c_sp, x_us, S.x_derived,
        .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
        .field (ctxBase.hi : F), x_base_ars, x_base_types, x_base_vals,
        S.x_lvl0, S.x_types_root, S.x_root_ars, S.x_root_vals]
      h r h' cs →
    ∃ (ak : Nat) (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (addrs : List Bytes.Address)
      (blkBytes : ByteArray) (cIdxs : List Nat) (instTys : List KExpr)
      (hlen_a : addrs.length = ak),
      let grpNames := (List.range ak).map fun m => S.cS₀.κ (iprjAddr (ixAddr bCblk) m)
      0 < ak ∧ ak ≤ ms.size ∧ ak < 72057594037927936 ∧
      Hashed S.cs_root blkBytes ∧
      Address.blake3Pure blkBytes = ixAddr bCblk ∧
      Ixon.deConstantExact blkBytes = .ok cb ∧
      Ix.Cert.recordAt S.cS₀.E (ixAddr bCblk) = some cb ∧
      cb.info = .muts ms ∧
      (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) ∧
      grpNames.Nodup ∧
      cIdxs.length = ak ∧
      instTys.length = ak ∧
      (∀ i (hi : i < ak), ixAddr (addrs[i]'(hlen_a ▸ hi)) = iprjAddr (ixAddr bCblk) i) ∧
      (∀ i (hi : i < ak),
        cIdxs.getD i 0 < 72057594037927936 ∧
        (∀ ind cv caps, ms[i]? = some (.indc ind) →
          S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) →
          caps.all = grpNames ∧ caps.nparams = ind.params.toNat ∧
          caps.ctors = ((List.range ind.ctors.size).map fun j => S.cS₀.κ (cprjAddr (ixAddr bCblk) i j))) ∧
        ∀ cm ind p,
          Ix.Cert.recordAt S.cS₀.E (iprjAddr (ixAddr bCblk) i) = some cm →
          cm.info = .iPrj p →
          p.block = ixAddr bCblk →
          ms[p.idx.toNat]? = some (.indc ind) →
          ((cIdxs.getD i 0 : Nat) : F) = (ind.indices.toNat : F)) ∧
      (∃ tyF, rulesJW.infer S.cS₀.env ctxBase.hi
        (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF) ∧
      (∀ (ctx : ModeledPosCtx .anon), ctx.nP = S.nP →
        ∀ c < ak, ModeledPosContMem rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx ctxBase baseTargets
          (List.range us.length) pArgs.length us pArgs S.resSort grpNames cIdxs instTys c)

private def P_group_go (S : PosShared) (n : Nat) : Prop :=
  ∀ {ctxBase : ModeledPosCtx .anon} {baseTargets : List KExpr} {Γ_base Γ_cont : Nat → KExpr}
    {bCblk : Bytes.Address} {ak pos : Nat} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {blkBytes : ByteArray} {addrs_suf : List Bytes.Address} {cIdxs : List Nat} {instTys : List KExpr}
    {us : List KLevel} {pArgs : List KExpr}
    {x_cblk x_cblocks x_members x_pArgs x_us x_cont_ars x_cont_types x_cont_vals r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    let grpNames := (List.range ak).map fun m => S.cS₀.κ (iprjAddr (ixAddr bCblk) m)
    cs.length ≤ n →
    Heap.Extends S.h_root h →
    (∀ cl ∈ cs, cl ∈ S.cs_root) →
    pos + addrs_suf.length = ak →
    0 < ak → ak ≤ ms.size → ak < 72057594037927936 →
    Hashed S.cs_root blkBytes →
    Address.blake3Pure blkBytes = ixAddr bCblk →
    Ixon.deConstantExact blkBytes = .ok cb →
    Ix.Cert.recordAt S.cS₀.E (ixAddr bCblk) = some cb →
    cb.info = .muts ms →
    (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) →
    grpNames.Nodup →
    cIdxs.length = ak →
    instTys.length = ak →
    pArgs.length < 72057594037927936 →
    (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true) →
    (∀ i < ak,
      Hashed S.cs_root (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr bCblk⟩, #[], #[], #[], #[]⟩) ∧
      S.cS₀.κ (iprjAddr (ixAddr bCblk) i) ≠ unresolvedKey ∧
      (∃ cv caps, S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps)) ∧
      (∃ ind, ms[i]? = some (.indc ind) ∧
        (∀ cv caps, S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) →
          caps.all = grpNames ∧ caps.nparams = ind.params.toNat ∧
          caps.ctors = ((List.range ind.ctors.size).map fun j => S.cS₀.κ (cprjAddr (ixAddr bCblk) i j))) ∧
        ∀ j < ind.ctors.size,
          ∃ cvC nPc nFj,
            S.cS₀.env.find? (S.cS₀.κ (cprjAddr (ixAddr bCblk) i j)) = some (.ctorInfo cvC nPc nFj) ∧
            ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
              ConstsAtLevels grpNames (cvC.levelParams.map .param) body) ∧
      (∃ cv caps ibs sM,
        S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) ∧
        cv.levelParams = List.range us.length ∧
        uInstPisWith pArgs (cv.type.instantiateLevelParams cv.levelParams us) = some (instTys.getD i default) ∧
        (instTys.getD i default).stripPis (cIdxs.getD i 0) = some (ibs, .sort sM) ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ S.resSort) ∧
        (∀ b ∈ ibs, exprNoFvarIn S.nP ctxBase.hi b.1 = true)) ∧
      (∀ cm ind p,
        Ix.Cert.recordAt S.cS₀.E (iprjAddr (ixAddr bCblk) i) = some cm →
        cm.info = .iPrj p → p.block = ixAddr bCblk → ms[p.idx.toNat]? = some (.indc ind) →
        ((pArgs.length : Nat) : F) = (ind.params.toNat : F) ∧
        ((cIdxs.getD i 0 : Nat) : F) = (ind.indices.toNat : F))) →
    (∀ t_idx a, addrs_suf[t_idx]? = some a → ixAddr a = iprjAddr (ixAddr bCblk) (pos + t_idx)) →
    (∀ i < ak, Γ_cont (ctxBase.hi + i) = instTys.getD i default) →
    CtxState S (ctxBase.pushCont cIdxs)
      (baseTargets ++ contHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs)
      Γ_cont h x_cont_types x_cont_ars x_cont_vals →
    Bytes.RepAddressRef addrTy h bCblk x_cblk →
    RepList addrListEnum (Bytes.RepAddressRef addrTy) h [bCblk] x_cblocks →
    RepList derivedEntryListEnum
      (fun hp a v => ∃ x_a x_f x_s x_u, v = .tuple [x_a, x_f, x_s, x_u] ∧
        Bytes.RepAddressRef addrTy hp a x_a) h addrs_suf x_members →
    RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ_base hp 0 A p) h pArgs x_pArgs →
    (∀ i < ctxBase.hi, Γ_cont i = Γ_base i) →
    LvListRep h us x_us →
    ObsFn W "KernelModeled::check_cont_group_go"
      [S.x_rc, S.x_block, S.x_blocks, x_cblk, x_cblocks, x_members, .field (ak : F),
        x_pArgs, x_us, S.x_derived, .field (S.nP : F),
        .field ((S.nP + S.memberNames.length : Nat) : F),
        .field ((ctxBase.hi + ak : Nat) : F), x_cont_ars, x_cont_types, x_cont_vals,
        S.x_lvl0, S.x_types_root, S.x_root_ars, S.x_root_vals]
      h r h' cs →
    ∀ (ctx : ModeledPosCtx .anon), ctx.nP = S.nP →
      ∀ c, pos ≤ c → c < ak →
        ModeledPosContMem rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx ctxBase baseTargets
          (List.range us.length) pArgs.length us pArgs S.resSort grpNames cIdxs instTys c

private def P_aux_ctors (S : PosShared) (n : Nat) : Prop :=
  ∀ {ctxBase : ModeledPosCtx .anon} {baseTargets : List KExpr} {Γ_base Γ_cont : Nat → KExpr}
    {bCblk : Bytes.Address} {ak aidx c_idx : Nat} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {blkBytes : ByteArray} {ind : Ixon.Inductive} {cIdxs : List Nat} {instTys : List KExpr}
    {us : List KLevel} {pArgs : List KExpr}
    {x_cblk x_cblocks x_pArgs x_us x_cont_ars x_cont_types x_cont_vals r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    let grpNames := (List.range ak).map fun m => S.cS₀.κ (iprjAddr (ixAddr bCblk) m)
    cs.length ≤ n →
    Heap.Extends S.h_root h →
    (∀ cl ∈ cs, cl ∈ S.cs_root) →
    aidx < ak → 0 < ak → ak ≤ ms.size → ak < 72057594037927936 →
    c_idx ≤ ind.ctors.size → ind.ctors.size < 72057594037927936 →
    Hashed S.cs_root blkBytes →
    Address.blake3Pure blkBytes = ixAddr bCblk →
    Ixon.deConstantExact blkBytes = .ok cb →
    Ix.Cert.recordAt S.cS₀.E (ixAddr bCblk) = some cb →
    cb.info = .muts ms →
    ms[aidx]? = some (.indc ind) →
    (∀ i < ms.size, (∃ ind', ms[i]? = some (.indc ind')) ↔ i < ak) →
    grpNames.Nodup →
    cIdxs.length = ak →
    instTys.length = ak →
    pArgs.length < 72057594037927936 →
    (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true) →
    (∀ i < ak,
      Hashed S.cs_root (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr bCblk⟩, #[], #[], #[], #[]⟩) ∧
      S.cS₀.κ (iprjAddr (ixAddr bCblk) i) ≠ unresolvedKey ∧
      (∃ cv caps, S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps))) →
    (∀ j < ind.ctors.size,
      ∃ cvC nPc nFj,
        S.cS₀.env.find? (S.cS₀.κ (cprjAddr (ixAddr bCblk) aidx j)) = some (.ctorInfo cvC nPc nFj) ∧
        ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
          ConstsAtLevels grpNames (cvC.levelParams.map .param) body) →
    (∀ i < ak, Γ_cont (ctxBase.hi + i) = instTys.getD i default) →
    CtxState S (ctxBase.pushCont cIdxs)
      (baseTargets ++ contHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs)
      Γ_cont h x_cont_types x_cont_ars x_cont_vals →
    Bytes.RepAddressRef addrTy h bCblk x_cblk →
    RepList addrListEnum (Bytes.RepAddressRef addrTy) h [bCblk] x_cblocks →
    RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ_base hp 0 A p) h pArgs x_pArgs →
    (∀ i < ctxBase.hi, Γ_cont i = Γ_base i) →
    LvListRep h us x_us →
    ObsFn W "KernelModeled::check_aux_ctors"
      [S.x_rc, S.x_block, S.x_blocks, x_cblk, x_cblocks, .field (aidx : F),
        .field (us.length : F), .field (pArgs.length : F), .field (cIdxs.getD aidx 0 : F),
        .field (ind.ctors.size : F), .field (ak : F), .field (c_idx : F),
        x_pArgs, x_us, S.x_derived, .field (S.nP : F),
        .field ((S.nP + S.memberNames.length : Nat) : F),
        .field ((ctxBase.hi + ak : Nat) : F), x_cont_ars, x_cont_types, x_cont_vals,
        S.x_lvl0, S.x_types_root, S.x_root_ars, S.x_root_vals]
      h r h' cs →
    ∀ j, c_idx ≤ j → j < ind.ctors.size →
      ∃ (cvCj : ConstantVal .anon) (nFj : Nat),
        ModeledPosContCtor rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctxBase baseTargets
          pArgs.length us pArgs grpNames cIdxs instTys
          aidx (S.cS₀.κ (cprjAddr (ixAddr bCblk) aidx j)) cvCj nFj

/-! ### The 5 inductive step theorems -/

private theorem pos_fields_step (S : PosShared) (n : Nat)
    (ih : ∀ m < n, P_aug S m ∧ P_fields S m ∧ P_group S m ∧ P_group_go S m ∧ P_aux_ctors S m) :
    P_fields S n := by
  intro ctx targets Γ_base Γ base nf j target_m forb cur x_ty x_holes_ar x_types x_forb
    x_types_base x_hole_vals r h h' cs hlen hext hsub hctx hhi_le hbj_lt hnf_lt htm_lt
    hΓ_agree hty hty_len hsc hforb_range hforb_rep hcur ev
  match Obs.«KernelModeled::check_modeled_pos_fields».obs ev with
  | .n0 m1 cs1 x_rhead x_rargs x_idx v_exp x_diff v_len m2 cs2 v_cl m3 cs3
      hnf0 ev_cs ld_rh op_sub op_add hx_idx ev_len hv_len ev_clean hcl1 _ _ hc =>
    subst hc hv_len hcl1 hx_idx
    have hnf_eq : nf = 0 :=
      nat_eq_of_field_eq_bounded (a := nf) (b := 0) (by omega) (by decide) hnf0
    subst hnf_eq
    have hbd_cs : IxVM.Consistency.Bounded cs1 := bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨H, resArgs, hH, hresArgs, hcur_eq⟩ := collect_spine_tm hbd_cs hcur ev_cs
    have hdiff_eq : x_diff = .field (((base + j) - ctx.hi : Nat) : F) := evalBinOp_sub_nat (by omega) op_sub
    subst hdiff_eq
    have hexp_eq : x_idx = .field ((((base + j) - ctx.hi) + (ctx.totalHoles - 1 - target_m) : Nat) : F) :=
      evalBinOp_add_nat _ _ op_add
    subst hexp_eq
    obtain ⟨iv, hiv_eq, hiv_lt, hH_cases⟩ := hH.bvar_of_load ld_rh
    have hiv_val : ZMod.val iv = ((base + j) - ctx.hi) + (ctx.totalHoles - 1 - target_m) := by
      have hv_cast : iv = ((((base + j) - ctx.hi) + (ctx.totalHoles - 1 - target_m) : Nat) : F) :=
        Value.field.inj hiv_eq.symm
      rw [hv_cast]
      exact ZMod.val_natCast_of_lt (Nat.lt_trans (by
        have hhi_def : ctx.hi = S.nP + ctx.totalHoles := by simp [ModeledPosCtx.hi, hctx.nP_eq]
        omega : ((base + j) - ctx.hi) + (ctx.totalHoles - 1 - target_m) < 144115188075855872) (by decide))
    have hH_fvar : H = .fvar (ctx.nP + target_m) (Γ (ctx.nP + target_m)) := by
      rcases hH_cases with ⟨h0, _⟩ | ⟨_, _, hfv⟩
      · omega
      · have hhi_def : ctx.hi = ctx.nP + ctx.totalHoles := rfl
        have hfv_eq : fvIdx (base + j) 0 (ZMod.val iv) = ctx.nP + target_m := by
          unfold fvIdx; rw [hiv_val]; omega
        rw [hfv, hfv_eq]
    obtain ⟨hlen_f, hm2⟩ := kexprList_length_spec ev_len hresArgs
    rcases hm2.symm with rfl
    have hres_lt39 : resArgs.length < 2 ^ 39 :=
      RomBound.bounded_length_lt S.hgood_root.bounded
        (c := { name := Obs.Names.«Lists::length<&KernelTypes::KExprNode>», args := [x_rargs], heap := m1 })
        (hsub _ (by simp)) (List.mem_cons_self ..) hresArgs
    have hres_len : resArgs.length = ctx.holeAr target_m :=
      nat_eq_of_field_eq_bounded (by omega) (by have := hctx.holeAr_lt target_m htm_lt; omega) hlen_f.symm
    have hbd_cl : IxVM.Consistency.Bounded cs3 := bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    have hforb_m1 := repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) ev_cs.heap_extends hforb_rep
    have hclean := args_all_clean_one_spec
      (by simp [ModeledPosCtx.hi, hctx.nP_eq]) (by omega) hbj_lt
      (fun f hf => (hforb_range f hf).2) hbd_cl hresArgs hforb_m1 ev_clean
    have hmem_res : ∀ a ∈ resArgs,
        exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true ∧
        ∀ f ∈ forb, exprNoFvarIn f (f + 1) a = true := by
      intro a ha
      obtain ⟨ha_nh, ha_fb⟩ := hclean a ha
      obtain ⟨p_a, htm_a⟩ := repList_mem hresArgs ha
      refine ⟨?_, by rwa [hctx.nP_eq], ha_fb⟩
      rw [hctx.names_eq]
      exact tm_exprMemberFree S.hfresh_κ₀ htm_a
    refine ⟨[], [], resArgs, rfl, rfl, ?_, (fun _ h => nomatch h), fun a ha => (hmem_res a ha).2.2⟩
    rw [hcur_eq, hH_fvar]
    exact .nil htm_lt hres_len (fun a ha => ⟨(hmem_res a ha).1, (hmem_res a ha).2.1⟩)
  | .other x_dom x_body w_bl v_isrec m1 cs_seg1 v_nforb m2 cs_seg2 cs_rec v_nf' v_dep' m_ty
      hnf_ne ld_ty hseg1 hseg2 op_nf op_dep hm_ty ev_rec hc =>
    subst hc
    cases nf with
    | zero => exact absurd rfl hnf_ne
    | succ nf' =>
      obtain ⟨dom, body, ℓ, rfl, hdom, hbody, _⟩ := hcur.forallE_of_load ld_ty
      have hdom_field : ∃ domNf : KExpr,
          (v_isrec = .field 0 ∨ v_isrec = .field 1) ∧
          ModeledPosFieldD rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx targets (base + j) dom domNf ∧
          (v_isrec = .field 0 → exprNoFvarIn S.nP ctx.hi domNf = true) ∧
          (∀ f ∈ forb, exprNoFvarIn f (f + 1) domNf = true) ∧
          ((v_isrec = .field 0 ∧ exprMemberFree ctx.names dom = true ∧
            exprNoFvarIn ctx.nP ctx.hi dom = true) ∨
            ∃ dom_conc ws : KExpr,
              ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (base + j - ctx.hi) 0 dom) dom_conc ∧
              S.wsGoal dom_conc ws ∧
              ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (base + j - ctx.hi) 0 domNf) ws) := by
        cases hseg1 with
        | n0 m_hb cs_hb v_hab m_hab cs_hab ev_hb ev_hab hhab0 hr1 _ hc1 =>
          subst hr1 hhab0 hc1
          have hbd_hb : IxVM.Consistency.Bounded cs_hb :=
            bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
          have hbd_hab : IxVM.Consistency.Bounded cs_hab :=
            bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
          have hno_holes := expr_has_hole_or_block_zero_spec
            (by simp [ModeledPosCtx.hi, hctx.nP_eq]) (by omega) hbj_lt hbd_hb hdom ev_hb
          have e_hb := ev_hb.heap_extends
          obtain ⟨_, hno_forb⟩ := has_any_bvar_zero_spec hbj_lt (fun f hf => (hforb_range f hf).2)
            hbd_hab (hdom.mono e_hb)
            (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e_hb hforb_rep) ev_hab
          have hdom_mf : exprMemberFree ctx.names dom = true := by
            rw [hctx.names_eq]; exact tm_exprMemberFree S.hfresh_κ₀ hdom
          refine ⟨dom, .inl rfl, .constSelf hdom_mf (by rwa [hctx.nP_eq]), fun _ => hno_holes,
            hno_forb, .inl ⟨rfl, hdom_mf, by rwa [hctx.nP_eq]⟩⟩
        | other v_hb m_hb cs_hb v_sc m_sc cs_sc v_hi_np v_dep_hi v_ws m_ws cs_ws m_nil cs_aug
            ev_hb _ op_hi_np op_dep_hi ev_sc hm_nil ev_wt ev_aug hc1 =>
          subst hc1 hm_nil
          have hv_hn : v_hi_np = .field ((ctx.hi - ctx.nP : Nat) : F) := by
            rw [← hctx.nP_eq] at op_hi_np
            exact evalBinOp_sub_nat (by simp [ModeledPosCtx.hi]) op_hi_np
          have hv_dh : v_dep_hi = .field ((base + j - ctx.hi : Nat) : F) :=
            evalBinOp_sub_nat (by omega) op_dep_hi
          subst hv_hn hv_dh
          obtain ⟨targets_ex, htex_len, hts_eq, hts_addr, hvals_rep⟩ := hctx.vals_rep
          have hhi_sub : ctx.hi - ctx.nP = ctx.totalHoles := by simp [ModeledPosCtx.hi]
          have hhi_add : ctx.hi + (base + j - ctx.hi) = base + j := by omega
          have hdesc_dom : ∀ d, RomBound.HeapDescent m_hb (.enum kexprEnum) x_dom d → d < 2 ^ 39 := fun d hd =>
            RomBound.bounded_descent_lt S.hgood_root.bounded
              (c := Call.mk "KernelModeled::subst_holes_concrete"
                [x_dom, .field ((ctx.hi - ctx.nP : Nat) : F), x_hole_vals,
                  .field ((base + j - ctx.hi : Nat) : F)] m_hb)
              (hsub _ (by simp)) (List.mem_cons_self ..) hd
          have hbd_sc : IxVM.Consistency.Bounded cs_sc :=
            bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
          obtain ⟨dom_conc, hdom_conc_eq, hdom_conc_tm, hdom_conc_addr⟩ :=
            subst_holes_concrete_tm_spec (nP := ctx.nP) (hi := ctx.hi) (loc := base + j - ctx.hi)
              (by simp [ModeledPosCtx.hi]) (by omega) (by omega)
              (fun i hi' => hts_eq i (by omega)) S.haddrOk_κ₀ hts_addr
              (tmOExactList_mono ev_hb.heap_extends hvals_rep)
              (by rw [hhi_add]; exact hdom.mono ev_hb.heap_extends)
              hdesc_dom hbd_sc ev_sc
          have e0nil : Heap.Extends h (m_sc ++ [.construct kexprListEnum "Nil" []]) :=
            ev_hb.heap_extends.trans (ev_sc.heap_extends.trans (Heap.Extends.snoc m_sc _))
          obtain ⟨ws, hws_goal, hws_tm⟩ := S.hwt (hext.trans e0nil)
            (fun cl hcl => hsub cl (by simp [hcl]))
            (hdom_conc_tm.mono (Heap.Extends.snoc m_sc _)) hdom_conc_addr ev_wt
          have e0ws : Heap.Extends h m_ws := e0nil.trans ev_wt.heap_extends
          have hlen_aug : cs_aug.length < n := by
            simp only [List.length_append, List.length_cons] at hlen; omega
          obtain ⟨domNf, hbit, hfld, hno0, hfb, hdomNf_ws⟩ :=
            (ih cs_aug.length hlen_aug).1 (Nat.le_refl _) (hext.trans e0ws)
              (fun cl hcl => hsub cl (by simp [hcl])) (hctx.mono e0ws) (by omega) hbj_lt
              hΓ_agree (hty.mono e0ws) (typesLen_mono e0ws hty_len) hsc hforb_range
              (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e0ws hforb_rep)
              (hdom.mono e0ws) hws_tm ev_aug
          exact ⟨domNf, hbit, hfld, hno0, hfb, .inr ⟨dom_conc, ws, hdom_conc_eq, hws_goal, hdomNf_ws⟩⟩
      obtain ⟨domNf, hvis_bit, hfield, hord_no, hdom_forb, hws_seg1⟩ := hdom_field
      have e_seg1 : Heap.Extends h m1 := by
        cases hseg1 with
        | n0 _ _ _ _ _ ev_hb ev_hab _ _ hh1 _ => subst hh1; exact ev_hb.heap_extends.trans ev_hab.heap_extends
        | other _ _ _ _ _ _ _ _ _ _ _ _ _ ev_hb _ _ _ ev_sc hm_nil ev_wt ev_aug _ =>
          subst hm_nil
          exact ev_hb.heap_extends.trans (ev_sc.heap_extends.trans
            ((Heap.Extends.snoc _ _).trans (ev_wt.heap_extends.trans ev_aug.heap_extends)))
      have hseg2_res : ∃ (ord : Bool) (next_forb : List Nat),
          Heap.Extends m1 m2 ∧
          (v_isrec = .field 0 → ord = true) ∧
          (ord = true → exprNoFvarIn ctx.nP ctx.hi domNf = true) ∧
          (ord = false → body.looseBVarsBounded 0 = true) ∧
          (ord = false → next_forb = (base + j) :: forb) ∧
          (ord = true → next_forb = forb) ∧
          (∀ f ∈ next_forb, ctx.hi ≤ f ∧ f < base + (j + 1)) ∧
          RepList fieldListEnum (fun _ (x : Nat) v => v = .field (x : F)) m2 next_forb v_nforb := by
        cases hseg2 with
        | n0 his0 hr2 hh2 _ =>
          subst hr2 hh2
          exact ⟨true, forb, Heap.Extends.refl _, fun _ => rfl,
            fun _ => by rw [hctx.nP_eq]; exact hord_no his0,
            fun hf => Bool.noConfusion hf, fun hf => Bool.noConfusion hf, fun _ => rfl,
            fun f hf => ⟨(hforb_range f hf).1, by have := (hforb_range f hf).2; omega⟩,
            repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e_seg1 hforb_rep⟩
        | other _ m_hb cs_hb hne0 ev_hb hhb0 hr2 hh2 hc2 =>
          subst hhb0 hr2 hh2 hc2
          have hbd_hb : IxVM.Consistency.Bounded cs_hb :=
            bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
          obtain ⟨_, _, hno⟩ :=
            SubstAux.gall S.cS₀.κ .expr_has_bvar_at _ _ _ _ _ ev_hb x_body (0 : F) rfl hbd_hb
          have hbody_lbb : body.looseBVarsBounded 0 = true :=
            looseBVarsBounded_zero_of_noIdx0 (hbody.mono e_seg1)
              (by simpa using hno rfl (base + j) Γ 1 body (hbody.mono e_seg1))
          have e12 : Heap.Extends m1 (m_hb ++ [.construct fieldListEnum "Cons" [.field ((base + j : Nat) : F), x_forb]]) :=
            ev_hb.heap_extends.trans (Heap.Extends.snoc _ _)
          refine ⟨false, (base + j) :: forb, e12, fun h0 => absurd h0 hne0,
            fun hf => Bool.noConfusion hf, fun _ => hbody_lbb, fun _ => rfl,
            fun hf => Bool.noConfusion hf, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact ⟨by omega, by omega⟩
            · exact ⟨(hforb_range f hf).1, by have := (hforb_range f hf).2; omega⟩
          · exact .cons (by simp [fieldListEnum]) rfl
              (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) (e_seg1.trans e12) hforb_rep)
      obtain ⟨ord, next_forb, e_seg2, hord_of_0, hord_true, hord_lbb, hord_false, hord_nf_eq, hnf_range, hnf_rep⟩ := hseg2_res
      have hws_ok : (ord = true ∧ exprMemberFree ctx.names dom = true ∧ exprNoFvarIn ctx.nP ctx.hi dom = true) ∨
          ∃ dom_conc ws : KExpr,
            ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (base + j - ctx.hi) 0 dom) dom_conc ∧
            S.wsGoal dom_conc ws ∧
            ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (base + j - ctx.hi) 0 domNf) ws :=
        hws_seg1.imp (fun ⟨h0, hmf, hno⟩ => ⟨hord_of_0 h0, hmf, hno⟩) id
      have e02 : Heap.Extends h m2 := e_seg1.trans e_seg2
      have e_ty : Heap.Extends m2 m_ty := by rw [hm_ty]; exact Heap.Extends.snoc _ _
      have e0ty : Heap.Extends h m_ty := e02.trans e_ty
      have hvnf : v_nf' = .field (nf' : F) := evalBinOp_sub_succ nf' op_nf
      subst hvnf
      have hvdep : v_dep' = .field ((base + (j + 1) : Nat) : F) := by
        simpa [Nat.add_assoc] using evalBinOp_add_nat (base + j) 1 op_dep
      subst hvdep
      obtain ⟨_, hty_next, hsc_next⟩ := push_binder_types (hdom.mono e02) (hty.mono e02) hsc
      rw [← hm_ty] at hty_next
      have hty_len_next : RepList kexprListEnum (fun _ _ _ => True) m_ty
          (List.replicate (base + (j + 1) - S.d₀) ()) (.ptr (.enum kexprListEnum) m2.length) := by
        have hsub_d : base + (j + 1) - S.d₀ = (base + j - S.d₀) + 1 := by
          have : S.d₀ ≤ ctx.hi := by
            have := S.hd₀_le; simp [ModeledPosCtx.hi, hctx.nP_eq]; omega
          omega
        rw [hsub_d, List.replicate_succ, hm_ty]
        have hcell : (m2 ++ [.construct kexprListEnum "Cons" [x_dom, x_types]])[m2.length]? =
            some (.construct kexprListEnum "Cons" [x_dom, x_types]) := by simp [kexprListEnum]
        exact .cons hcell trivial (typesLen_mono (e02.trans (Heap.Extends.snoc _ _)) hty_len)
      have hbj1_lt : base + (j + 1) < 144115188075855872 :=
        depth_lt_of_typesLen (cl := {
            name := "KernelModeled::check_modeled_pos_fields",
            args := [S.x_rc, x_body, .field (nf' : F), .field ((ctx.totalHoles - 1 - target_m : Nat) : F),
              .field ((ctx.holeAr target_m : Nat) : F), S.x_block, S.x_blocks, S.x_derived,
              .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
              .field (ctx.hi : F), x_holes_ar, .field ((base + (j + 1) : Nat) : F),
              .ptr (.enum kexprListEnum) m2.length, v_nforb, S.x_lvl0,
              x_types_base, S.x_types_root, S.x_root_ars, x_hole_vals, S.x_root_vals],
            heap := m_ty }) S.hgood_root.bounded
          (by have := S.hd₀_le; simp [ModeledPosCtx.hi, hctx.nP_eq] at hhi_le ⊢; omega)
          (by have := S.hd₀_le; have := S.hnP_lt; omega)
          (Heap.Extends.refl m_ty) (hsub _ (by simp [kexprListEnum])) (by simp) rfl hty_len_next
      have hbody_open : Tm S.cS₀.κ (base + (j + 1)) (Ghost.extend Γ (base + j) dom) m_ty 0
          (body.instantiate1 (.fvar (base + j) dom)) x_body := by
        have h_at : Ghost.extend Γ (base + j) dom (base + j) = dom := Ghost.extend_at Γ (base + j) dom
        have h0 := (hbody.mono e0ty).open_body (Γ' := Ghost.extend Γ (base + j) dom)
          h_at (fun i hi => by rw [Ghost.extend_below _ _ _ i hi])
        simpa [Nat.add_assoc] using h0
      have hlen_rec : cs_rec.length < n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      obtain ⟨ords, restNfs, resArgs, hords_len, hnfs_len, htele_rest, hrest_forb, hres_forb⟩ :=
        (ih cs_rec.length hlen_rec).2.1 (Nat.le_refl _) (hext.trans e0ty)
          (fun cl hcl => hsub cl (by simp [hcl])) (hctx.mono e0ty) hhi_le hbj1_lt (by omega) htm_lt
          (fun i hi => by rw [Ghost.extend_below _ _ _ i (by omega)]; exact hΓ_agree i hi)
          (by simpa [Nat.add_assoc] using hty_next) hty_len_next
          (by simpa [Nat.add_assoc] using hsc_next) hnf_range
          (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e_ty hnf_rep) hbody_open ev_rec
      have hforb_sub : ∀ f ∈ forb, f ∈ next_forb := by
        cases ord with
        | true => rw [hord_nf_eq rfl]; exact fun _ hf => hf
        | false => rw [hord_false rfl]; exact fun _ hf => .tail _ hf
      refine ⟨ord :: ords, domNf :: restNfs, resArgs, by simp [hords_len], by simp [hnfs_len],
        .cons hfield hord_true (fun hf => ⟨hord_lbb hf, fun nf' hnf' => hrest_forb nf' hnf' (base + j) (by rw [hord_false hf]; exact .head _)⟩)
          hws_ok htele_rest, ?_, fun a ha f hf => hres_forb a ha f (hforb_sub f hf)⟩
      intro nf' hnf' f hf
      rcases List.mem_cons.mp hnf' with rfl | hnf'
      · exact hdom_forb f hf
      · exact hrest_forb nf' hnf' f (hforb_sub f hf)

private theorem pos_aux_ctors_step (S : PosShared) (n : Nat)
    (ih : ∀ m < n, P_aug S m ∧ P_fields S m ∧ P_group S m ∧ P_group_go S m ∧ P_aux_ctors S m) :
    P_aux_ctors S n := by
  intro ctxBase baseTargets Γ_base Γ_cont bCblk ak aidx c_idx cb ms blkBytes ind cIdxs instTys us pArgs
    x_cblk x_cblocks x_pArgs x_us x_cont_ars x_cont_types x_cont_vals r h h' cs grpNames
    hlen hext hsub haidx hak_pos hak_le hak_lt hc_le hctors_lt
    hhash_blk haddr_blk hde_blk hcb_rec hcb_info hind_get hprefix hnodup hc_len ht_len
    hpArgs_lt hpArgs_lbb hmem_info hctors hΓ_cont hctx_cont hbCblk hcblocks hpArgs
    hΓ_agree hus ev
  match Obs.«KernelModeled::check_aux_ctors».obs ev with
  | .n0 op_sub _ _ _ =>
    have hsub0 : ind.ctors.size - c_idx = 0 := by
      have h0 := evalBinOp_sub_nat hc_le op_sub
      exact nat_eq_of_field_eq_bounded (by omega) (by decide) h0.symm
    intro j hj1 hj2; omega
  | .other v_sub m1 p1 cs1 x_ac_nl x_acty _ _ _ x_ac_np x_ac_nf x_ac_uns v_il m2 cs2
      v_peel m3 cs3 v_abs m4 cs4 v_mb m5 cs5 v_sort m6 cs6 v_flds m7 cs7 v_tslot x_ak1
      m_nil cs_rec v_c1 op_sub hsub_ne ev_cprj ld_cprj huns0 hnl_eq hnp_eq ev_il ev_peel
      ev_abs ev_mb hmb0 ev_sort op_ak1 op_tslot hm_nil ev_flds op_c1 ev_rec hc =>
    subst hc huns0 hnl_eq hnp_eq hmb0 hm_nil
    have hc_lt : c_idx < ind.ctors.size := by
      by_contra hge
      have heq : ind.ctors.size = c_idx := by omega
      have h0 := evalBinOp_sub_nat hc_le op_sub
      rw [heq, Nat.sub_self] at h0
      exact hsub_ne h0
    obtain ⟨cvC, nPc, nFj, hfind_c, hcal_c⟩ := hctors c_idx hc_lt
    have hv_aidx : ZMod.val (aidx : F) = aidx :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : aidx < 72057594037927936) (by decide))
    have hv_cidx : ZMod.val (c_idx : F) = c_idx :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : c_idx < 72057594037927936) (by decide))
    have hfam : S.cS₀.FamAt (ixAddr bCblk) (ZMod.val (aidx : F)) := by
      rw [hv_aidx]
      obtain ⟨cvM, capsM, hfindM⟩ := (hmem_info aidx haidx).2.2
      exact Or.inl ⟨cvM, capsM, hfindM⟩
    have hcg1 : CoreGood S.cS₀ cs1 := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    have hall_cprj : S.cS₀.allowedTop "Ingress::get_ci_cprj" [x_cblk, .field (aidx : F), .field (c_idx : F)] h :=
      S.hgood_root.allowedTop (hsub _ (by simp))
    have hci_rep : CIPtrRep S.cS₀.κ m1 p1 (.ctorInfo cvC nPc nFj) :=
      (S.hlf₀.getCprj x_cblk p1 (aidx : F) (c_idx : F) h m1 cs1 bCblk ev_cprj hall_cprj hfam hcg1 hbCblk).2
        cvC nPc nFj (by rwa [hv_aidx, hv_cidx])
    rcases hci_rep with ⟨ci_v, hld_ci, hci_v⟩
    rw [ld_cprj] at hld_ci; injection hld_ci with hveq
    match hci_v with
    | .ctor hv_c hnp_c hnf_c hcounts_c _ =>
      injection hveq with _ _ hargs
      injection hargs with hnl_c hargs; injection hargs with hty_c hargs
      injection hargs with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with hnp_eq' hargs; injection hargs with hnf_eq' _
      subst hnl_c hty_c hnp_eq' hnf_eq'
      have e1 := ev_cprj.heap_extends
      have e2 := ev_il.heap_extends
      have e3 := ev_peel.heap_extends
      have e4 := ev_abs.heap_extends
      have e5 := ev_mb.heap_extends
      have e6 := ev_sort.heap_extends
      have e_nil : Heap.Extends m6 (m6 ++ [.construct fieldListEnum "Nil" []]) := Heap.Extends.snoc _ _
      have e7 := ev_flds.heap_extends
      have e02 := e1.trans e2
      have e03 := e02.trans e3
      have e04 := e03.trans e4
      have e05 := e04.trans e5
      have e06 := e05.trans e6
      have e07 := e06.trans (e_nil.trans e7)
      rcases hus with ⟨us_heap, hus_heap, hus_eq⟩
      have hus_m1 : RepKLevelList m1 us_heap x_us :=
        repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e1 hus_heap
      have hus_lt39 : us_heap.length < 2 ^ 39 :=
        RomBound.bounded_length_lt S.hgood_root.bounded
          (c := { name := "KernelLevels::expr_inst_levels", args := [x_acty, x_us], heap := m1 })
          (hsub _ (by simp)) (by simp) hus_m1
      have hus_heq_len : us.length = us_heap.length := lvEqList_length hus_eq
      have hlps_len_eq : cvC.levelParams.length = us.length :=
        nat_eq_of_field_eq_bounded (by have := hv_c.2.1; omega) (by omega) hv_c.1.symm
      have hlps_pos : cvC.levelParams = List.range us.length := by
        rw [S.hcont₀.ctor_pos_lps hfind_c, hlps_len_eq]
      have hnPc_eq : nPc = pArgs.length :=
        nat_eq_of_field_eq_bounded (by have := hcounts_c.1; omega) (by omega) hnp_c.symm
      subst hnPc_eq
      let Γ_ph : Nat → KExpr := fun _ => .sort .zero
      have hty_tm0 : Tm S.cS₀.κ 0 Γ_ph m1 0 cvC.type x_acty := by
        have h0 := hv_c.2.2.2 0 Γ_ph
        rwa [hlps_pos, posOf_range] at h0
      have hbd_il : IxVM.Consistency.Bounded cs2 :=
        bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
      have hinst_lvls : Tm S.cS₀.κ 0 Γ_ph m2 0 (cvC.type.instantiateLevelParams cvC.levelParams us) v_il := by
        have h0 := SubstAux.gall S.cS₀.κ .expr_inst_levels _ _ _ _ _ ev_il x_acty x_us rfl hbd_il
          Γ_ph 0 cvC.type us hty_tm0 ⟨us_heap, hus_m1, hus_eq⟩
        rwa [← hlps_pos] at h0
      obtain ⟨hm3, E_ph, hu_ph, hE_ph⟩ :=
        peel_n_foralls_tm_uInst_spec (Γ := Γ_ph) pArgs.length 0 hpArgs_lt hinst_lvls ev_peel
      rw [Nat.zero_add] at hE_ph
      have hE_ph3 : Tm S.cS₀.κ pArgs.length Γ_ph m3 0 E_ph v_peel := hm3 ▸ hE_ph
      obtain ⟨pbs', body', hst', hiff_ph⟩ := stripPis_of_uInstPisWith_fvars
        (fun a ha => by
          simp only [List.mem_map, List.mem_range] at ha
          rcases ha with ⟨k, _, rfl⟩; exact ⟨0 + k, Γ_ph (0 + k), rfl⟩) hu_ph
      rw [List.length_map, List.length_range] at hst'
      obtain ⟨pbs₀, body₀, hst₀, hbody'⟩ :=
        stripPis_of_instantiateLevelParams (lps := cvC.levelParams) (us := us) hst'
      have hcal_body' : ConstsAtLevels grpNames us body' := by
        rw [hbody']
        exact constsAtLevels_instantiateLevelParams (by rw [hlps_pos]; exact List.nodup_range)
          (by rw [hlps_pos, List.length_range]) (hcal_c pbs₀ body₀ hst₀)
      have hcal_ph : ConstsAtLevels grpNames us E_ph := (hiff_ph grpNames us).mpr hcal_body'
      let holes : List KExpr :=
        (List.range ak).map fun m => .fvar (ctxBase.hi + m) (Γ_cont (ctxBase.hi + m))
      have hholes_eq : ∀ m < ak, holes[m]? = some (.fvar (ctxBase.hi + m) (Γ_cont (ctxBase.hi + m))) := by
        intro m hm; simp [holes, hm]
      have hholes_inst : holes = (List.range grpNames.length).map fun c' =>
          .fvar (ctxBase.hi + c') (instTys.getD c' default) := by
        have hgl : grpNames.length = ak := by simp [grpNames]
        rw [hgl]
        apply List.map_congr_left
        intro m hm; simp only [List.mem_range] at hm
        rw [hΓ_cont m hm]
      have hctx_hi_lt : ctxBase.hi + ak < 144115188075855872 := by
        have h0 := hctx_cont.hi_lt
        rw [ModeledPosCtx.hi_pushCont, hc_len] at h0; exact h0
      have hbd_abs : IxVM.Consistency.Bounded cs4 :=
        bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
      have hdesc_peel : ∀ d, RomBound.HeapDescent m3 (.enum kexprEnum) v_peel d → 0 + d < 2 ^ 39 := by
        intro d hd
        simpa using RomBound.bounded_descent_lt S.hgood_root.bounded
          (c := {
            name := "KernelModeled::abstract_ctor_holes",
            args := [v_peel, x_cblk, x_us, .field (pArgs.length : F), .field (ak : F),
              x_pArgs, .field 0, .field 0],
            heap := m3 })
          (hsub _ (by simp)) (List.mem_cons_self ..) hd
      have hpArgs_cont : RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ_cont hp 0 A p) m3 pArgs x_pArgs :=
        repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e03
          (repList_imp (fun A p r => r.congr_ghost hΓ_agree) hpArgs)
      obtain ⟨_, htm_abs⟩ := abstract_ctor_holes_spec (κ_src := S.cS₀.κ) (κ_dst := S.cS₀.κ)
        (bBlk := bCblk) (grpNames := grpNames) (us_k := us) (us_rep := us_heap)
        (ds := pArgs) (holes := holes) (n_params := pArgs.length) (n_holes := ak)
        (base_hi := ctxBase.hi) (Γ_ph := Γ_ph) (Γ_dst := Γ_cont)
        (fun _ => rfl) (by simp [grpNames])
        (fun i hi => by simp [grpNames, hi]) hnodup rfl (by simp [holes])
        hpArgs_lbb hholes_eq (.inr zero_ne_one) hpArgs_lt hak_lt hctx_hi_lt
        (container_hget_ind S.hef₀ S.hlf₀ S.hgood_root hhash_blk haddr_blk hde_blk hcb_info hak_lt hprefix)
        (fun a ca xlvls xnode m1' m2' cs1' hext' hsub' =>
          container_hconst_transfer_aux (x_cblk := x_cblk) S.hef₀ S.hlf₀ S.hgood_root
            (fun i hi => ⟨(hmem_info i hi).1, (hmem_info i hi).2.2⟩)
            a ca xlvls xnode m1' m2' cs1' hsub'
            (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) (e03.trans hext') hcblocks))
        (fun _ hr hp => ⟨rfl, hr, hp⟩)
        (loc := 0) hdesc_peel hbd_abs
        (fun cl hcl => hsub cl (by simp [hcl])) (fun cl hcl => hsub cl (by simp [hcl]))
        (Bytes.repAddressRef_heapMono₂ addrTy e03 hbCblk)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e03 hus_heap)
        (fun _ => hpArgs_cont) hcal_ph hE_ph3 ev_abs (Heap.Extends.refl m4) ev_mb
      let instCur : KExpr :=
        uReplaceFVars (uNestKeyMap pArgs holes)
          (uReplaceApps (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length E_ph)
      have hcrest : uNestCrest grpNames us pArgs
          ((List.range grpNames.length).map fun c' => .fvar (ctxBase.hi + c') (instTys.getD c' default))
          (cvC.type.instantiateLevelParams cvC.levelParams us) = some instCur := by
        rw [← hholes_inst]
        simp only [uNestCrest, uNestCanonCrest, uNestPhs]
        have hu_ph' : uInstPisWith ((List.range pArgs.length).map fun i => .fvar i (.sort .zero))
            (cvC.type.instantiateLevelParams cvC.levelParams us) = some E_ph := by
          simpa [Γ_ph] using hu_ph
        rw [hu_ph']; rfl
      have hcg_sort : CoreGood S.cS₀ cs6 := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
      have hty_cont_m5 : TypesRep S.cS₀.κ Γ_cont m5 (ctxBase.hi + ak) x_cont_types := by
        have h0 := (hctx_cont.mono e05).ty_base
        rwa [ModeledPosCtx.hi_pushCont, hc_len] at h0
      have hsc_cont : GhostScoped Γ_cont (ctxBase.hi + ak) := by
        have h0 := hctx_cont.sc_base
        rwa [ModeledPosCtx.hi_pushCont, hc_len] at h0
      obtain ⟨ty_cj, s_cj, _, hinf_cj, hred_cj, _, _⟩ :=
        scoped_core_ensure_sort (S.hrc.mono (hext.trans e05)) hty_cont_m5 hsc_cont
          S.hef₀ S.hlf₀ hcg_sort ev_sort (htm_abs.mono e5)
      have htslot_eq : v_tslot = .field (((ctxBase.pushCont cIdxs).totalHoles - 1 - (ctxBase.totalHoles + aidx) : Nat) : F) := by
        have h1 : x_ak1 = .field ((ak - 1 : Nat) : F) := evalBinOp_sub_nat (by omega) op_ak1
        subst h1
        have h2 : v_tslot = .field (((ak - 1) - aidx : Nat) : F) := evalBinOp_sub_nat (by omega) op_tslot
        rw [h2, ModeledPosCtx.totalHoles_pushCont, hc_len]
        congr 1; congr 1; omega
      subst htslot_eq
      have hlen_flds : cs7.length < n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hctx_m_nil := hctx_cont.mono (e06.trans e_nil)
      have hhi_cont_eq : (ctxBase.pushCont cIdxs).hi = ctxBase.hi + ak := by
        rw [ModeledPosCtx.hi_pushCont, hc_len]
      have har_eq : (ctxBase.pushCont cIdxs).holeAr (ctxBase.totalHoles + aidx) = cIdxs.getD aidx 0 :=
        ModeledPosCtx.holeAr_pushCont_add ctxBase cIdxs
      have ev_flds' : ObsFn W "KernelModeled::check_modeled_pos_fields"
          [S.x_rc, v_abs, .field (nFj : F),
            .field (((ctxBase.pushCont cIdxs).totalHoles - 1 - (ctxBase.totalHoles + aidx) : Nat) : F),
            .field ((ctxBase.pushCont cIdxs).holeAr (ctxBase.totalHoles + aidx) : F),
            S.x_block, S.x_blocks, S.x_derived, .field (S.nP : F),
            .field ((S.nP + S.memberNames.length : Nat) : F),
            .field ((ctxBase.pushCont cIdxs).hi : F), x_cont_ars,
            .field (((ctxBase.hi + ak) + 0 : Nat) : F), x_cont_types,
            .ptr (.enum fieldListEnum) m6.length, S.x_lvl0, x_cont_types,
            S.x_types_root, S.x_root_ars, x_cont_vals, S.x_root_vals]
          (m6 ++ [.construct fieldListEnum "Nil" []]) v_flds m7 cs7 := by
        simpa [hhi_cont_eq, har_eq, hnf_c] using ev_flds
      obtain ⟨ords, nfs, resArgs, _, _, htele_cj, _, _⟩ :=
        (ih cs7.length hlen_flds).2.1 (forb := []) (Nat.le_refl _) (hext.trans (e06.trans e_nil))
          (fun cl hcl => hsub cl (by simp [hcl])) hctx_m_nil (by rw [hhi_cont_eq])
          (by simpa using hctx_hi_lt) hcounts_c.2
          (by rw [ModeledPosCtx.totalHoles_pushCont, hc_len]; omega)
          (fun _ _ => rfl)
          (by simpa [hhi_cont_eq] using hctx_m_nil.ty_base)
          (by simpa [hhi_cont_eq] using hctx_m_nil.len_base)
          (by simpa [hhi_cont_eq] using hctx_m_nil.sc_base)
          (fun _ hf => nomatch hf)
          (.nil (by simp [fieldListEnum]))
          (by simpa using htm_abs.mono (e5.trans (e6.trans e_nil))) ev_flds'
      have hctor_here : ModeledPosContCtor rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctxBase baseTargets
          pArgs.length us pArgs grpNames cIdxs instTys aidx (S.cS₀.κ (cprjAddr (ixAddr bCblk) aidx c_idx)) cvC nFj := by
        have hgl : grpNames.length = ak := by simp [grpNames]
        refine .mk hfind_c hcrest (by rw [hgl]; simpa [rulesJWFramed, rulesJW, rulesJ, instCur] using hinf_cj)
          (by rw [hgl]; exact hred_cj)
          (by rw [hgl]; exact htele_cj)
      have hvc1 : v_c1 = .field ((c_idx + 1 : Nat) : F) := evalBinOp_add_nat c_idx 1 op_c1
      subst hvc1
      have hlen_rec : cs_rec.length < n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hrec := (ih cs_rec.length hlen_rec).2.2.2.2 (Nat.le_refl _) (hext.trans e07)
        (fun cl hcl => hsub cl (by simp [hcl])) haidx hak_pos hak_le hak_lt
        (by omega) hctors_lt hhash_blk haddr_blk hde_blk hcb_rec hcb_info hind_get hprefix
        hnodup hc_len ht_len hpArgs_lt hpArgs_lbb hmem_info hctors hΓ_cont
        (hctx_cont.mono e07) (Bytes.repAddressRef_heapMono₂ addrTy e07 hbCblk)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e07 hcblocks)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e07 hpArgs)
        hΓ_agree ⟨us_heap, repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e07 hus_heap, hus_eq⟩
        ev_rec
      intro j hj1 hj2
      by_cases hjeq : j = c_idx
      · subst hjeq; exact ⟨cvC, nFj, hctor_here⟩
      · exact hrec j (by omega) hj2
    | .quot _ _ => simp [kciEnum] at hveq

private theorem pos_group_go_step (S : PosShared) (n : Nat)
    (ih : ∀ m < n, P_aug S m ∧ P_fields S m ∧ P_group S m ∧ P_group_go S m ∧ P_aux_ctors S m) :
    P_group_go S n := by
  intro ctxBase baseTargets Γ_base Γ_cont bCblk ak pos cb ms blkBytes addrs_suf cIdxs instTys us pArgs
    x_cblk x_cblocks x_members x_pArgs x_us x_cont_ars x_cont_types x_cont_vals r h h' cs grpNames
    hlen hext hsub hpos_len hak_pos hak_le hak_lt hhash_blk haddr_blk hde_blk hcb_rec hcb_info
    hprefix hnodup hc_len ht_len hpArgs_lt hpArgs_lbb hmem_all haddrs_ix hΓ_cont hctx_cont
    hbCblk hcblocks hmem_rep hpArgs hΓ_agree hus ev
  cases addrs_suf with
  | nil =>
    intro _ _ c hc1 hc2
    simp only [List.length_nil, Nat.add_zero] at hpos_len; omega
  | cons a_pos rest =>
    match Obs.«KernelModeled::check_cont_group_go».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hmem_rep ld) (by simp)
    | .Cons x_rest x_aux _ _ _ m1 p1 cs1 x_anl _ x_anp x_ani x_anctors _ x_ablk x_aidx
        v_ac m2 cs2 cs_rec ld ev_ci ld_ci ev_ac ev_rec hc =>
      subst hc
      obtain ⟨a', rest', hcons, ha_tup, hrest_rep⟩ := RepList.cons_of_load hmem_rep ld
      injection hcons with ha' hrest'; subst ha' hrest'
      rcases ha_tup with ⟨xa, xf, xs, xu, htup, ha_pos⟩
      injection htup with hl_t; injection hl_t with hxa _; subst hxa
      have hpos_lt : pos < ak := by simp only [List.length_cons] at hpos_len; omega
      have ha_ix : ixAddr a_pos = iprjAddr (ixAddr bCblk) pos := by
        simpa using haddrs_ix 0 a_pos rfl
      obtain ⟨hhash_pos, hres_pos, hfind_ex, ⟨ind, hind_get, hcaps_pos, hctors_find⟩,
        ⟨cvM, capsM, ibsM, sM, hfindM, hlpsM, huM, hstripM, hsM_res, hibsM_no⟩, hrec_counts⟩ :=
        hmem_all pos hpos_lt
      have hcg1 : CoreGood S.cS₀ cs1 := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
      have hall_ci : S.cS₀.allowedTop "Ingress::get_ci" [x_aux] h :=
        S.hgood_root.allowedTop (hsub _ (by simp))
      obtain ⟨rawBytes, _, cm_raw, _, _, _, b_ci, iv_ci, hhash_raw, haddr_raw, hde_raw, _,
          _, _, _, _, hb_ci, hidx_raw, _, hcm_raw_info, _, _⟩ :=
        Ingress.inductRecord_raw_of_get_ci ev_ci hcg1.bounded ha_pos ld_ci
      have hhash_raw_root : Hashed S.cs_root rawBytes :=
        hashed_mono (fun cl hcl => hsub cl (by simp [hcl])) hhash_raw
      have hraw_eq : rawBytes = Ixon.serConstant ⟨.iPrj ⟨pos.toUInt64, ixAddr bCblk⟩, #[], #[], #[], #[]⟩ := by
        by_contra hne
        exact S.hgood_root.noCollision (.inl ⟨iprjAddr (ixAddr bCblk) pos, _, _,
          .inr (.inr ⟨hhash_pos, rfl⟩), hhash_raw_root, hne, haddr_raw.trans ha_ix⟩)
      have hde_pos := Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj pos.toUInt64 bCblk)
      rw [hraw_eq, hde_pos] at hde_raw
      injection hde_raw with hcm_eq
      have hinfo_eq := congrArg Ixon.Constant.info hcm_eq
      rw [hcm_raw_info] at hinfo_eq
      injection hinfo_eq with hp_eq
      have hb_ci_eq : ixAddr b_ci = ixAddr bCblk := (congrArg Ixon.InductiveProj.block hp_eq).symm
      have hiv_eq : ZMod.val iv_ci = pos := by
        have hu := (congrArg Ixon.InductiveProj.idx hp_eq).symm
        have h1 : ZMod.val iv_ci % 18446744073709551616 = pos % 18446744073709551616 := by
          simpa [Nat.toUInt64] using congrArg UInt64.toNat hu
        have h2 : ZMod.val iv_ci < 18446744073709551616 :=
          Nat.lt_trans (ZMod.val_lt iv_ci) (by decide)
        omega
      have haidx_eq : x_aidx = .field (pos : F) := by
        rw [hidx_raw, ← hiv_eq, ZMod.natCast_zmod_val]
      subst haidx_eq
      obtain ⟨cm_rec, b_ir, i_ir, hcm_rec, hb_ir, hir_eq, hcm_rec_info⟩ :=
        S.hlf₀.inductRecord x_aux p1 h m1 cs1 a_pos _ _ _ _ _ _ _ _
          ev_ci hall_ci (by rwa [ha_ix]) hcg1.raw ha_pos ld_ci
      have hir_val : ZMod.val i_ir = pos := by
        have h1 : i_ir = (pos : F) := Value.field.inj hir_eq.symm
        rw [h1]; exact ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : pos < 72057594037927936) (by decide))
      have hbir_eq : ixAddr b_ir = ixAddr bCblk := (repAddressRef_ixAddr_unique hb_ir hb_ci).trans hb_ci_eq
      have hcm_p_idx : (ZMod.val i_ir).toUInt64.toNat = pos := by
        rw [hir_val]; have : pos < 18446744073709551616 := by omega
        simpa [Nat.toUInt64] using Nat.mod_eq_of_lt this
      obtain ⟨_, _, _, _, _, hld_ind, _, _, _, hctors_lt⟩ :=
        S.hlf₀.indRecord x_aux p1 h m1 cs1 a_pos cm_rec cb ⟨(ZMod.val i_ir).toUInt64, ixAddr b_ir⟩ ms ind
          ev_ci hcg1.raw ha_pos hcm_rec hcm_rec_info (by rwa [hbir_eq]) hcb_info (by rwa [hcm_p_idx])
      obtain ⟨hnp_f, hni_f⟩ := hrec_counts cm_rec ind ⟨(ZMod.val i_ir).toUInt64, ixAddr b_ir⟩
        (by rwa [← ha_ix]) hcm_rec_info hbir_eq (by rwa [hcm_p_idx])
      rw [ld_ci] at hld_ind
      injection hld_ind with h1; injection h1 with _ _ h1
      injection h1 with _ h1; injection h1 with _ h1; injection h1 with hnp_eq' h1
      injection h1 with hni_eq' h1; injection h1 with hnc_eq' _
      have hxnp : x_anp = .field (pArgs.length : F) := by rw [hnp_eq', hnp_f]
      have hxni : x_ani = .field (cIdxs.getD pos 0 : F) := by rw [hni_eq', hni_f]
      have hxnc : x_anctors = .field (ind.ctors.size : F) := hnc_eq'
      obtain ⟨ci, hfind_ci, hci_rep⟩ := S.hlf₀.getCI x_aux p1 h m1 cs1 a_pos ev_ci hall_ci (by rwa [ha_ix]) hcg1 ha_pos
      rw [ha_ix, hfindM] at hfind_ci; injection hfind_ci with hci_eq; subst hci_eq
      rcases hci_rep with ⟨ci_v, hld_ci, hci_v⟩
      rw [ld_ci] at hld_ci; injection hld_ci with hveq
      have hxnl : x_anl = .field (us.length : F) := by
        match hci_v with
        | .induct hv_i _ _ =>
          injection hveq with _ _ hargs; injection hargs with hnl_i _
          rw [hnl_i, hv_i.1, hlpsM, List.length_range]
        | .quot _ _ => simp [kciEnum] at hveq
      subst hxnl hxnp hxni hxnc
      have e1 := ev_ci.heap_extends
      have e2 := ev_ac.heap_extends
      have e02 := e1.trans e2
      have hb_ci_eq_b : b_ci = bCblk := Claim.ixAddr_injective hb_ci_eq
      subst hb_ci_eq_b
      have hlen_ac : cs2.length < n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hac := (ih cs2.length hlen_ac).2.2.2.2 (Nat.le_refl _) (hext.trans e1)
        (fun cl hcl => hsub cl (by simp [hcl])) hpos_lt hak_pos hak_le hak_lt
        (Nat.zero_le _) hctors_lt hhash_blk haddr_blk hde_blk hcb_rec hcb_info hind_get hprefix
        hnodup hc_len ht_len hpArgs_lt hpArgs_lbb
        (fun i hi => let ⟨h1, h2, h3, _⟩ := hmem_all i hi; ⟨h1, h2, h3⟩)
        hctors_find
        hΓ_cont (hctx_cont.mono e1) hb_ci
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e1 hcblocks)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e1 hpArgs)
        hΓ_agree (hus.mono e1) ev_ac
      have hmem_here : ∀ (ctx : ModeledPosCtx .anon), ctx.nP = S.nP →
          ModeledPosContMem rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx ctxBase baseTargets
            (List.range us.length) pArgs.length us pArgs S.resSort grpNames cIdxs instTys pos := by
        intro ctx hctx_nP
        let ctorKeys : List KKey := (List.range ind.ctors.size).map fun j => S.cS₀.κ (cprjAddr (ixAddr b_ci) pos j)
        let ctors : List (ConstantVal .anon × Nat) :=
          List.ofFn fun (j : Fin ind.ctors.size) =>
            let h := hac j.1 (Nat.zero_le _) j.2
            (h.choose, h.choose_spec.choose)
        have hfind_grp : S.cS₀.env.find? (grpNames.getD pos default) = some (.indInfo cvM capsM) := by
          have hget : grpNames[pos]? = some (S.cS₀.κ (iprjAddr (ixAddr b_ci) pos)) := by
            simp [grpNames, hpos_lt]
          rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]; exact hfindM
        have hcapsM_ctors : capsM.ctors = ctorKeys := (hcaps_pos cvM capsM hfindM).2.2
        refine .mk (ctors := ctors) hfind_grp hlpsM (by rwa [← hlpsM]) hstripM hsM_res
          (fun b hb => by rw [hctx_nP]; exact hibsM_no b hb)
          (by rw [hcapsM_ctors]; simp [ctors, ctorKeys]) ?_
        intro j hj
        have hj_lt : j < ind.ctors.size := by simpa [ctors] using hj
        have hck : capsM.ctors.getD j default = S.cS₀.κ (cprjAddr (ixAddr b_ci) pos j) := by
          rw [hcapsM_ctors, List.getD_eq_getElem?_getD]; simp [ctorKeys, hj_lt]
        have hct_j : ctors[j] = ((hac j (Nat.zero_le _) hj_lt).choose,
            (hac j (Nat.zero_le _) hj_lt).choose_spec.choose) := by
          simp [ctors]
        rw [hck, hct_j]
        exact (hac j (Nat.zero_le _) hj_lt).choose_spec.choose_spec
      have hlen_rec : cs_rec.length < n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hrec := (ih cs_rec.length hlen_rec).2.2.2.1 (pos := pos + 1) (Nat.le_refl _) (hext.trans e02)
        (fun cl hcl => hsub cl (by simp [hcl]))
        (by simp only [List.length_cons] at hpos_len; omega) hak_pos hak_le hak_lt
        hhash_blk haddr_blk hde_blk hcb_rec hcb_info hprefix hnodup hc_len ht_len
        hpArgs_lt hpArgs_lbb hmem_all
        (fun t_idx a ha => by
          have h0 := haddrs_ix (t_idx + 1) a (by simpa using ha)
          simpa [Nat.add_assoc, Nat.add_comm 1 t_idx] using h0)
        hΓ_cont (hctx_cont.mono e02)
        (Bytes.repAddressRef_heapMono₂ addrTy e02 hbCblk)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e02 hcblocks)
        (repList_heapMono₂ derivedEntryListEnum
          (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
            ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩) e02 hrest_rep)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e02 hpArgs)
        hΓ_agree (hus.mono e02) ev_rec
      intro ctx hctx_nP c hc1 hc2
      by_cases hceq : c = pos
      · subst hceq; exact hmem_here ctx hctx_nP
      · exact hrec ctx hctx_nP c (by omega) hc2

private theorem pos_group_step (S : PosShared) (n : Nat)
    (ih : ∀ m < n, P_aug S m ∧ P_fields S m ∧ P_group S m ∧ P_group_go S m ∧ P_aux_ctors S m) :
    P_group S n := by
  intro ctxBase baseTargets Γ_base bCblk us pArgs c_sp_ex x_cblk x_pArgs x_c_sp x_us
    x_base_ars x_base_types x_base_vals r h h' cs hlen hext hsub hctx hhas_mem hbCblk
    hpArgs hc_sp_len hc_sp_eq hc_sp_addr hc_sp_rep hus ev
  match Obs.«KernelModeled::check_cont_group».obs ev with
  | .run v_mems m1 cs1 w_rest x_c0 w1 w2 w3 v_tyF m3 cs3 v_app m2 cs2 m_c0
      v_ak m4 cs4 m5 cs5 x_ct x_ca x_cv m_up m_nil cs_go v_chi
      ev_bfo ld_m0 hm_c0 ev_app ev_inf ev_len ev_pch hm_up hm_nil op_chi ev_go hc =>
    subst hc hm_c0 hm_up hm_nil
    obtain ⟨ak, cb, ms, addrs, blkBytes, haddrs_len, hhash_blk, haddr_blk, hde_blk,
        hcb_rec, hcb_info, hak_pos, hak_le, hak_lt, hprefix, hnodup, haddrs_rep, haddrs_spec⟩ :=
      build_flat_originals_muts_spec S.hef₀.tableWf S.hcont₀ hhas_mem S.hgood_root.raw
        (fun cl hcl => hsub cl (by simp [hcl])) hbCblk ev_bfo
    have e1 := ev_bfo.heap_extends
    have e_c0 : Heap.Extends m1 (m1 ++ [.construct kexprEnum "Const" [x_c0, x_us]]) := Heap.Extends.snoc _ _
    have e2 := ev_app.heap_extends
    have e3 := ev_inf.heap_extends
    have e4 := ev_len.heap_extends
    have e5 := ev_pch.heap_extends
    have e_nil : Heap.Extends m5 (m5 ++ [.construct addrListEnum "Nil" []]) := Heap.Extends.snoc _ _
    have e_up : Heap.Extends (m5 ++ [.construct addrListEnum "Nil" []])
        ((m5 ++ [.construct addrListEnum "Nil" []]) ++
          [.construct addrListEnum "Cons" [x_cblk, .ptr (.enum addrListEnum) m5.length]]) := Heap.Extends.snoc _ _
    have e02 := e1.trans (e_c0.trans e2)
    have e03 := e02.trans e3
    have e04 := e03.trans e4
    have e05 := e04.trans e5
    have e0up := e05.trans (e_nil.trans e_up)
    obtain ⟨a0, rest0, hcons0, ha0_tup, _⟩ := RepList.cons_of_load haddrs_rep ld_m0
    rcases ha0_tup with ⟨xa0, _, _, _, htup0, ha0_rep⟩
    injection htup0 with hl0; injection hl0 with hxa0 _; subst hxa0
    have ha0_eq : a0 = addrs[0]'(by omega) := by simp [hcons0]
    have ha0_ix : ixAddr a0 = iprjAddr (ixAddr bCblk) 0 := by
      rw [ha0_eq]; exact (haddrs_spec 0 hak_pos).1
    have hres_a0 : Resolved (S.cS₀.κ (ixAddr a0)) := ⟨by rw [ha0_ix]; exact (haddrs_spec 0 hak_pos).2.2.1⟩
    let grpNames : List KKey := (List.range ak).map fun m => S.cS₀.κ (iprjAddr (ixAddr bCblk) m)
    have hgrp0 : grpNames.getD 0 default = S.cS₀.κ (ixAddr a0) := by
      rw [List.getD_eq_getElem?_getD]; simp [grpNames, hak_pos, ha0_ix]
    rcases hus with ⟨us_heap, hus_heap, hus_eq⟩
    have hc0_tm : Tm S.cS₀.κ ctxBase.hi Γ_base (m1 ++ [.construct kexprEnum "Const" [x_c0, x_us]]) 0
        (.const (grpNames.getD 0 default) us) (.ptr (.enum kexprEnum) m1.length) := by
      rw [hgrp0]
      have : Resolved (S.cS₀.κ (ixAddr a0)) := hres_a0
      exact Tm.const (by simp [kexprEnum])
        (Bytes.repAddressRef_heapMono₂ addrTy e_c0 ha0_rep)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e1.trans e_c0) hus_heap) hus_eq
    have hpArgs_c0 := repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) (e1.trans e_c0) hpArgs
    have happ_tm : Tm S.cS₀.κ ctxBase.hi Γ_base m2 0
        (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) v_app :=
      apply_spine_tm_spec hc0_tm hpArgs_c0 ev_app
    have hcg3 : CoreGood S.cS₀ cs3 := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨tyF, _, hinf_tyF⟩ :=
      scoped_core_infer (S.hrc.mono (hext.trans e02)) (hctx.mono e02).ty_base hctx.sc_base
        S.hef₀ S.hlf₀ hcg3 ev_inf happ_tm
    obtain ⟨hvak, hm4⟩ := derivedEntryList_length_spec ev_len
      (repList_heapMono₂ derivedEntryListEnum
        (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
          ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩)
        (e_c0.trans (e2.trans e3)) haddrs_rep)
    subst hm4
    rw [haddrs_len] at hvak; subst hvak
    have hvchi : v_chi = .field ((ctxBase.hi + ak : Nat) : F) := evalBinOp_add_nat ctxBase.hi ak op_chi
    subst hvchi
    obtain ⟨base_ars, hlen_ba, hget_ba, hbase_ars_rep⟩ := hctx.ars_rep
    obtain ⟨baseTargets_ex, hlen_bex, heq_base, haddr_base, hvals_base⟩ := hctx.vals_rep
    have hres_all : ∀ a ∈ addrs, S.cS₀.κ (ixAddr a) ≠ unresolvedKey := by
      intro a ha
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ha
      rw [← hget, (haddrs_spec i (by omega)).1]
      exact (haddrs_spec i (by omega)).2.2.1
    have hcg5 : CoreGood S.cS₀ cs5 := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    have haddrs_m3 := repList_heapMono₂ derivedEntryListEnum
      (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
        ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩)
      (e_c0.trans (e2.trans e3)) haddrs_rep
    obtain ⟨Γ_cont, cIdxs, instTys, x_ct', x_ca', x_cv', hc_len, ht_len, htup_pch,
        hΓ_agree, hΓ_cont, hty_cont, hsc_cont, hars_cont, hvals_cont, hpch_mems⟩ :=
      prepare_cont_holes_spec (by simp [ModeledPosCtx.hi, hctx.nP_eq]) hctx.hi_lt
        hus_eq S.hcont₀ S.hlf₀ addrs 0 base_ars baseTargets_ex.reverse Γ_base (by omega) hres_all (fun _ _ => rfl)
        hcg5 (Bytes.repAddressRef_heapMono₂ addrTy e03 hbCblk) haddrs_m3
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e03 hpArgs)
        (tmOExactList_mono e03 hc_sp_rep)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e03 hus_heap)
        (repKLevel_heapMono₂ (hext.trans e03) S.hlvl0)
        (by simpa using (hctx.mono e03).ty_base) (by simpa using hctx.sc_base)
        (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e03 hbase_ars_rep)
        (tmOExactList_mono e03 hvals_base) ev_pch
    injection htup_pch with hlp; injection hlp with hxct hlp; injection hlp with hxca hlp
    injection hlp with hxcv _; subst hxct hxca hxcv
    rw [haddrs_len] at hc_len ht_len
    have hlen_cont : RepList kexprListEnum (fun _ _ _ => True) m5
        (List.replicate (ctxBase.hi + ak - S.d₀) ()) x_ct := by
      have h0 := prepare_cont_holes_typesLen (d₀ := S.d₀) (base_hi := ctxBase.hi)
        (by have := S.hd₀_le; simp [ModeledPosCtx.hi, hctx.nP_eq]; omega)
        addrs 0 haddrs_m3 (by simpa using (hctx.mono e03).len_base) ev_pch
      simpa [haddrs_len] using h0
    have hchi_lt : ctxBase.hi + ak < 144115188075855872 :=
      depth_lt_of_typesLen (cl := {
          name := "KernelModeled::check_cont_group_go",
          args := [S.x_rc, S.x_block, S.x_blocks, x_cblk,
            .ptr (.enum addrListEnum) (m5 ++ [Value.construct addrListEnum "Nil" []]).length,
            v_mems, .field (ak : F), x_pArgs, x_us, S.x_derived,
            .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
            .field ((ctxBase.hi + ak : Nat) : F), x_ca, x_ct, x_cv,
            S.x_lvl0, S.x_types_root, S.x_root_ars, S.x_root_vals],
          heap := (m5 ++ [Value.construct addrListEnum "Nil" []]) ++
            [Value.construct addrListEnum "Cons" [x_cblk, .ptr (.enum addrListEnum) m5.length]] })
        S.hgood_root.bounded
        (by have := S.hd₀_le; simp [ModeledPosCtx.hi, hctx.nP_eq]; omega)
        (by have := S.hd₀_le; have := S.hnP_lt; omega)
        (e_nil.trans e_up) (hsub _ (by simp [addrListEnum])) (by simp) rfl hlen_cont
    let newTargets := contHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs
    let newTargets_ex := addrs.map fun a => Expr.mkAppN (.const (Core.keyOf S.cS₀.t (ixAddr a)) us_heap) c_sp_ex
    have heq_new : ∀ c < cIdxs.length,
        ExprEqPW (newTargets.getD c (.sort .zero)) (newTargets_ex.getD c (.sort .zero)) := by
      intro c hc_lt
      have hc_ak : c < ak := by omega
      have hget_nt : newTargets.getD c (.sort .zero) =
          Expr.mkAppN (.const (S.cS₀.κ (iprjAddr (ixAddr bCblk) c)) us)
            (pArgs.map (substHolesConcrete ctxBase.nP ctxBase.hi baseTargets 0 0)) := by
        simp [newTargets, contHoleTargets, grpNames, List.getD_eq_getElem?_getD, hc_ak]
      have hget_nex : newTargets_ex.getD c (.sort .zero) =
          Expr.mkAppN (.const (Core.keyOf S.cS₀.t (ixAddr (addrs[c]'(by omega)))) us_heap) c_sp_ex := by
        simp [newTargets_ex, List.getD_eq_getElem?_getD, show c < addrs.length by omega]
      rw [hget_nt, hget_nex]
      have hix_c : ixAddr (addrs[c]'(by omega)) = iprjAddr (ixAddr bCblk) c := (haddrs_spec c hc_ak).1
      have hres_c : S.cS₀.κ (iprjAddr (ixAddr bCblk) c) ≠ unresolvedKey := (haddrs_spec c hc_ak).2.2.1
      have hkey_c : S.cS₀.κ (iprjAddr (ixAddr bCblk) c) = Core.keyOf S.cS₀.t (ixAddr (addrs[c]'(by omega))) := by
        rw [hix_c]; exact S.cS₀.key_eq hres_c
      obtain ⟨hus_l, hus_m⟩ := lvEqList_eval_eq hus_eq
      refine exprEqPW_mkAppN (show ExprEqPW (.const _ _) (.const _ _) from ⟨hkey_c, hus_l, hus_m⟩)
        (by rw [List.length_map, hc_sp_len]) fun i hi => ?_
      rw [List.length_map] at hi
      have hget_m : (pArgs.map (substHolesConcrete ctxBase.nP ctxBase.hi baseTargets 0 0)).getD i (.sort .zero) =
          substHolesConcrete ctxBase.nP ctxBase.hi baseTargets 0 0 (pArgs.getD i (.sort .zero)) := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget_m]
      exact hc_sp_eq i hi
    have haddr_new : ∀ t ∈ newTargets_ex, AddrIn S.addrOk (Core.keyOf S.cS₀.t) t := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      exact addrIn_mkAppN (S.haddrOk_κ₀ a (hres_all a ha)) hc_sp_addr
    have hctx_cont : CtxState S (ctxBase.pushCont cIdxs)
        (baseTargets ++ contHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs)
        Γ_cont m5 x_ct x_ca x_cv :=
      (hctx.mono e05).pushCont hlen_ba hget_ba (by rw [hc_len]; exact hchi_lt)
        (fun c hc => by
          have hc' : c < addrs.length := by omega
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hni_lt, _⟩ := hpch_mems c hc'
          exact hni_lt)
        (fun i hi => hΓ_agree i (by omega))
        (by simpa [hc_len, haddrs_len] using hty_cont)
        (by simpa [hc_len] using hlen_cont)
        (by simpa [hc_len, haddrs_len] using hsc_cont) hars_cont
        hlen_bex heq_base haddr_base
        (by simp [newTargets, contHoleTargets, grpNames, hc_len])
        (by simp [newTargets_ex, haddrs_len, hc_len])
        heq_new haddr_new hvals_cont
    have hpArgs_lt39 : pArgs.length < 2 ^ 39 :=
      RomBound.bounded_length_lt S.hgood_root.bounded
        (c := {
          name := "KernelWhnf::apply_spine",
          args := [.ptr (.enum kexprEnum) m1.length, x_pArgs],
          heap := m1 ++ [.construct kexprEnum "Const" [x_c0, x_us]] })
        (hsub _ (by simp [kexprEnum])) (by simp) hpArgs_c0
    have hpArgs_lbb : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true := by
      intro d hd
      obtain ⟨_, htm_d⟩ := repList_mem hpArgs hd
      exact tm_looseBVarsBounded htm_d
    have hcblocks_rep : RepList addrListEnum (Bytes.RepAddressRef addrTy)
        ((m5 ++ [Value.construct addrListEnum "Nil" []]) ++
          [Value.construct addrListEnum "Cons" [x_cblk, .ptr (.enum addrListEnum) m5.length]])
        [bCblk] (.ptr (.enum addrListEnum) (m5 ++ [Value.construct addrListEnum "Nil" []]).length) := by
      have hnil_cell : (m5 ++ [Value.construct addrListEnum "Nil" []])[m5.length]? =
          some (Value.construct addrListEnum "Nil" []) := by simp [addrListEnum]
      have hcons_cell :
          ((m5 ++ [Value.construct addrListEnum "Nil" []]) ++
            [Value.construct addrListEnum "Cons" [x_cblk, .ptr (.enum addrListEnum) m5.length]])[
              (m5 ++ [Value.construct addrListEnum "Nil" []]).length]? =
          some (Value.construct addrListEnum "Cons" [x_cblk, .ptr (.enum addrListEnum) m5.length]) := by
        simp [addrListEnum]
      exact .cons hcons_cell (Bytes.repAddressRef_heapMono₂ addrTy e0up hbCblk)
        (.nil (e_up.getElem?_eq hnil_cell))
    have hlen_go : cs_go.length < n := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have hgo_res := (ih cs_go.length hlen_go).2.2.2.1 (ak := ak) (pos := 0) (cb := cb) (ms := ms)
      (blkBytes := blkBytes) (addrs_suf := addrs) (cIdxs := cIdxs) (instTys := instTys)
      (Nat.le_refl _) (hext.trans e0up)
      (fun cl hcl => hsub cl (by simp [hcl])) (by simp [haddrs_len]) hak_pos hak_le hak_lt
      hhash_blk haddr_blk hde_blk hcb_rec hcb_info hprefix hnodup hc_len ht_len
      (by omega) hpArgs_lbb
      (fun i hi => by
        obtain ⟨hix, hhash_i, hres_i, hfind_i, hind_i⟩ := haddrs_spec i hi
        obtain ⟨cv, caps, ibs, sM, hfind_p, hlps_p, hu_p, hst_p, hsM_p, hibs_p, _, hrec_p⟩ :=
          hpch_mems i (by omega)
        refine ⟨hhash_i, hres_i, hfind_i, hind_i, ?_, ?_⟩
        · refine ⟨cv, caps, ibs, sM, by rwa [← hix], hlps_p, ?_, ?_, hsM_p, hibs_p⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hu_p
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hst_p
        · intro cm ind p hcm hpi hpb hind_m
          have hcm' : Ix.Cert.recordAt S.cS₀.E (ixAddr (addrs[i]'(by omega))) = some cm := by
            rw [hix]; exact hcm
          have hcb' : Ix.Cert.recordAt S.cS₀.E p.block = some cb := by
            rw [hpb]; exact hcb_rec
          have hget_ci : cIdxs.getD i 0 = cIdxs[i]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hget_ci]
          exact hrec_p cm cb ms ind p hcm' hpi hcb' hcb_info hind_m)
      (fun t_idx a ha => by
        obtain ⟨ht_lt, hget⟩ := List.getElem?_eq_some_iff.mp ha
        rw [← hget, Nat.zero_add]
        exact (haddrs_spec t_idx (by omega)).1)
      (fun i hi => by
        have h0 := hΓ_cont i (by omega)
        rw [Nat.add_zero] at h0
        rw [h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some])
      (hctx_cont.mono (e_nil.trans e_up))
      (Bytes.repAddressRef_heapMono₂ addrTy e0up hbCblk) hcblocks_rep
      (repList_heapMono₂ derivedEntryListEnum
        (fun _ _ _ _ ext ⟨xa, xf, xs, xu, hv, hra⟩ =>
          ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra⟩)
        (e_c0.trans (e2.trans (e3.trans (e5.trans (e_nil.trans e_up))))) haddrs_rep)
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e0up hpArgs)
      (fun i hi => hΓ_agree i (by omega))
      ⟨us_heap, repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e0up hus_heap, hus_eq⟩
      ev_go
    refine ⟨ak, cb, ms, addrs, blkBytes, cIdxs, instTys, haddrs_len,
      hak_pos, hak_le, hak_lt, hhash_blk, haddr_blk, hde_blk, hcb_rec, hcb_info, hprefix,
      hnodup, hc_len, ht_len, fun i hi => (haddrs_spec i hi).1, ?_, ⟨tyF, hinf_tyF⟩,
      fun ctx hctx_nP c hc => hgo_res ctx hctx_nP c (Nat.zero_le _) hc⟩
    intro i hi
    obtain ⟨_, _, _, _, ⟨ind_i, hind_i, hcaps_i, _⟩⟩ := haddrs_spec i hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hni_lt, hrec_p⟩ := hpch_mems i (by omega)
    have hget_ci : cIdxs.getD i 0 = cIdxs[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    refine ⟨by rw [hget_ci]; exact hni_lt, fun ind' cv' caps' hind' hfind' => ?_, ?_⟩
    · rw [hind_i] at hind'
      have heq_ind : ind_i = ind' := Ixon.MutConst.indc.inj (Option.some.inj hind')
      subst heq_ind
      exact hcaps_i cv' caps' hfind'
    · intro cm ind p hcm hpi hpb hind_m
      have hcm' : Ix.Cert.recordAt S.cS₀.E (ixAddr (addrs[i]'(by omega))) = some cm := by
        rw [(haddrs_spec i hi).1]; exact hcm
      have hcb' : Ix.Cert.recordAt S.cS₀.E p.block = some cb := by
        rw [hpb]; exact hcb_rec
      rw [hget_ci]
      exact (hrec_p cm cb ms ind p hcm' hpi hcb' hcb_info hind_m).2

/-- Shared container-arm proof for both `other_other_other_Const_Induct_n0` (`ctxBase = ctx.resetCont`)
and `other_other_other_Const_Induct_other` (`ctxBase = ctx`) in `pos_aug_step`. -/
private theorem pos_aug_cont_common {S : PosShared} {n : Nat}
    (ih_group : ∀ m < n, P_group S m)
    {ctx ctxBase : ModeledPosCtx .anon} {targets baseTargets : List KExpr}
    {Γ_base Γ_base' Γ : Nat → KExpr}
    {depth : Nat} {forb : List Nat} {dom w : KExpr}
    {x_w x_head x_args x_caddr x_us x_cnl w_cty x_cnp x_cni w_cnc x_cuns x_cblk w_cidx
      v_aeq v_lus v_largs v_sum v_take v_drop v_cl v_low v_shl_nh v_shl v_cg
      x_forb x_holes_ar x_types_base x_hole_vals x_base_ars x_base_types x_base_vals : SourceValue F}
    {m_eq m_cs m_ci m_aeq m_lus m_largs m_take m_drop m_cl m_low_in m_low m_shl m_cg_in m_cg : Heap F}
    {p_ci : SourceValue F}
    {cs_cs cs_ci cs_aeq cs_lus cs_largs cs_take cs_drop cs_cl cs_low cs_shl cs_cg : List (Call F)}
    (hbase_or : (ctxBase = ctx ∧ baseTargets = targets) ∨
      (ctxBase = ctx.resetCont ∧ baseTargets = S.rootTargets))
    (hcg_lt : cs_cg.length < n)
    (hext_cs : Heap.Extends S.h_root m_cs)
    (hext_cl_low : Heap.Extends m_cl m_low_in)
    (hext_shl_cg : Heap.Extends m_shl m_cg_in)
    (hsub_cs : ∀ cl ∈ cs_cs, cl ∈ S.cs_root)
    (hsub_ci : ∀ cl ∈ ({ name := "Ingress::get_ci", args := [x_caddr], heap := m_cs } : Call F) :: cs_ci, cl ∈ S.cs_root)
    (hsub_lus : ({ name := Obs.Names.«Lists::length<&KernelTypes::KLevelNode>», args := [x_us], heap := m_aeq } : Call F) ∈ S.cs_root)
    (hsub_largs : ({ name := Obs.Names.«Lists::length<&KernelTypes::KExprNode>», args := [x_args], heap := m_lus } : Call F) ∈ S.cs_root)
    (hsub_cl : ∀ cl ∈ cs_cl, cl ∈ S.cs_root)
    (hsub_low : ∀ cl ∈ cs_low, cl ∈ S.cs_root)
    (hsub_shl : ∀ cl ∈ cs_shl, cl ∈ S.cs_root)
    (hsub_cg : ∀ cl ∈ cs_cg, cl ∈ S.cs_root)
    (hctx : CtxState S ctx targets Γ_base m_cs x_types_base x_holes_ar x_hole_vals)
    (hctxBase : CtxState S ctxBase baseTargets Γ_base' m_low x_base_types x_base_ars x_base_vals)
    (hhi_le : ctx.hi ≤ depth)
    (hdep_lt : depth < 144115188075855872)
    (hΓ_agree : ∀ i < ctx.hi, Γ i = Γ_base i)
    (hΓ_agree_base : ∀ i < ctxBase.hi, Γ i = Γ_base' i)
    (hforb_range : ∀ f ∈ forb, ctx.hi ≤ f ∧ f < depth)
    (hforb_m_drop : RepList fieldListEnum (fun _ (x : Nat) v => v = .field (x : F)) m_drop forb x_forb)
    (hred : Red S.cS₀.env depth dom w)
    (hw_tm : Tm S.cS₀.κ depth Γ m_eq 0 w x_w)
    (ev_cs : ObsFn W "KernelTypes::collect_spine" [x_w] m_eq (.tuple [x_head, x_args]) m_cs cs_cs)
    (ld_h : loadValue m_cs x_head = .ok (.construct kexprEnum "Const" [x_caddr, x_us]))
    (ev_ci : ObsFn W "Ingress::get_ci" [x_caddr] m_cs p_ci m_ci cs_ci)
    (ld_ci : loadValue m_ci p_ci = .ok (.construct kciEnum "Induct"
      [x_cnl, w_cty, x_cnp, x_cni, w_cnc, x_cuns, x_cblk, w_cidx]))
    (ev_aeq : ObsFn W "Bytes::address_eq" [x_cblk, S.x_block] m_ci v_aeq m_aeq cs_aeq)
    (ev_lus : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KLevelNode>» [x_us] m_aeq v_lus m_lus cs_lus)
    (hv_lus : v_lus = x_cnl)
    (ev_largs : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [x_args] m_lus v_largs m_largs cs_largs)
    (op_sum : evalBinOp .add x_cnp x_cni = .ok v_sum)
    (hv_largs : v_largs = v_sum)
    (ev_take : ObsFn W Obs.Names.«Lists::take<&KernelTypes::KExprNode>» [x_args, x_cnp] m_largs v_take m_take cs_take)
    (ev_drop : ObsFn W Obs.Names.«Lists::drop<&KernelTypes::KExprNode>» [x_args, x_cnp] m_take v_drop m_drop cs_drop)
    (ev_cl : ObsFn W "KernelModeled::args_all_clean"
      [v_drop, S.x_blocks, .field (depth : F), .field (S.nP : F), .field (ctx.hi : F), x_forb]
      m_drop v_cl m_cl cs_cl)
    (hv_cl : v_cl = .field 1)
    (ev_low : ObsFn W "KernelModeled::occ_params_lower"
      [v_take, .field ((depth - ctxBase.hi : Nat) : F)] m_low_in v_low m_low cs_low)
    (op_shl_nh : evalBinOp .sub (.field (ctxBase.hi : F)) (.field (S.nP : F)) = .ok v_shl_nh)
    (ev_shl : ObsFn W "KernelModeled::subst_holes_list"
      [v_low, v_shl_nh, x_base_vals] m_low v_shl m_shl cs_shl)
    (ev_cg : ObsFn W "KernelModeled::check_cont_group"
      [S.x_rc, S.x_block, S.x_blocks, x_cblk, v_low, v_shl, x_us, S.x_derived,
        .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
        .field (ctxBase.hi : F), x_base_ars, x_base_types, x_base_vals,
        S.x_lvl0, S.x_types_root, S.x_root_ars, S.x_root_vals]
      m_cg_in v_cg m_cg cs_cg) :
    ∃ domNf : KExpr,
      domNf = w ∧
      ModeledPosFieldD rulesJWFramed S.wsGoal S.cS₀.env S.rootTargets ctx targets depth dom domNf ∧
      (∀ f ∈ forb, exprNoFvarIn f (f + 1) domNf = true) := by
  subst hv_lus hv_largs hv_cl
  have hbd_cs : IxVM.Consistency.Bounded cs_cs := bounded_sub S.hgood_root.bounded hsub_cs
  obtain ⟨H, As, hH, hAs, hw_eq⟩ := collect_spine_tm hbd_cs hw_tm ev_cs
  obtain ⟨a, us_k, hH_eq, ha_rep, ⟨us_heap, hus_heap, hus_eq⟩, hres_a⟩ := tm_const_of_load_resolved hH ld_h
  subst hH_eq
  have hcg_ci : CoreGood S.cS₀ cs_ci := S.hgood_root.sub (fun cl hcl => hsub_ci cl (List.mem_cons_of_mem _ hcl))
  have hall_ci : S.cS₀.allowedTop "Ingress::get_ci" [x_caddr] m_cs :=
    S.hgood_root.allowedTop (hsub_ci _ (List.mem_cons_self ..))
  obtain ⟨ci, hfind_ci, hci_rep⟩ := S.hlf₀.getCI x_caddr p_ci m_cs m_ci cs_ci a ev_ci hall_ci hres_a.ne hcg_ci ha_rep
  rcases hci_rep with ⟨ci_v, hld_ci, hci_v⟩
  rw [ld_ci] at hld_ci; injection hld_ci with hveq
  match hci_v with
  | .induct (cv := cvC) (caps := capsC) hv_ci hcounts_ci hkey_ci =>
    injection hveq with _ _ hargs
    injection hargs with hnl_eq hargs; injection hargs with hty_eq hargs
    injection hargs with hnp_eq hargs; injection hargs with hni_eq hargs
    injection hargs with hnc_eq hargs; injection hargs with hu_eq hargs
    injection hargs with hblk_eq hargs; injection hargs with hidx_eq _
    subst hnl_eq hty_eq hnp_eq hni_eq hnc_eq hu_eq hblk_eq hidx_eq
    obtain ⟨nPc, nIc, nCc, hnp_f, hni_f, hnc_f, hnp_lt, hni_lt, hnc_lt⟩ := hcounts_ci
    subst hnp_f hni_f hnc_f
    obtain ⟨bCblk, iv_c, hbCblk, hiv_eq, hcvC_key⟩ := hkey_ci
    subst hiv_eq
    have hC_name : cvC.name = S.cS₀.κ (ixAddr a) := env_find_ind_name hfind_ci
    have ha_iprj : ixAddr a = iprjAddr (ixAddr bCblk) (ZMod.val iv_c) :=
      scopedKey_inj S.hef₀ hres_a.ne (hC_name.symm.trans hcvC_key)
    obtain ⟨cm_ir, b_ir, i_ir, hcm_ir, hb_ir, hir_eq, hcm_ir_info⟩ :=
      S.hlf₀.inductRecord x_caddr p_ci m_cs m_ci cs_ci a _ _ _ _ _ _ _ _
        ev_ci hall_ci hres_a.ne hcg_ci.raw ha_rep ld_ci
    have hbir_eq : ixAddr b_ir = ixAddr bCblk := repAddressRef_ixAddr_unique hb_ir hbCblk
    rcases Value.field.inj hir_eq with rfl
    have hhas_mem : ∃ i cm ip cv caps,
        S.cS₀.env.find? (S.cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) ∧
        Ix.Cert.recordAt S.cS₀.E (iprjAddr (ixAddr bCblk) i) = some cm ∧
        cm.info = .iPrj ip ∧ ip.block = ixAddr bCblk :=
      ⟨ZMod.val iv_c, cm_ir, ⟨(ZMod.val iv_c).toUInt64, ixAddr b_ir⟩, cvC, capsC,
        by rwa [← ha_iprj], by rwa [← ha_iprj], hcm_ir_info, hbir_eq⟩
    have hne_quot : S.cS₀.κ (ixAddr a) ≠ Ix.Kernel.quotName :=
      S.hcont₀.ind_ne_quot hcm_ir hcm_ir_info
    have hnot_mem : ctx.names.contains (S.cS₀.κ (ixAddr a)) = false := by
      rw [hctx.names_eq]
      cases hcnt : S.memberNames.contains (S.cS₀.κ (ixAddr a)) with
      | false => rfl
      | true =>
        exfalso
        have hnone := S.hfresh_mems _ (List.contains_iff_mem.mp hcnt)
        rw [hfind_ci] at hnone; cases hnone
    have e_ci := ev_ci.heap_extends
    have e_aeq := ev_aeq.heap_extends
    have e_lus := ev_lus.heap_extends
    have e_largs := ev_largs.heap_extends
    have e_take := ev_take.heap_extends
    have e_drop := ev_drop.heap_extends
    have e_cl := ev_cl.heap_extends
    have e_low := ev_low.heap_extends
    have e_shl := ev_shl.heap_extends
    have hext_low_cg : Heap.Extends m_low m_cg_in := e_shl.trans hext_shl_cg
    have e_cs_aeq := e_ci.trans e_aeq
    have e_cs_largs := e_cs_aeq.trans (e_lus.trans e_largs)
    have e_cs_low_in := e_cs_largs.trans (e_take.trans (e_drop.trans (e_cl.trans hext_cl_low)))
    have e_cs_cg_in := e_cs_low_in.trans (e_low.trans hext_low_cg)
    have hus_aeq : RepKLevelList m_aeq us_heap x_us :=
      repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e_cs_aeq hus_heap
    obtain ⟨hus_len_f, hm_lus⟩ := klevelList_length_spec ev_lus hus_aeq
    subst hm_lus
    have hus_lt39 : us_heap.length < 2 ^ 39 :=
      RomBound.bounded_length_lt S.hgood_root.bounded hsub_lus (List.mem_cons_self ..) hus_aeq
    have hus_heq_len : us_k.length = us_heap.length := lvEqList_length hus_eq
    have hus_len : us_k.length = cvC.levelParams.length :=
      nat_eq_of_field_eq_bounded (by omega) (by have := hv_ci.2.1; omega)
        (by rw [hus_heq_len, ← hus_len_f, hv_ci.1])
    have hAs_aeq := repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e_cs_aeq hAs
    obtain ⟨hAs_len_f, hm_largs⟩ := kexprList_length_spec ev_largs hAs_aeq
    subst hm_largs
    have hAs_lt39 : As.length < 2 ^ 39 :=
      RomBound.bounded_length_lt S.hgood_root.bounded hsub_largs (List.mem_cons_self ..) hAs_aeq
    have hvsum : v_largs = .field ((nPc + nIc : Nat) : F) := evalBinOp_add_nat nPc nIc op_sum
    have hAs_len : As.length = nPc + nIc :=
      nat_eq_of_field_eq_bounded (by omega) (by omega) (hAs_len_f.symm.trans hvsum)
    obtain ⟨_, htake_rep⟩ := kexprList_take_spec (fun _ _ _ _ ext r => r.mono ext)
      (Nat.lt_trans hnp_lt (by decide)) ev_take hAs_aeq
    obtain ⟨_, hdrop_rep, hm_drop⟩ := kexprList_drop_spec (Nat.lt_trans hnp_lt (by decide))
      ev_drop (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e_take hAs_aeq)
    subst hm_drop
    let pArgs := As.take nPc
    let iArgs := As.drop nPc
    have hAs_split : As = pArgs ++ iArgs := (List.take_append_drop nPc As).symm
    have hpArgs_len : pArgs.length = nPc := by simp [pArgs, hAs_len]
    have hiArgs_len : iArgs.length = nIc := by simp [iArgs, hAs_len]
    have hbd_cl : IxVM.Consistency.Bounded cs_cl := bounded_sub S.hgood_root.bounded hsub_cl
    have hiArgs_clean := args_all_clean_one_spec
      (by simp [ModeledPosCtx.hi, hctx.nP_eq]) hhi_le hdep_lt
      (fun f hf => (hforb_range f hf).2) hbd_cl hdrop_rep hforb_m_drop ev_cl
    have hbase_hi_le : ctxBase.hi ≤ ctx.hi := by
      rcases hbase_or with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Nat.le_refl _
      · simp [ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.resetCont, ModeledPosCtx.k]
    have hbd_low : IxVM.Consistency.Bounded cs_low := bounded_sub S.hgood_root.bounded hsub_low
    have htake_low_in := repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext)
      (e_cl.trans hext_cl_low) htake_rep
    have hpArgs_low : RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ hp 0 A p) m_low pArgs v_low := by
      have h0 := occ_params_lower_tm_spec (shift := depth - ctxBase.hi) (by omega) hdep_lt hbd_low htake_low_in ev_low
      have hsub_eq : depth - (depth - ctxBase.hi) = ctxBase.hi := by omega
      rwa [hsub_eq] at h0
    have hpArgs_base_low : RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ_base' hp 0 A p) m_low pArgs v_low :=
      repList_imp (fun A p r => r.congr_ghost (fun i hi => (hΓ_agree_base i hi).symm)) hpArgs_low
    have hv_shl_nh : v_shl_nh = .field ((ctxBase.hi - ctxBase.nP : Nat) : F) := by
      rw [← hctxBase.nP_eq] at op_shl_nh
      exact evalBinOp_sub_nat (by simp [ModeledPosCtx.hi]) op_shl_nh
    subst hv_shl_nh
    obtain ⟨baseTargets_ex, hlen_bex, heq_base, haddr_base, hvals_base⟩ := hctxBase.vals_rep
    have hhi_sub_base : ctxBase.hi - ctxBase.nP = ctxBase.totalHoles := by simp [ModeledPosCtx.hi]
    obtain ⟨c_sp_ex, hc_sp_len, hc_sp_eq, hc_sp_addr, hc_sp_rep⟩ :=
      subst_holes_list_tm_spec (by simp [ModeledPosCtx.hi]) hctxBase.hi_lt
        (by omega) (fun i hi' => heq_base i (by omega)) S.haddrOk_κ₀ haddr_base
        hvals_base hpArgs_base_low (bounded_sub S.hgood_root.bounded hsub_shl) ev_shl
    have hpArgs_base : RepList kexprListEnum (fun hp A p => Tm S.cS₀.κ ctxBase.hi Γ_base' hp 0 A p) m_cg_in pArgs v_low :=
      repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) hext_low_cg hpArgs_base_low
    obtain ⟨ak, cb, ms, addrs, blkBytes, cIdxs, instTys, haddrs_len,
        hak_pos, hak_le, hak_lt, hhash_blk, haddr_blk, hde_blk, hcb_rec, hcb_info, hprefix,
        hnodup, hc_len, ht_len, haddrs_ix, hcIdxs_rec, hinf_grp, hcont_mems⟩ :=
      ih_group cs_cg.length hcg_lt (Nat.le_refl _) (hext_cs.trans e_cs_cg_in) hsub_cg
        (hctxBase.mono hext_low_cg) hhas_mem
        (Bytes.repAddressRef_heapMono₂ addrTy (e_aeq.trans (e_lus.trans (e_largs.trans (e_take.trans (e_drop.trans (e_cl.trans (hext_cl_low.trans (e_low.trans hext_low_cg)))))))) hbCblk)
        hpArgs_base hc_sp_len hc_sp_eq hc_sp_addr (tmOExactList_mono hext_shl_cg hc_sp_rep)
        ⟨us_heap, repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e_cs_cg_in hus_heap, hus_eq⟩
        ev_cg
    obtain ⟨rawBytes', blkBytes', cm', cb', xs', ind', b_r, iv_r, hh_cm', ha_cm', hde_cm', _,
        hhash_blk', haddr_blk', hde_blk', _, hb_r, hiv_r_eq, _, hcm'_info, hcb'_info, hind'⟩ :=
      Ingress.inductRecord_raw_of_get_ci ev_ci hcg_ci.bounded ha_rep ld_ci
    have hb_r_eq : ixAddr b_r = ixAddr bCblk := repAddressRef_ixAddr_unique hb_r hbCblk
    rcases Value.field.inj hiv_r_eq with rfl
    have hhash_b'_root : Hashed S.cs_root blkBytes' :=
      hashed_mono (fun cl hcl => hsub_ci cl (List.mem_cons_of_mem _ hcl)) hhash_blk'
    have hblk_eq : blkBytes' = blkBytes := by
      by_contra hne
      exact S.hgood_root.noCollision (.inl ⟨ixAddr bCblk, _, _,
        .inr (.inr ⟨hhash_blk, haddr_blk⟩), hhash_b'_root, hne, haddr_blk'.trans hb_r_eq⟩)
    rw [hblk_eq, hde_blk] at hde_blk'
    injection hde_blk' with hcb_eq; subst hcb_eq
    rw [hcb_info] at hcb'_info; injection hcb'_info with hxs_eq; subst hxs_eq
    have hcC_lt_ms : ZMod.val iv_c < ms.size := (Array.getElem?_eq_some_iff.mp hind').1
    have hcC_lt_ak : ZMod.val iv_c < ak := (hprefix (ZMod.val iv_c) hcC_lt_ms).mp ⟨ind', hind'⟩
    have hidx_nat : (ZMod.val iv_c).toUInt64.toNat = ZMod.val iv_c := by
      have : ZMod.val iv_c < 18446744073709551616 := Nat.lt_trans (ZMod.val_lt iv_c) (by decide)
      simpa [Nat.toUInt64] using Nat.mod_eq_of_lt this
    obtain ⟨_, _, _, _, _, hld_ind, _⟩ :=
      S.hlf₀.indRecord x_caddr p_ci m_cs m_ci cs_ci a cm_ir cb ⟨(ZMod.val iv_c).toUInt64, ixAddr b_ir⟩ ms ind'
        ev_ci hcg_ci.raw ha_rep hcm_ir hcm_ir_info (by rwa [hbir_eq]) hcb_info (by rwa [hidx_nat])
    rw [ld_ci] at hld_ind
    injection hld_ind with h1; injection h1 with _ _ h1
    injection h1 with _ h1; injection h1 with _ h1; injection h1 with _ h1; injection h1 with hni_ind_f _
    obtain ⟨hc_lt_56, hcaps_cC, hc_eq_ind⟩ := hcIdxs_rec (ZMod.val iv_c) hcC_lt_ak
    have hni_c_f : ((cIdxs.getD (ZMod.val iv_c) 0 : Nat) : F) = (ind'.indices.toNat : F) :=
      hc_eq_ind cm_ir ind' ⟨(ZMod.val iv_c).toUInt64, ixAddr b_ir⟩
        (by rwa [← ha_iprj]) hcm_ir_info hbir_eq (by rwa [hidx_nat])
    have hiArgs_eq_cIdx : iArgs.length = cIdxs.getD (ZMod.val iv_c) 0 := by
      rw [hiArgs_len]
      exact nat_eq_of_field_eq_bounded (by omega) (by omega)
        (congrArg Value.field ((Value.field.inj hni_ind_f).trans hni_c_f.symm))
    let grpNames := (List.range ak).map fun m => S.cS₀.κ (iprjAddr (ixAddr bCblk) m)
    have hgrp_len : grpNames.length = ak := by simp [grpNames]
    have hgrp_ne : grpNames ≠ [] := by intro h0; have := congrArg List.length h0; simp [grpNames] at this; omega
    have hcapsC_meta := hcaps_cC ind' cvC capsC hind' (by rwa [← ha_iprj])
    have hcapsC_all : capsC.all = grpNames := hcapsC_meta.1
    have hcapsC_ne : capsC.all ≠ [] := by rw [hcapsC_all]; exact hgrp_ne
    have hcapsC_iff : ∀ x, x ∈ grpNames ↔ x ∈ capsC.all := by rw [hcapsC_all]; intro _; exact Iff.rfl
    have hcapsC_np : pArgs.length = capsC.nparams := by
      rw [hpArgs_len, hcapsC_meta.2.1]
      obtain ⟨_, rawB, c_raw, _, hh_r, ha_r, hde_r, _, _, _, hraw_res⟩ :=
        Ingress.get_ci_spec hcg_ci.bounded ha_rep ev_ci
      have hcm_eq : c_raw = cm' := by
        have hbr : rawB = rawBytes' := by
          by_contra hne
          exact hcg_ci.noCollision (.inl ⟨ixAddr a, rawBytes', rawB,
            .inr (.inr ⟨hh_cm', ha_cm'⟩), hh_r, hne, ha_r⟩)
        rw [hbr, hde_cm'] at hde_r
        exact (Except.ok.inj hde_r).symm
      subst hcm_eq
      rw [Ingress.GetCIRawResult, hcm'_info] at hraw_res
      obtain ⟨_, blkB, cb_r, ms_r, ind_r, v_r, hh_b, ha_b, hde_b, _, hcb_r_info, hind_r, hld_r, hraw_i⟩ :=
        hraw_res
      have hcb_r_eq : cb_r = cb := by
        have hbb : blkB = blkBytes' := by
          by_contra hne
          exact hcg_ci.noCollision (.inl ⟨ixAddr b_r, blkBytes', blkB,
            .inr (.inr ⟨hhash_blk', haddr_blk'⟩), hh_b, hne, ha_b⟩)
        rw [hbb, hblk_eq, hde_blk] at hde_b
        exact (Except.ok.inj hde_b).symm
      subst hcb_r_eq
      have hms_r_eq : ms_r = ms := Ixon.ConstantInfo.muts.inj (hcb_r_info.symm.trans hcb_info)
      subst hms_r_eq
      rw [hidx_nat, Array.getElem?_toList] at hind_r
      have hind_r_eq : ind_r = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hind_r.symm.trans hind'))
      subst hind_r_eq
      obtain ⟨_, hnp_ind_lt, _, _, _, _, _, _, _, _, hv_r_eq, _⟩ := hraw_i
      rw [ld_ci] at hld_r
      injection hld_r with hv_eq
      rw [hv_r_eq] at hv_eq
      injection hv_eq with _ _ hargs_eq
      injection hargs_eq with _ hargs_eq; injection hargs_eq with _ hargs_eq
      injection hargs_eq with hnp_eq_f _
      exact nat_eq_of_field_eq_bounded (by omega) (by omega) hnp_eq_f
    have hgrp_cC : grpNames.getD (ZMod.val iv_c) default = S.cS₀.κ (ixAddr a) := by
      rw [List.getD_eq_getElem?_getD]; simp [grpNames, hcC_lt_ak, ha_iprj]
    have hpArgs_ok : ∀ d ∈ pArgs,
        d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧ exprMemberFree ctx.names d = true := by
      intro d hd
      obtain ⟨_, htm_d⟩ := repList_mem hpArgs_base hd
      refine ⟨tm_looseBVarsBounded htm_d, tm_fvarsBelow htm_d, ?_⟩
      rw [hctx.names_eq]
      exact tm_exprMemberFree S.hfresh_κ₀ htm_d
    have hiArgs_ok : ∀ x ∈ iArgs,
        exprMemberFree ctx.names x = true ∧ exprNoFvarIn ctx.nP ctx.hi x = true := by
      intro x hx
      obtain ⟨_, htm_x⟩ := repList_mem hdrop_rep hx
      refine ⟨by rw [hctx.names_eq]; exact tm_exprMemberFree S.hfresh_κ₀ htm_x, ?_⟩
      rw [hctx.nP_eq]; exact (hiArgs_clean x hx).1
    have hhlps_pos : cvC.levelParams = List.range us_k.length := by
      rw [S.hcont₀.ind_pos_lps hfind_ci, hus_len]
    refine ⟨Expr.mkAppN (.const (S.cS₀.κ (ixAddr a)) us_k) (pArgs ++ iArgs),
      by rw [← hAs_split, ← hw_eq], ?_, ?_⟩
    · refine .cont hbase_or (by rw [← hAs_split, ← hw_eq]; exact ⟨hred, tm_looseBVarsBounded hw_tm, tm_fvarsBelow hw_tm⟩) hfind_ci hne_quot
        hnot_mem hcapsC_ne hus_len hcapsC_np hpArgs_ok hiArgs_ok hctx.sort_eq hnodup hcapsC_iff
        (by rw [hc_len, hgrp_len]) (by rw [ht_len, hgrp_len])
        ⟨ZMod.val iv_c, by rw [hgrp_len]; exact hcC_lt_ak, hgrp_cC, hiArgs_eq_cIdx⟩
        hinf_grp (fun c hc => by
          rw [hhlps_pos, ← hcapsC_np]
          exact hcont_mems ctx hctx.nP_eq c (by rwa [hgrp_len] at hc))
    · intro f hf
      apply exprNoFvarIn_mkAppN (by simp [exprNoFvarIn])
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact exprNoFvarIn_of_fvarsBelow (hpArgs_ok x hx).2.1 (by have := (hforb_range f hf).1; omega)
      · exact (hiArgs_clean x hx).2 f hf
  | .axio _ | .opaq _ | .defn _ _ | .thm _ _ | .quot _ _ | .ctor _ _ _ _ _
  | .recr _ _ _ _ _ _ _ _ _ _ _ => simp [kciEnum] at hveq

private theorem subst_eq_ws_spec {S : PosShared} {ctx : ModeledPosCtx .anon} {targets : List KExpr}
    {Γ_base Γ : Nat → KExpr} {depth : Nat} {E ws_t : KExpr}
    {x_E x_ws_t x_holes_ar x_types_base x_hole_vals v_hn v_dh v_sc : SourceValue F}
    {h m_in m_sc m_eq : Heap F} {cs_sc cs_eq : List (Call F)}
    (hctx : CtxState S ctx targets Γ_base h x_types_base x_holes_ar x_hole_vals)
    (hhi_le : ctx.hi ≤ depth) (hdep_lt : depth < 144115188075855872)
    (e_in : Heap.Extends h m_in)
    (hsub_sc : ∀ cl ∈ ({ name := "KernelModeled::subst_holes_concrete", args := [x_E, v_hn, x_hole_vals, v_dh], heap := m_in } : Call F) :: cs_sc, cl ∈ S.cs_root)
    (hE : Tm S.cS₀.κ depth Γ m_in 0 E x_E)
    (hws_in : TmOExact (Core.keyOf S.cS₀.t) m_sc ws_t x_ws_t)
    (op_hn : evalBinOp .sub (.field (ctx.hi : F)) (.field (S.nP : F)) = .ok v_hn)
    (op_dh : evalBinOp .sub (.field (depth : F)) (.field (ctx.hi : F)) = .ok v_dh)
    (ev_sc : ObsFn W "KernelModeled::subst_holes_concrete"
      [x_E, v_hn, x_hole_vals, v_dh] m_in v_sc m_sc cs_sc)
    (ev_eq : ObsFn W "KernelCheck::kexpr_struct_eq" [v_sc, x_ws_t] m_sc (.field 1) m_eq cs_eq) :
    ExprEqPW (substHolesConcrete ctx.nP ctx.hi targets (depth - ctx.hi) 0 E) ws_t := by
  have hv_hn : v_hn = .field ((ctx.hi - ctx.nP : Nat) : F) := by
    rw [← hctx.nP_eq] at op_hn; exact evalBinOp_sub_nat (by simp [ModeledPosCtx.hi]) op_hn
  have hv_dh : v_dh = .field ((depth - ctx.hi : Nat) : F) := evalBinOp_sub_nat hhi_le op_dh
  subst hv_hn hv_dh
  obtain ⟨targets_ex, htex_len, hts_eq, hts_addr, hvals_rep⟩ := hctx.vals_rep
  have hhi_sub : ctx.hi - ctx.nP = ctx.totalHoles := by simp [ModeledPosCtx.hi]
  have hhi_add : ctx.hi + (depth - ctx.hi) = depth := by omega
  have hdesc : ∀ d, RomBound.HeapDescent m_in (.enum kexprEnum) x_E d → d < 2 ^ 39 := fun d hd =>
    RomBound.bounded_descent_lt S.hgood_root.bounded
      (hsub_sc _ (List.mem_cons_self ..)) (List.mem_cons_self ..) hd
  have hbd_sc : IxVM.Consistency.Bounded cs_sc :=
    bounded_sub S.hgood_root.bounded (fun cl hcl => hsub_sc cl (List.mem_cons_of_mem _ hcl))
  obtain ⟨E_conc, hE_eq, hE_tm, _⟩ :=
    subst_holes_concrete_tm_spec (nP := ctx.nP) (hi := ctx.hi) (loc := depth - ctx.hi)
      (by simp [ModeledPosCtx.hi]) (by omega) (by omega)
      (fun i hi' => hts_eq i (by omega)) S.haddrOk_κ₀ hts_addr
      (tmOExactList_mono e_in hvals_rep) (by rw [hhi_add]; exact hE)
      hdesc hbd_sc ev_sc
  exact exprEqPW_trans hE_eq (kexpr_struct_eq_tmOExact_one hE_tm hws_in ev_eq)

private theorem pos_aug_step (S : PosShared) (n : Nat)
    (ih : ∀ m < n, P_aug S m ∧ P_fields S m ∧ P_group S m ∧ P_group_go S m ∧ P_aux_ctors S m) :
    P_aug S n := by
  intro ctx targets Γ_base Γ depth forb dom ws x_dom x_ws x_holes_ar x_types x_forb x_types_base
    x_hole_vals r h h' cs hlen hext hsub hctx hhi_le hdep_lt hΓ_agree hty hty_len hsc
    hforb_range hforb_rep hdom hws_rep ev
  match Obs.«KernelModeled::check_modeled_pos_aug».obs ev with
  | .n0 m_hb cs_hb _ m_hab cs_hab _ m_eq cs_eq v_sc m_sc cs_sc v_hn v_dh
      ev_hb ev_hab hhab0 op_hn op_dh ev_sc ev_eq heq1 hr _ hc =>
    subst hr hhab0 heq1 hc
    have hbd_hb : IxVM.Consistency.Bounded cs_hb :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    have hbd_hab : IxVM.Consistency.Bounded cs_hab :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    have hno_holes := expr_has_hole_or_block_zero_spec
      (by simp [ModeledPosCtx.hi, hctx.nP_eq]) hhi_le hdep_lt hbd_hb hdom ev_hb
    have e_hb := ev_hb.heap_extends
    have e_hab := ev_hab.heap_extends
    obtain ⟨_, hno_forb⟩ := has_any_bvar_zero_spec hdep_lt (fun f hf => (hforb_range f hf).2)
      hbd_hab (hdom.mono e_hb)
      (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e_hb hforb_rep) ev_hab
    have hws_eq := subst_eq_ws_spec hctx hhi_le hdep_lt (e_hb.trans e_hab)
      (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
      (hdom.mono (e_hb.trans e_hab)) (hws_rep.mono ((e_hb.trans e_hab).trans ev_sc.heap_extends))
      op_hn op_dh ev_sc ev_eq
    refine ⟨dom, .inl rfl, .constSelf ?_ (by rwa [hctx.nP_eq]), fun _ => hno_holes, hno_forb, hws_eq⟩
    rw [hctx.names_eq]
    exact tm_exprMemberFree S.hfresh_κ₀ hdom
  | .other_n0 _ m_hb1 _ v_w m_w cs_w m_hb2 cs_hb2 _ m_hab cs_hab _ m_eq cs_eq v_sc m_sc cs_sc v_hn v_dh
      ev_hb1 _ ev_w ev_hb2 ev_hab hhab0 op_hn op_dh ev_sc ev_eq heq1 hr _ hc =>
    subst hr hhab0 heq1 hc
    have e1 := ev_hb1.heap_extends
    have hcg_w : CoreGood S.cS₀ cs_w := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨w, hw_tm, hred⟩ :=
      scoped_core_whnf (S.hrc.mono (hext.trans e1)) (hty.mono e1) hsc
        S.hef₀ S.hlf₀ hcg_w ev_w (hdom.mono e1)
    have hbd_hb2 : IxVM.Consistency.Bounded cs_hb2 :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    have hbd_hab : IxVM.Consistency.Bounded cs_hab :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    have hno_holes := expr_has_hole_or_block_zero_spec
      (by simp [ModeledPosCtx.hi, hctx.nP_eq]) hhi_le hdep_lt hbd_hb2 hw_tm ev_hb2
    have e_w := ev_w.heap_extends
    have e_hb2 := ev_hb2.heap_extends
    have e_hab := ev_hab.heap_extends
    obtain ⟨_, hno_forb⟩ := has_any_bvar_zero_spec hdep_lt (fun f hf => (hforb_range f hf).2)
      hbd_hab (hw_tm.mono e_hb2)
      (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) (e1.trans (e_w.trans e_hb2)) hforb_rep) ev_hab
    have e0hab := e1.trans (e_w.trans (e_hb2.trans e_hab))
    have hws_eq := subst_eq_ws_spec hctx hhi_le hdep_lt e0hab
      (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
      (hw_tm.mono (e_hb2.trans e_hab)) (hws_rep.mono (e0hab.trans ev_sc.heap_extends))
      op_hn op_dh ev_sc ev_eq
    refine ⟨w, .inl rfl, .const ⟨hred, tm_looseBVarsBounded hw_tm, tm_fvarsBelow hw_tm⟩ ?_ (by rwa [hctx.nP_eq]), fun _ => hno_holes, hno_forb, hws_eq⟩
    rw [hctx.names_eq]
    exact tm_exprMemberFree S.hfresh_κ₀ hw_tm
  | .other_other_Forall _ m_hb1 _ v_w m_w cs_w _ m_hb2 _ x_idom x_ibody x_w_bl v_cl m_cl cs_cl
      x_ws_dom x_ws_body x_ws_bl _ m_pw cs_pw _ m_eq cs_eq v_sc m_sc cs_sc v_hn v_dh cs_rec v_dep' m_ty
      ev_hb1 _ ev_w ev_hb2 _ ld_w ev_cl hcl1 ld_ws ev_pw hpw1 op_hn op_dh ev_sc ev_eq heq1 op_dep hm_ty ev_rec hc =>
    subst hc hcl1 hpw1 heq1 hm_ty
    have e1 := ev_hb1.heap_extends
    have hcg_w : CoreGood S.cS₀ cs_w := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨w, hw_tm, hred⟩ :=
      scoped_core_whnf (S.hrc.mono (hext.trans e1)) (hty.mono e1) hsc
        S.hef₀ S.hlf₀ hcg_w ev_w (hdom.mono e1)
    have e_w := ev_w.heap_extends
    have e_hb2 := ev_hb2.heap_extends
    have e_cl := ev_cl.heap_extends
    have e_pw := ev_pw.heap_extends
    have e_sc := ev_sc.heap_extends
    have e_eq := ev_eq.heap_extends
    have e0hb2 := e1.trans (e_w.trans e_hb2)
    have e0pw := e0hb2.trans (e_cl.trans e_pw)
    have e0eq := e0pw.trans (e_sc.trans e_eq)
    have e_ty : Heap.Extends m_eq (m_eq ++ [.construct kexprListEnum "Cons" [x_idom, x_types]]) := Heap.Extends.snoc _ _
    have e0ty := e0eq.trans e_ty
    obtain ⟨idom, ibody, ℓ, hw_eq, hidom_tm, hibody_tm, hℓ_w⟩ := (hw_tm.mono e_hb2).forallE_of_load ld_w
    subst hw_eq
    obtain ⟨ws_dom, ws_body, ℓ_ws, rfl, hws_dom, hws_body, hℓ_ws⟩ :=
      TmOExact.forallE_of_load (hws_rep.mono (e0hb2.trans e_cl)) ld_ws
    have hpw_eq : ℓ.zeronessOf = ℓ_ws.zeronessOf :=
      pw_eq_one (repKLevel_heapMono₂ e_cl hℓ_w) hℓ_ws ev_pw
    have hidom_ws := subst_eq_ws_spec hctx hhi_le hdep_lt e0pw
      (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
      (hidom_tm.mono (e_cl.trans e_pw)) (hws_dom.mono (e_pw.trans e_sc))
      op_hn op_dh ev_sc ev_eq
    have hbd_cl : IxVM.Consistency.Bounded cs_cl :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨hidom_nh, hidom_forb⟩ := expr_clean_for_pos_one_spec
      (by simp [ModeledPosCtx.hi, hctx.nP_eq]) hhi_le hdep_lt
      (fun f hf => (hforb_range f hf).2) hbd_cl hidom_tm
      (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e0hb2 hforb_rep) ev_cl
    have hvdep' : v_dep' = .field ((depth + 1 : Nat) : F) := evalBinOp_add_nat depth 1 op_dep
    subst hvdep'
    obtain ⟨_, hty_next, hsc_next⟩ := push_binder_types
      (hidom_tm.mono (e_cl.trans (e_pw.trans (e_sc.trans e_eq)))) (hty.mono e0eq) hsc
    have hty_len_next : RepList kexprListEnum (fun _ _ _ => True)
        (m_eq ++ [.construct kexprListEnum "Cons" [x_idom, x_types]])
        (List.replicate (depth + 1 - S.d₀) ()) (.ptr (.enum kexprListEnum) m_eq.length) := by
      have hsub_d : depth + 1 - S.d₀ = (depth - S.d₀) + 1 := by
        have := S.hd₀_le; simp [ModeledPosCtx.hi, hctx.nP_eq] at hhi_le; omega
      rw [hsub_d, List.replicate_succ]
      have hcell : (m_eq ++ [.construct kexprListEnum "Cons" [x_idom, x_types]])[m_eq.length]? =
          some (.construct kexprListEnum "Cons" [x_idom, x_types]) := by simp [kexprListEnum]
      exact .cons hcell trivial (typesLen_mono e0ty hty_len)
    have hdep1_lt : depth + 1 < 144115188075855872 :=
      depth_lt_of_typesLen (d := depth + 1) (d₀ := S.d₀) (cl := {
          name := "KernelModeled::check_modeled_pos_aug",
          args := [S.x_rc, x_ibody, x_ws_body, S.x_block, S.x_blocks, S.x_derived,
            .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
            .field (ctx.hi : F), x_holes_ar, .field ((depth + 1 : Nat) : F),
            .ptr (.enum kexprListEnum) m_eq.length, x_forb, S.x_lvl0,
            x_types_base, S.x_types_root, S.x_root_ars, x_hole_vals, S.x_root_vals],
          heap := m_eq ++ [.construct kexprListEnum "Cons" [x_idom, x_types]] })
        S.hgood_root.bounded
        (by have := S.hd₀_le; simp [ModeledPosCtx.hi, hctx.nP_eq] at hhi_le; omega)
        (by have := S.hd₀_le; have := S.hnP_lt; omega)
        (Heap.Extends.refl _) (hsub _ (by simp [kexprListEnum])) (by simp) rfl hty_len_next
    have hibody_open : Tm S.cS₀.κ (depth + 1) (Ghost.extend Γ depth idom)
        (m_eq ++ [.construct kexprListEnum "Cons" [x_idom, x_types]]) 0
        (ibody.instantiate1 (.fvar depth idom)) x_ibody :=
      (hibody_tm.mono (e_cl.trans (e_pw.trans (e_sc.trans (e_eq.trans e_ty))))).open_body
        (Γ' := Ghost.extend Γ depth idom) (by simp [Ghost.extend_at])
        (fun i hi => by rw [Ghost.extend_below _ _ _ i hi])
    have hlen_rec : cs_rec.length < n := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    obtain ⟨bodyNf, hr_bit, hbody_field, hbody_no0, hbody_forb, hbody_ws⟩ :=
      (ih cs_rec.length hlen_rec).1 (Nat.le_refl _) (hext.trans e0ty)
        (fun cl hcl => hsub cl (by simp [hcl])) (hctx.mono e0ty) (by omega) hdep1_lt
        (fun i hi => by rw [Ghost.extend_below _ _ _ i (by omega)]; exact hΓ_agree i hi)
        hty_next hty_len_next hsc_next
        (fun f hf => ⟨(hforb_range f hf).1, by have := (hforb_range f hf).2; omega⟩)
        (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e0ty hforb_rep)
        hibody_open (hws_body.mono (e_pw.trans (e_sc.trans (e_eq.trans e_ty)))) ev_rec
    refine ⟨.forallE idom (bodyNf.abstract1 depth) (bmeta ℓ), hr_bit,
      .pi ⟨hred, tm_looseBVarsBounded hw_tm, tm_fvarsBelow hw_tm⟩ (by rw [hctx.names_eq]; exact tm_exprMemberFree S.hfresh_κ₀ hidom_tm)
        (by rwa [hctx.nP_eq]) hbody_field, ?_, ?_, ?_⟩
    · intro hr0
      simp only [exprNoFvarIn, hidom_nh, Bool.true_and]
      exact exprNoFvarIn_abstract1 depth bodyNf 0 (hbody_no0 hr0)
    · intro f hf
      simp only [exprNoFvarIn, hidom_forb f hf, Bool.true_and]
      exact exprNoFvarIn_abstract1 depth bodyNf 0 (hbody_forb f hf)
    · refine ⟨hidom_ws, ?_, fun _ => by simp [bmeta, hpw_eq]⟩
      have hdepth_eq : ctx.hi + (depth - ctx.hi) = depth := by omega
      have hloc1 : (depth - ctx.hi) + 1 = (depth + 1) - ctx.hi := by omega
      have hsub_abs := substHolesConcrete_abstract1 (nP := ctx.nP) (hi := ctx.hi)
        (by unfold ModeledPosCtx.hi; omega) targets (depth - ctx.hi) bodyNf 0
      rw [hdepth_eq, hloc1] at hsub_abs
      rw [hsub_abs]
      exact hbody_ws
  | .other_other_other_BVar _ m_hb1 _ v_w m_w cs_w _ m_hb2 _ _ _ m_eq cs_eq v_sc m_sc cs_sc v_hn v_dh m_cs cs_cs
      x_head x_args x_idx v_lt1 m_lt1 _ v_sub1 v_lt2 m_lt2 _ v_sub2 v_ar m_lk _ v_sub3 y_sub3
      v_len m_len _ v_cl _ cs_cl
      ev_hb1 _ ev_w ev_hb2 _ _ _ op_hn op_dh ev_sc ev_eq heq1 ev_cs ld_h op_sub1 ev_lt1 hlt1_0
      op_sub2 ev_lt2 hlt2_1 op_sub3 op_sub4 ev_lk ev_len hlen_eq ev_cl hcl1 hr _ hc =>
    subst hc hr heq1 hlt1_0 hlt2_1 hlen_eq hcl1
    have e1 := ev_hb1.heap_extends
    have hcg_w : CoreGood S.cS₀ cs_w := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨w, hw_tm, hred⟩ :=
      scoped_core_whnf (S.hrc.mono (hext.trans e1)) (hty.mono e1) hsc
        S.hef₀ S.hlf₀ hcg_w ev_w (hdom.mono e1)
    have e_w := ev_w.heap_extends
    have e_hb2 := ev_hb2.heap_extends
    have e_sc := ev_sc.heap_extends
    have e_eq := ev_eq.heap_extends
    have e_cs := ev_cs.heap_extends
    have e_lt1 := ev_lt1.heap_extends
    have e_lt2 := ev_lt2.heap_extends
    have e0hb2 := e1.trans (e_w.trans e_hb2)
    have e0eq := e0hb2.trans (e_sc.trans e_eq)
    have hw_ws := subst_eq_ws_spec hctx hhi_le hdep_lt e0hb2
      (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
      (hw_tm.mono e_hb2) (hws_rep.mono (e0hb2.trans e_sc)) op_hn op_dh ev_sc ev_eq
    have hbd_cs : IxVM.Consistency.Bounded cs_cs :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨H, As, hH, hAs, hw_eq⟩ := collect_spine_tm hbd_cs (hw_tm.mono (e_hb2.trans (e_sc.trans e_eq))) ev_cs
    obtain ⟨iv, hiv_eq, hiv_lt, hH_cases⟩ := hH.bvar_of_load ld_h
    subst hiv_eq
    have hv_sub1 : v_sub1 = .field ((depth - ctx.hi : Nat) : F) := evalBinOp_sub_nat hhi_le op_sub1
    have hv_sub2 : v_sub2 = .field ((depth - S.nP : Nat) : F) :=
      evalBinOp_sub_nat (by simp [ModeledPosCtx.hi, hctx.nP_eq] at hhi_le; omega) op_sub2
    have hy_sub3 : y_sub3 = .field ((depth - ctx.hi : Nat) : F) := evalBinOp_sub_nat hhi_le op_sub3
    subst hv_sub1 hv_sub2 hy_sub3
    obtain ⟨a1, b1, ha1, hb1, _, _, hlt1_res, _⟩ := Lib.less_than_fields_spec ev_lt1
    rcases Value.field.inj ha1 with rfl; rcases Value.field.inj hb1 with rfl
    obtain ⟨a2, b2, ha2, hb2, _, _, hlt2_res, _⟩ := Lib.less_than_fields_spec ev_lt2
    rcases Value.field.inj ha2 with rfl; rcases Value.field.inj hb2 with rfl
    have hval_sub1 : ZMod.val ((depth - ctx.hi : Nat) : F) = depth - ctx.hi :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : depth - ctx.hi < 144115188075855872) (by decide))
    have hval_sub2 : ZMod.val ((depth - S.nP : Nat) : F) = depth - S.nP :=
      ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : depth - S.nP < 144115188075855872) (by decide))
    have hge_lo : depth - ctx.hi ≤ ZMod.val iv := by
      rw [hval_sub1] at hlt1_res
      by_contra hlt; push Not at hlt
      simp only [hlt, ↓reduceIte] at hlt1_res
      exact absurd (Value.field.inj hlt1_res) zero_ne_one
    have hlt_hi : ZMod.val iv < depth - S.nP := by
      rw [hval_sub2] at hlt2_res
      by_contra hge; push Not at hge
      have hnot : ¬ ZMod.val iv < depth - S.nP := by omega
      simp only [hnot, ↓reduceIte] at hlt2_res
      exact absurd (Value.field.inj hlt2_res) one_ne_zero
    have hhi_def : ctx.hi = S.nP + ctx.totalHoles := by simp [ModeledPosCtx.hi, hctx.nP_eq]
    let m : Nat := (depth - 1 - ZMod.val iv) - S.nP
    have hm_lt : m < ctx.totalHoles := by omega
    have hH_fvar : H = .fvar (ctx.nP + m) (Γ (ctx.nP + m)) := by
      rcases hH_cases with ⟨h0, _⟩ | ⟨_, _, hfv⟩
      · omega
      · have hidx : fvIdx depth 0 (ZMod.val iv) = S.nP + m := by unfold fvIdx; omega
        rw [hfv, hctx.nP_eq, hidx]
    have hv_sub3 : v_sub3 = .field ((ctx.totalHoles - 1 - m : Nat) : F) := by
      have hi_cast : (.field iv : SourceValue F) = .field ((ZMod.val iv : Nat) : F) := by
        simp [ZMod.natCast_zmod_val]
      rw [hi_cast] at op_sub4
      have h0 := evalBinOp_sub_nat hge_lo op_sub4
      have hidx_eq : ZMod.val iv - (depth - ctx.hi) = ctx.totalHoles - 1 - m := by omega
      rwa [hidx_eq] at h0
    subst hv_sub3
    obtain ⟨holes_ar, hlen_ha, hget_ha, hrep_ha⟩ := hctx.ars_rep
    have e0lt2 := e0eq.trans (e_cs.trans (e_lt1.trans e_lt2))
    obtain ⟨⟨ar_val, har_get, har_eq⟩, hm_lk⟩ := fieldList_lookup_spec
      (Nat.lt_trans (by omega : ctx.totalHoles - 1 - m < 144115188075855872) (by decide))
      ev_lk (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e0lt2 hrep_ha)
    rcases hm_lk.symm with rfl
    rw [hget_ha m hm_lt] at har_get; injection har_get with har_val_eq; subst har_val_eq
    have hAs_lt2 := repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) (e_lt1.trans e_lt2) hAs
    obtain ⟨hAs_len_f, hm_len⟩ := kexprList_length_spec ev_len hAs_lt2
    rcases hm_len.symm with rfl
    have hAs_lt39 : As.length < 2 ^ 39 :=
      RomBound.bounded_length_lt S.hgood_root.bounded
        (c := { name := Obs.Names.«Lists::length<&KernelTypes::KExprNode>», args := [x_args], heap := m_lt2 })
        (hsub _ (by simp)) (List.mem_cons_self ..) hAs_lt2
    have hAs_len : As.length = ctx.holeAr m :=
      nat_eq_of_field_eq_bounded (by omega) (by have := hctx.holeAr_lt m hm_lt; omega) (hAs_len_f.symm.trans har_eq)
    have hbd_cl : IxVM.Consistency.Bounded cs_cl :=
      bounded_sub S.hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
    have hAs_clean := args_all_clean_one_spec
      (by simp [ModeledPosCtx.hi, hctx.nP_eq]) hhi_le hdep_lt
      (fun f hf => (hforb_range f hf).2) hbd_cl hAs_lt2
      (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e0lt2 hforb_rep) ev_cl
    refine ⟨Expr.mkAppN (.fvar (ctx.nP + m) (Γ (ctx.nP + m))) As, .inr rfl, ?_,
      fun h10 => absurd (Value.field.inj h10) one_ne_zero, ?_, by rw [← hH_fvar, ← hw_eq]; exact hw_ws⟩
    · refine .hole (by rw [← hH_fvar, ← hw_eq]; exact ⟨hred, tm_looseBVarsBounded hw_tm, tm_fvarsBelow hw_tm⟩) hm_lt hAs_len ?_
      intro a ha
      obtain ⟨_, htm_a⟩ := repList_mem hAs_lt2 ha
      refine ⟨by rw [hctx.names_eq]; exact tm_exprMemberFree S.hfresh_κ₀ htm_a, ?_⟩
      rw [hctx.nP_eq]; exact (hAs_clean a ha).1
    · intro f hf
      apply exprNoFvarIn_mkAppN
      · have hflt : ctx.nP + m < f := by have := (hforb_range f hf).1; rw [hctx.nP_eq]; omega
        simp [exprNoFvarIn, hflt]
      · exact fun a ha => (hAs_clean a ha).2 f hf
  | .other_other_other_Const_Induct_n0 _ m_hb1 _ v_w m_w cs_w _ m_hb2 _ _ _ m_eq cs_eq v_sc m_sc cs_sc v_hn v_dh
      m_cs cs_cs x_head x_args x_caddr x_us m_ci p_ci cs_ci x_cnl w_cty x_cnp x_cni w_cnc x_cuns
      x_cblk w_cidx v_aeq m_aeq cs_aeq v_lus m_lus cs_lus v_largs v_sum m_largs cs_largs
      v_take m_take cs_take v_drop m_drop cs_drop v_cl m_cl cs_cl _ m_pok _ m_hbr _ _ _
      v_low m_low cs_low v_s3 v_shl m_shl cs_shl v_shl_nh _ m_aei _ v_cg m_cg cs_cg
      ev_hb1 _ ev_w ev_hb2 _ _ _ op_hn op_dh ev_sc ev_eq heq1 ev_cs ld_h ev_ci ld_ci ev_aeq _ _
      ev_lus hv_lus ev_largs op_sum hv_largs ev_take ev_drop ev_cl hv_cl ev_pok _ _ _ ev_hbr
      op_low ev_low op_shl_nh ev_shl ev_aei _ ev_cg hr _ hc =>
    subst hc hr heq1
    have e1 := ev_hb1.heap_extends
    have hcg_w : CoreGood S.cS₀ cs_w := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨w, hw_tm, hred⟩ :=
      scoped_core_whnf (S.hrc.mono (hext.trans e1)) (hty.mono e1) hsc
        S.hef₀ S.hlf₀ hcg_w ev_w (hdom.mono e1)
    have e0hb2 := e1.trans (ev_w.heap_extends.trans ev_hb2.heap_extends)
    have e0eq := e0hb2.trans (ev_sc.heap_extends.trans ev_eq.heap_extends)
    have hw_ws := subst_eq_ws_spec hctx hhi_le hdep_lt e0hb2
      (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
      (hw_tm.mono ev_hb2.heap_extends) (hws_rep.mono (e0hb2.trans ev_sc.heap_extends)) op_hn op_dh ev_sc ev_eq
    have e_cl_low := ev_pok.heap_extends.trans ev_hbr.heap_extends
    have e_eq_drop := ev_cs.heap_extends.trans (ev_ci.heap_extends.trans (ev_aeq.heap_extends.trans
      (ev_lus.heap_extends.trans (ev_largs.heap_extends.trans (ev_take.heap_extends.trans ev_drop.heap_extends)))))
    have e_eq_low := e_eq_drop.trans (ev_cl.heap_extends.trans (e_cl_low.trans ev_low.heap_extends))
    have hroot_hi : ctx.resetCont.hi = S.nP + S.memberNames.length := by
      rw [hctx.resetCont_eq]; simp [PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k]
    have hroot_le_depth : S.nP + S.memberNames.length ≤ depth := by
      have : S.nP + S.memberNames.length ≤ ctx.hi := by
        simp [ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k, hctx.nP_eq, hctx.names_eq]
      omega
    have hvs3 : v_s3 = .field ((depth - ctx.resetCont.hi : Nat) : F) := by
      rw [hroot_hi]; exact evalBinOp_sub_nat hroot_le_depth op_low
    subst hvs3
    have hcg_lt : cs_cg.length < n := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have e0cs := e0eq.trans ev_cs.heap_extends
    have hctxBase_rc : CtxState S ctx.resetCont S.rootTargets S.Γ_root m_low S.x_types_root S.x_root_ars S.x_root_vals := by
      rw [hctx.resetCont_eq]
      exact CtxState.root S (hext.trans (e0eq.trans e_eq_low))
    have ev_cg' : ObsFn W "KernelModeled::check_cont_group"
        [S.x_rc, S.x_block, S.x_blocks, x_cblk, v_low, v_shl, x_us, S.x_derived,
          .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
          .field (ctx.resetCont.hi : F), S.x_root_ars, S.x_types_root, S.x_root_vals,
          S.x_lvl0, S.x_types_root, S.x_root_ars, S.x_root_vals] m_aei v_cg m_cg cs_cg := by
      rwa [hroot_hi]
    obtain ⟨domNf, hdomNf_eq, hfield, hdom_forb⟩ :=
      pos_aug_cont_common (fun m hm => (ih m hm).2.2.1) (.inr ⟨rfl, rfl⟩) hcg_lt
        (hext.trans e0cs) e_cl_low ev_aei.heap_extends
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
        (hsub _ (by simp)) (hsub _ (by simp))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (hctx.mono e0cs) hctxBase_rc hhi_le hdep_lt hΓ_agree
        (fun i hi => by
          have hi_lt : i < S.nP + S.memberNames.length := by rwa [hroot_hi] at hi
          have hi_ctx : i < ctx.hi := by
            have : S.nP + S.memberNames.length ≤ ctx.hi := by
              simp [ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k, hctx.nP_eq, hctx.names_eq]
            omega
          exact (hΓ_agree i hi_ctx).trans (hctx.agree_root i hi_lt))
        hforb_range (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) (e0eq.trans e_eq_drop) hforb_rep)
        hred (hw_tm.mono (ev_hb2.heap_extends.trans (ev_sc.heap_extends.trans ev_eq.heap_extends)))
        ev_cs ld_h ev_ci ld_ci ev_aeq ev_lus hv_lus ev_largs op_sum hv_largs ev_take ev_drop
        ev_cl hv_cl ev_low (by rwa [hroot_hi]) ev_shl ev_cg'
    exact ⟨domNf, .inr rfl, hfield, fun h10 => absurd (Value.field.inj h10) one_ne_zero, hdom_forb,
      hdomNf_eq ▸ hw_ws⟩
  | .other_other_other_Const_Induct_other _ m_hb1 _ v_w m_w cs_w _ m_hb2 _ _ _ m_eq cs_eq v_sc m_sc cs_sc v_hn v_dh
      m_cs cs_cs x_head x_args x_caddr x_us m_ci p_ci cs_ci x_cnl w_cty x_cnp x_cni w_cnc x_cuns
      x_cblk w_cidx v_aeq m_aeq cs_aeq v_lus m_lus cs_lus v_largs v_sum m_largs cs_largs
      v_take m_take cs_take v_drop m_drop cs_drop v_cl m_cl cs_cl _ m_pok _ _ m_hbr _ _ _
      v_low m_low cs_low v_s3 v_shl m_shl cs_shl v_shl_nh _ m_aei _ v_cg m_cg cs_cg
      ev_hb1 _ ev_w ev_hb2 _ _ _ op_hn op_dh ev_sc ev_eq heq1 ev_cs ld_h ev_ci ld_ci ev_aeq _ _
      ev_lus hv_lus ev_largs op_sum hv_largs ev_take ev_drop ev_cl hv_cl ev_pok _ _ _ ev_hbr _
      op_low ev_low op_shl_nh ev_shl ev_aei _ ev_cg hr _ hc =>
    subst hc hr heq1
    have e1 := ev_hb1.heap_extends
    have hcg_w : CoreGood S.cS₀ cs_w := S.hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
    obtain ⟨w, hw_tm, hred⟩ :=
      scoped_core_whnf (S.hrc.mono (hext.trans e1)) (hty.mono e1) hsc
        S.hef₀ S.hlf₀ hcg_w ev_w (hdom.mono e1)
    have e0hb2 := e1.trans (ev_w.heap_extends.trans ev_hb2.heap_extends)
    have e0eq := e0hb2.trans (ev_sc.heap_extends.trans ev_eq.heap_extends)
    have hw_ws := subst_eq_ws_spec hctx hhi_le hdep_lt e0hb2
      (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
      (hw_tm.mono ev_hb2.heap_extends) (hws_rep.mono (e0hb2.trans ev_sc.heap_extends)) op_hn op_dh ev_sc ev_eq
    have e_cl_low := ev_pok.heap_extends.trans ev_hbr.heap_extends
    have e_eq_drop := ev_cs.heap_extends.trans (ev_ci.heap_extends.trans (ev_aeq.heap_extends.trans
      (ev_lus.heap_extends.trans (ev_largs.heap_extends.trans (ev_take.heap_extends.trans ev_drop.heap_extends)))))
    have e_eq_low := e_eq_drop.trans (ev_cl.heap_extends.trans (e_cl_low.trans ev_low.heap_extends))
    have hvs3 : v_s3 = .field ((depth - ctx.hi : Nat) : F) := evalBinOp_sub_nat hhi_le op_low
    subst hvs3
    have hcg_lt : cs_cg.length < n := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have e0cs := e0eq.trans ev_cs.heap_extends
    obtain ⟨domNf, hdomNf_eq, hfield, hdom_forb⟩ :=
      pos_aug_cont_common (fun m hm => (ih m hm).2.2.1) (.inl ⟨rfl, rfl⟩) hcg_lt
        (hext.trans e0cs) e_cl_low ev_aei.heap_extends
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by rcases List.mem_cons.mp hcl with rfl | hcl <;> simp [hcl]))
        (hsub _ (by simp)) (hsub _ (by simp))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (fun cl hcl => hsub cl (by simp [hcl]))
        (hctx.mono e0cs) (hctx.mono (e0eq.trans e_eq_low)) hhi_le hdep_lt hΓ_agree hΓ_agree
        hforb_range (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) (e0eq.trans e_eq_drop) hforb_rep)
        hred (hw_tm.mono (ev_hb2.heap_extends.trans (ev_sc.heap_extends.trans ev_eq.heap_extends)))
        ev_cs ld_h ev_ci ld_ci ev_aeq ev_lus hv_lus ev_largs op_sum hv_largs ev_take ev_drop
        ev_cl hv_cl ev_low op_shl_nh ev_shl ev_cg
    exact ⟨domNf, .inr rfl, hfield, fun h10 => absurd (Value.field.inj h10) one_ne_zero, hdom_forb,
      hdomNf_eq ▸ hw_ws⟩
  | .other_other_other_Const_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h01 _ _ _ =>
    exact absurd (Value.field.inj h01) zero_ne_one
  | .other_other_other_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ h01 _ _ _ =>
    exact absurd (Value.field.inj h01) zero_ne_one

/-- Closed 5-way mutual strong induction over `cs.length`. -/
private theorem pos_mutual_all (S : PosShared) (n : Nat) :
    P_aug S n ∧ P_fields S n ∧ P_group S n ∧ P_group_go S n ∧ P_aux_ctors S n :=
  Nat.strongRecOn n fun k ih =>
    ⟨pos_aug_step S k ih, pos_fields_step S k ih, pos_group_step S k ih,
     pos_group_go_step S k ih, pos_aux_ctors_step S k ih⟩


/-! ## Section 6: Pass 3 (`peers_check_pos`, `check_modeled_ctor_pos`) and Pass 4 (`check_aux_members`) -/

private theorem level_subst_param_self_go :
    ∀ (lps : List LevelParam) (n : LevelParam),
      Ix.Kernel.Level.subst.go lps (lps.map .param) n = .param n
  | [], _ => rfl
  | k :: ks, n => by
    simp only [List.map_cons, Ix.Kernel.Level.subst.go]
    by_cases h : k = n
    · subst h; simp
    · simp [h, level_subst_param_self_go ks n]

private theorem level_subst_param_self (lps : List LevelParam) :
    ∀ (l : KLevel), l.subst lps (lps.map .param) = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (level_subst_param_self lps l)
  | .max l r => congrArg₂ Level.max (level_subst_param_self lps l) (level_subst_param_self lps r)
  | .imax l r => congrArg₂ Level.imax (level_subst_param_self lps l) (level_subst_param_self lps r)
  | .param n => level_subst_param_self_go lps n

private theorem expr_instLevelParams_self (lps : List LevelParam) :
    ∀ (e : KExpr), e.instantiateLevelParams lps (lps.map .param) = e
  | .bvar _ | .lit _ => rfl
  | .fvar i ty => congrArg (Expr.fvar i) (expr_instLevelParams_self lps ty)
  | .sort l => congrArg Expr.sort (level_subst_param_self lps l)
  | .const c ls => congrArg (Expr.const c) (by
      induction ls with
      | nil => rfl
      | cons l rest ih => simp [level_subst_param_self lps l, ih])
  | .app f a => congrArg₂ Expr.app (expr_instLevelParams_self lps f) (expr_instLevelParams_self lps a)
  | .lam t b mb => by
      cases mb; simp [Expr.instantiateLevelParams, expr_instLevelParams_self, Ix.Kernel.Level.substPW_self]
  | .forallE t b mb => by
      cases mb; simp [Expr.instantiateLevelParams, expr_instLevelParams_self, Ix.Kernel.Level.substPW_self]
  | .letE t v b mb => by
      cases mb; simp [Expr.instantiateLevelParams, expr_instLevelParams_self, Ix.Kernel.Level.substPW_self]
  | .proj s i e => congrArg (Expr.proj s i) (expr_instLevelParams_self lps e)

private theorem openPisAtFvars_fvar_shape :
    ∀ (n d : Nat) {e : KExpr} {fvs : List KExpr} {rest : KExpr},
      openPisAtFvars n e d = some (fvs, rest) →
      fvs.length = n ∧ ∀ j < n, ∃ ty, fvs[j]? = some (.fvar (d + j) ty)
  | 0, _, _, fvs, _, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    exact ⟨by simp [hop.1], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, d, e, fvs, rest, hop => by
    cases e with
    | forallE dom body _ =>
      simp only [openPisAtFvars] at hop
      cases hrec : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
      | none => simp [hrec] at hop
      | some pr =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨hfvs, _⟩
        subst hfvs
        obtain ⟨hlen, hget⟩ := openPisAtFvars_fvar_shape n (d + 1) hrec
        refine ⟨by simp [hlen], fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨dom, by simp⟩
        | succ j' =>
          obtain ⟨ty, hty⟩ := hget j' (by omega)
          exact ⟨ty, by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hty⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [openPisAtFvars] at hop

/-- Every `ModeledPosTeleD` telescope opens cleanly via `openPisAtFvars nF` at `base + j`. -/
theorem ModeledPosTeleD.openPisAtFvars_exists {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md}
    {rootTargets targets : List (Expr md)}
    {ctx : ModeledPosCtx md} {base nF j m : Nat} {e : Expr md}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : ModeledPosTeleD J WsGoal env rootTargets ctx targets base nF j e ords nfs m resArgs) :
    ∃ fvs rest, openPisAtFvars nF e (base + j) = some (fvs, rest) ∧ fvs.length = nF :=
  match h with
  | .nil _ _ _ => ⟨[], _, rfl, rfl⟩
  | @ModeledPosTeleD.cons _ _ _ _ _ _ _ base _ j _ dom _ _ _ _ _ _ _ _ _ _ _ hrest => by
    obtain ⟨fvs, rest, hop, hlen⟩ := hrest.openPisAtFvars_exists
    have hadd : base + j + 1 = base + (j + 1) := by omega
    refine ⟨.fvar (base + j) dom :: fvs, rest, ?_, by simp [hlen]⟩
    simp only [openPisAtFvars, hadd, hop]

private theorem root_hget_ind {cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {nl nP : Nat} {memberNIdxs memberNCtors : List Nat} {cs_root : List (Call F)}
    (htR_wf : cR.t.wf = true)
    (hb₀ : ixAddr b₀ = B)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames nl nP memberNIdxs memberNCtors)
    (hgoodR : Good cR.toCtx cs_root)
    (hscopeR : RawRecordCoverage cR cs_root) :
    ∀ (ca ptr : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F))
      (a : Bytes.Address) (nl' ty np ni nc u blk iidx : SourceValue F),
      (∀ cl ∈ ({ name := "Ingress::get_ci", args := [ca], heap := m1 } : Call F) :: cs1, cl ∈ cs_root) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (cS₁.κ (ixAddr a)) →
      ObsFn W "Ingress::get_ci" [ca] m1 ptr m2 cs1 →
      loadValue m2 ptr = .ok (.construct kciEnum "Induct" [nl', ty, np, ni, nc, u, blk, iidx]) →
      ∃ (b : Bytes.Address) (i : F),
        Bytes.RepAddressRef addrTy m2 b blk ∧
        iidx = .field i ∧
        (ixAddr b = ixAddr b₀ →
          ixAddr a = iprjAddr (ixAddr b₀) (ZMod.val i) ∧
          ZMod.val i < memberNames.length ∧ ZMod.val i < 72057594037927936) := by
  intro ca ptr m1 m2 cs1 a nl' ty np ni nc u blk iidx hsub ha _ ev_ci ld
  have hall : cR.allowedTop "Ingress::get_ci" [ca] m1 := hscopeR _ _ (hsub _ (List.mem_cons_self ..))
  have hgood1 : Good cR.toCtx cs1 := hgoodR.sub (fun cl hcl => hsub cl (List.mem_cons_of_mem _ hcl))
  obtain ⟨_, _, _, _, b, i, _, hb, rfl, _, _, _, _⟩ :=
    hraw.inductiveRead ca ptr m1 m2 cs1 a _ _ _ _ _ _ _ _ ev_ci hall hgood1 ha ld
  refine ⟨b, i, hb, rfl, fun hbeq => ?_⟩
  obtain ⟨mIdx, T, hm_lt, hm_get, hidx_eq, hκ_a⟩ :=
    hpeer.peer_only_member ev_ci hall hgood1 ha ld hb (hbeq.trans hb₀)
  have hi_eq : i = (mIdx : F) := Value.field.inj hidx_eq
  have hi_val : ZMod.val i = mIdx := by
    rw [hi_eq]
    exact ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : mIdx < 72057594037927936) (by decide))
  have hT_eq : T = cR.κ (iprjAddr B mIdx) := by
    have h0 := hpeer.member_key mIdx hm_lt
    rw [hm_get] at h0; exact Option.some.inj h0
  have hkey_eq : keyOf cR.t (ixAddr a) = keyOf cR.t (iprjAddr B mIdx) := by
    rw [← ScopedCtx.κ_eq cR, hκ_a, hT_eq]
  have ha_eq : ixAddr a = iprjAddr B mIdx := Core.keyOf_inj htR_wf hkey_eq
  refine ⟨by rw [ha_eq, ← hb₀, hi_val], by omega, by omega⟩

private theorem root_hconst_transfer {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {nl nP : Nat} {memberNIdxs memberNCtors : List Nat}
    {xblocks : SourceValue F} {h₀ : Heap F} {cs_root : List (Call F)}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    (hb₀ : ixAddr b₀ = B)
    (hpeer : BlockPeerReads cR B memberNames nl nP memberNIdxs memberNCtors)
    (hraw : RawRecordFacts cR)
    (hgoodR : Good cR.toCtx cs_root)
    (hscopeR : RawRecordCoverage cR cs_root)
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hblocks₀ : RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] xblocks) :
    ∀ (a : Bytes.Address) (ca xlvls xnode : SourceValue F) (m1 m2 : Heap F) (cs1 : List (Call F)),
      Heap.Extends h₀ m1 →
      (∀ cl ∈ cs1, cl ∈ cs_root) →
      loadValue m1 xnode = .ok (.construct kexprEnum "Const" [ca, xlvls]) →
      Bytes.RepAddressRef addrTy m1 a ca →
      Resolved (cS₁.κ (ixAddr a)) →
      ObsFn W "KernelCheck::expr_mentions_block" [xnode, xblocks] m1 (.field 0) m2 cs1 →
      memberNames.contains (cS₁.κ (ixAddr a)) = false ∧
      cS₀.κ (ixAddr a) = cS₁.κ (ixAddr a) ∧ Resolved (cS₀.κ (ixAddr a)) := by
  intro a ca xlvls xnode m1 m2 cs1 hext hsub ld ha hres₁ ev_mb
  match Obs.«KernelCheck::expr_mentions_block».obs ev_mb with
  | .Const ca' _ cs_p ld' ev_peer hc =>
    subst hc
    rw [ld] at ld'; injection ld' with h1; injection h1 with _ _ h1; injection h1 with hca _; subst hca
    have hblocks1 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) hext hblocks₀
    have hgood_p : Good cR.toCtx cs_p := hgoodR.sub (fun cl hcl => hsub cl (by simp [hcl]))
    have hscope_p : RawRecordCoverage cR cs_p := hscopeR.sub (fun cl hcl => hsub cl (by simp [hcl]))
    rcases caddr_is_peer_block_spec hb₀ hpeer hraw hgood_p hscope_p ha hblocks1 ev_peer with
      ⟨h01, _⟩ | ⟨_, hnot_cR⟩
    · exact absurd (Value.field.inj h01) zero_ne_one
    · have hκ₁_eq : cS₁.κ (ixAddr a) = cR.κ (ixAddr a) := by
        rcases cS₁.key_spec (ixAddr a) with hk | hu
        · change cS₁.key (ixAddr a) = cR.κ (ixAddr a)
          rw [hk, ScopedCtx.κ_eq cR, ht₁, htR]
        · exact absurd hu hres₁.ne
      have hnot_m : memberNames.contains (cS₁.κ (ixAddr a)) = false := by
        rwa [hκ₁_eq]
      have hκ₀_eq : cS₀.κ (ixAddr a) = cS₁.κ (ixAddr a) :=
        hκ_off_mems (ixAddr a) (not_isProjMarker_of_size (ixAddr_size a)) hres₁.ne hnot_m
      exact ⟨hnot_m, hκ₀_eq, ⟨by rw [hκ₀_eq]; exact hres₁.ne⟩⟩
  | .BVar _ ld' .. | .Srt _ ld' .. | .App_n1 _ _ _ _ ld' .. | .App_other _ _ _ _ _ _ ld' ..
  | .Lam_n1 _ _ _ _ _ ld' .. | .Lam_other _ _ _ _ _ _ _ ld' ..
  | .Forall_n1 _ _ _ _ _ ld' .. | .Forall_other _ _ _ _ _ _ _ ld' ..
  | .Let_n1 _ _ _ _ _ ld' .. | .Let_other_n1 _ _ _ _ _ _ _ _ ld' ..
  | .Let_other_other _ _ _ _ _ _ _ _ _ _ ld' ..
  | .Proj _ _ _ _ ld' .. | .Lit _ ld' .. =>
    rw [ld] at ld'; simp [kexprEnum] at ld'

private theorem rootHoleTargets_addrIn {S : _root_.Address → Prop} {κ : _root_.Address → KKey}
    {memberNames : List KKey} {us : List KLevel} {nP : Nat}
    (hmem : ∀ T ∈ memberNames, KeyIn S κ T) :
    ∀ t ∈ rootHoleTargets memberNames us nP, AddrIn S κ t := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  have hm_lt : m < memberNames.length := List.mem_range.mp hm
  refine addrIn_mkAppN ?_ ?_
  · have hget : memberNames.getD m default = memberNames[m] := by
      simp [List.getD_eq_getElem?_getD, hm_lt]
    rw [hget]
    exact hmem _ (List.getElem_mem hm_lt)
  · have go : ∀ (top k : Nat) (x : KExpr), x ∈ bvarsDesc (md := .anon) top k → AddrIn S κ x := by
      intro top k
      induction k generalizing top with
      | zero => intro _ h; cases h
      | succ k ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · trivial
        · exact ih (top - 1) x hx'
    exact go nP nP

private theorem aux_sp_to_tmOExact {cS₀ cS₁ : ScopedCtx} {addrOk : _root_.Address → Prop}
    {memberNames : List KKey} {nP : Nat} {Γ_ph : Nat → KExpr}
    (ht₁ : cS₁.t = cS₀.t)
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T) :
    ∀ {sp : List KExpr} {x_sp : SourceValue F} {h : Heap F},
      RepList kexprListEnum (fun hp A p => Tm cS₁.κ nP Γ_ph hp 0 A p) h sp x_sp →
      ∃ c_sp_ex : List KExpr,
        c_sp_ex.length = sp.length ∧
        (∀ i < sp.length, ExprEqPW (substHolesConcrete nP nP [] 0 0 (sp.getD i (.sort .zero)))
          (c_sp_ex.getD i (.sort .zero))) ∧
        (∀ e ∈ c_sp_ex, AddrIn addrOk (Core.keyOf cS₀.t) e) ∧
        RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h c_sp_ex x_sp := by
  have hkey₁ : ∀ a, cS₁.κ a ≠ unresolvedKey → cS₁.κ a = Core.keyOf cS₀.t a := fun a ha => by
    rw [← ht₁]; exact cS₁.key_eq ha
  have haddr₁ : ∀ a : Bytes.Address, cS₁.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (cS₁.κ (ixAddr a)) := by
    intro a ha
    cases hcnt : memberNames.contains (cS₁.κ (ixAddr a)) with
    | true => exact haddrOk_mems _ (List.contains_iff_mem.mp hcnt)
    | false =>
      have h0 := hκ_off_mems (ixAddr a) (not_isProjMarker_of_size (ixAddr_size a)) ha hcnt
      rw [← h0, cS₀.key_eq (by rwa [h0])]
      exact haddrOk_κ₀ a (by rwa [h0])
  intro sp x_sp h hsp
  induction hsp with
  | nil cell =>
    exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), .nil cell⟩
  | cons cell hs _ ih =>
    obtain ⟨s_ex, hs_eq, hs_ex⟩ := tm_to_tmExact_eqPW hs
    obtain ⟨rest_ex, hlen_r, hrest_eq, hrest_addr, hrest_tm⟩ := ih
    let c_s := substHolesConcrete nP nP [] 0 0 s_ex
    have hc_tm : TmOExact (Core.keyOf cS₀.t) h c_s _ := ⟨0 + nP, tmExact_close_to_open hkey₁ hs_ex⟩
    have hc_eq : ExprEqPW (substHolesConcrete nP nP [] 0 0 _) c_s :=
      exprEqPW_substHolesConcrete (fun _ h => absurd h (by omega)) 0 hs_eq
    have hc_addr : AddrIn addrOk (Core.keyOf cS₀.t) c_s :=
      addrIn_substHolesConcrete (targets := []) (fun _ h => nomatch h) 0
        (tmExact_exprConstAddrIn haddr₁ hs_ex) (tm_fvarsBelow hs_ex.toTm)
    refine ⟨c_s :: rest_ex, by simp [hlen_r], ?_, ?_, .cons cell hc_tm hrest_tm⟩
    · intro i hi
      cases i with
      | zero => exact hc_eq
      | succ i' => exact hrest_eq i' (by simpa using hi)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc_addr
      · exact hrest_addr x hx'

/-- Pass-3 positivity & abstracted-typing witness for constructor `cIdx` (`cA`) of member `mIdx`. -/
def ModeledCtorPosOut (WsGoal : KExpr → KExpr → Prop) (env₀ : Env .anon)
    (memberNames : List KKey) (lps : List LevelParam)
    (nP : Nat) (nIdxs : List Nat) (resSort : KLevel) (fvsP holes0 : List KExpr)
    (mIdx : Nat) (c cA : KConstantVal × Nat) : Prop :=
  ∃ (openedCur tyC : KExpr) (sC : KLevel) (ords : List Bool) (domNfs resArgs : List KExpr)
    (fvsAbs : List KExpr) (restAbs : KExpr) (absSorts : List KLevel),
    uNestCrest memberNames (lps.map .param) fvsP holes0
      (cA.1.type.instantiateLevelParams cA.1.levelParams (lps.map .param)) = some openedCur ∧
    rulesJW.infer env₀ (nP + memberNames.length) openedCur tyC ∧
    rulesJW.sort env₀ (nP + memberNames.length) tyC sC ∧
    openPisAtFvars c.2 openedCur (nP + memberNames.length) = some (fvsAbs, restAbs) ∧
    absSorts.length = c.2 ∧
    (∀ i < c.2, ∃ fv ty u,
      fvsAbs[i]? = some fv ∧ absSorts[i]? = some u ∧
      rulesJ.infer env₀ (nP + memberNames.length + i) fv.fvarTypeD ty ∧
      rulesJ.sort env₀ (nP + memberNames.length + i) ty u ∧
      ((∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) →
        ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort)) ∧
    ords.length = c.2 ∧
    domNfs.length = c.2 ∧
    ModeledPosTeleD rulesJWFramed WsGoal env₀ (rootHoleTargets memberNames (lps.map .param) nP)
      ⟨memberNames, nP, nIdxs, [], some resSort⟩ (rootHoleTargets memberNames (lps.map .param) nP)
      (nP + memberNames.length) c.2 0 openedCur ords domNfs mIdx resArgs

/-- Convert `ModeledCtorPosOut`'s abstracted field sorts directly to `BlockFieldSortsJ` for any
boolean `isProp` satisfying `isProp = false → ∃ φ, Level.eval φ resSort ≠ 0`. -/
theorem ModeledCtorPosOut.blockFieldSortsJ {WsGoal : KExpr → KExpr → Prop} {env₀ : Env .anon}
    {memberNames : List KKey} {lps : List LevelParam} {nP : Nat} {nIdxs : List Nat}
    {resSort : KLevel} {fvsP holes0 : List KExpr} {mIdx : Nat} {c cA : KConstantVal × Nat}
    (h : ModeledCtorPosOut WsGoal env₀ memberNames lps nP nIdxs resSort fvsP holes0 mIdx c cA)
    {isProp : Bool} (hisProp : isProp = false → ∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) :
    ∃ (openedCur : KExpr) (fvsAbs : List KExpr) (restAbs : KExpr) (absSorts : List KLevel),
      uNestCrest memberNames (lps.map .param) fvsP holes0
        (cA.1.type.instantiateLevelParams cA.1.levelParams (lps.map .param)) = some openedCur ∧
      openPisAtFvars c.2 openedCur (nP + memberNames.length) = some (fvsAbs, restAbs) ∧
      BlockFieldSortsJ rulesJ env₀ isProp resSort (nP + memberNames.length)
        fvsAbs [] c.2 absSorts false := by
  obtain ⟨openedCur, _, _, _, _, _, fvsAbs, restAbs, absSorts, hcr, _, _, hop, hlen, hfs, _, _, _⟩ := h
  refine ⟨openedCur, fvsAbs, restAbs, absSorts, hcr, hop, hlen, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hu, hinf, hsort, hle⟩ := hfs i hi
  exact ⟨fv, ty, u, hfv, hu, hinf, hsort, fun hf => hle (hisProp hf), fun hf => Bool.noConfusion hf⟩

/-- Pass-3 constructor loop (`KernelModeled::check_modeled_ctor_pos`): checks every remaining
constructor `cIdx ..< M.ctors.length` of member `mIdx`, producing `ModeledCtorPosOut` for each. -/
theorem check_modeled_ctor_pos_spec {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {WsGoal : KExpr → KExpr → Prop} {addrOk : _root_.Address → Prop}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP d₀ : Nat} {resSort : KLevel}
    {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData} {mIdx : Nat} {M : ModeledMemberData}
    {fvsP : List KExpr} {Γ_root : Nat → KExpr}
    {x_rc x_block x_blocks x_param_lvls x_derived x_lvl0 x_types_root x_root_ars x_root_vals : SourceValue F}
    {h_root : Heap F} {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hmem_nodup : memberNames.Nodup)
    (hm_lt : mIdx < members.length)
    (hM_get : members[mIdx]? = some M)
    (hlps : lps = List.range lps.length)
    (hd₀_le : d₀ ≤ nP) (hnP_lt : nP < 72057594037927936)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hroot_hi_lt : nP + memberNames.length < 144115188075855872)
    (hnIdx_lt : ∀ M' ∈ members, M'.nIdx < 72057594037927936)
    (hnCtors_lt : M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hfvsP_len : fvsP.length = nP)
    (hfvsP_eq : ∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p)))
    (hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T)
    (hwt : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : KExpr},
      RCRep cS₀.t cS₀.lim h_w x_rc →
      (∀ cl ∈ cs_w, cl ∈ cs_root) →
      TmOExact (Core.keyOf cS₀.t) h_w E xty →
      AddrIn addrOk (Core.keyOf cS₀.t) E →
      ObsFn W "KernelCheck::whnf_tele" [x_rc, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : KExpr, WsGoal E ws ∧ TmOExact (Core.keyOf cS₀.t) h_w' ws r)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ unresolvedKey → ProjPermitted cS₁.κ a →
      cS₀.κ a = cS₁.κ a ∧ ProjPermitted cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hcont₀ : InstalledContFacts cS₀) (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood_root : CoreGood cS₀ cs_root) (hgoodR : Good cR.toCtx cs_root)
    (hscopeR : RawRecordCoverage cR cs_root)
    (hcload : ModeledCtorLoadAt cS₁.κ cS₀.t b₀ nP mIdx cs_root M.ctors M.ctorsA M.ctorRawTypes)
    (hlps_ctors : ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hg2_ctors : ∀ j < M.ctors.length, ∃ cA canon,
      M.ctorsA[j]? = some cA ∧
      uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
      uNestOcc memberNames 0 0 canon = false)
    (hrc : RCRep cS₀.t cS₀.lim h_root x_rc)
    (hb₀_rep : Bytes.RepAddressRef addrTy h_root b₀ x_block)
    (hblocks_rep : RepList addrListEnum (Bytes.RepAddressRef addrTy) h_root [b₀] x_blocks)
    (hpl_rep : RepKLevelList h_root (lps.map .param) x_param_lvls)
    (hlvl0 : RepKLevel h_root resSort x_lvl0)
    (hty_root : TypesRep cS₀.κ Γ_root h_root (nP + memberNames.length) x_types_root)
    (hlen_root : RepList kexprListEnum (fun _ _ _ => True) h_root
      (List.replicate (nP + memberNames.length - d₀) ()) x_types_root)
    (hsc_root : GhostScoped Γ_root (nP + memberNames.length))
    (hars_root : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h_root
      (members.map ModeledMemberData.nIdx).reverse x_root_ars)
    (hvals_root : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h_root
      (rootHoleTargets memberNames (lps.map .param) nP).reverse x_root_vals) :
    ∀ (rem cIdx : Nat) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      cIdx + rem = M.ctors.length →
      Heap.Extends h_root h →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      ObsFn W "KernelModeled::check_modeled_ctor_pos"
        [x_rc, x_block, x_blocks, .field (mIdx : F), .field (M.nIdx : F),
          .field (M.ctors.length : F), .field (cIdx : F), .field (nP : F),
          .field (memberNames.length : F), x_param_lvls, x_derived, x_lvl0,
          x_types_root, x_root_ars, x_root_vals] h r h' cs →
      let holes0 := (List.range memberNames.length).map fun m => .fvar (nP + m) (Γ_root (nP + m))
      ∀ j, cIdx ≤ j → j < M.ctors.length →
        ∃ c cA, M.ctors[j]? = some c ∧ M.ctorsA[j]? = some cA ∧
          ModeledCtorPosOut WsGoal cS₀.env memberNames lps nP (members.map ModeledMemberData.nIdx)
            resSort fvsP holes0 mIdx c cA := by
  let S : PosShared := {
    cS₀ := cS₀, b₀ := b₀, memberNames := memberNames, nP := nP,
    nIdxs := members.map ModeledMemberData.nIdx, resSort := resSort,
    rootTargets := rootHoleTargets memberNames (lps.map .param) nP,
    wsGoal := WsGoal, addrOk := addrOk, Γ_root := Γ_root,
    d₀ := d₀, x_rc := x_rc, x_block := x_block, x_blocks := x_blocks, x_derived := x_derived,
    x_lvl0 := x_lvl0, x_types_root := x_types_root, x_root_ars := x_root_ars,
    x_root_vals := x_root_vals, h_root := h_root, cs_root := cs_root,
    hnIdx_len := by simp [hmem_len],
    hnIdx_lt := fun ni hni => by
      rcases List.mem_map.mp hni with ⟨M', hM', rfl⟩; exact hnIdx_lt M' hM',
    hd₀_le := hd₀_le, hnP_lt := hnP_lt, hroot_hi_lt := hroot_hi_lt,
    hfresh_mems := hfresh_mems, hfresh_κ₀ := hfresh_κ₀,
    haddrOk_κ₀ := haddrOk_κ₀, haddrOk_mems := haddrOk_mems,
    hwt := fun hext' => hwt (hrc.mono hext'),
    hroot_targets_len := by simp [rootHoleTargets],
    hroot_targets_addrIn := rootHoleTargets_addrIn haddrOk_mems,
    hef₀ := hef₀, hlf₀ := hlf₀, hcont₀ := hcont₀, hgood_root := hgood_root,
    hrc := hrc, hb₀ := hb₀_rep, hlvl0 := hlvl0, hty_root := hty_root,
    hlen_root := hlen_root, hsc_root := hsc_root, hars_root := hars_root,
    hvals_root := hvals_root }
  have hroot_gi := root_hget_ind (cS₁ := cS₁) (by rw [htR]; exact hef₀.tableWf) hb₀ hnh_lt
    hraw hpeer hgoodR hscopeR
  have hroot_ct := root_hconst_transfer ht₁ htR hb₀ hpeer hraw hgoodR hscopeR hκ_off_mems hblocks_rep
  have hroot_pa : ∀ a : Bytes.Address, Resolved (cS₁.κ (ixAddr a)) → ProjPermitted cS₁.κ (ixAddr a) →
      cS₀.κ (ixAddr a) = cS₁.κ (ixAddr a) ∧ Resolved (cS₀.κ (ixAddr a)) ∧
      ProjPermitted cS₀.κ (ixAddr a) := fun a hres hpp => by
    obtain ⟨heq, hpp0⟩ := hproj_transfer (ixAddr a) hres.ne hpp
    exact ⟨heq, ⟨by rw [heq]; exact hres.ne⟩, hpp0⟩
  intro rem
  induction rem with
  | zero =>
    intro cIdx _ _ _ _ hsum _ _ _ _ j hj1 hj2; omega
  | succ rem ih =>
    intro cIdx r h h' cs hsum hext hsub ev
    match Obs.«KernelModeled::check_modeled_ctor_pos».obs ev with
    | .n0 op_sub _ _ _ =>
      exfalso
      have h0 := evalBinOp_sub_nat (by omega : cIdx ≤ M.ctors.length) op_sub
      have hsub0 := nat_eq_of_field_eq_bounded (a := M.ctors.length - cIdx) (b := 0)
        (by omega) (by decide) h0.symm
      omega
    | .other _ m1 p1 cs1 _ x_cty _ _ _ _ x_c_nf _ v_peel m2 cs2 v_abs m3 cs3 m_nil
        v_mb m4 cs4 v_sort m5 cs5 _ m6 cs_seg v_hi v_flds m7 cs_flds v_tslot x_k1
        m_fnil cs_rec v_c1
        _ _ ev_cprj ld_cprj ev_peel hm_nil ev_abs ev_mb hmb0 ev_sort hseg
        op_hi op_k1 op_tslot hm_fnil ev_flds op_c1 ev_rec hc =>
      subst hc hmb0 hm_nil hm_fnil
      have hc_lt : cIdx < M.ctors.length := by omega
      obtain ⟨c, cvCa₀, hc_get, hcA_get, hvs, hload_c⟩ := hcload.2 cIdx hc_lt
      obtain ⟨nl', cty', _, cnp', cnf', _, hld_c, _, _, _, hv_c, _, hcnf'⟩ :=
        hload_c x_block p1 h m1 cs1 (fun cl hcl => hsub cl (by simp [hcl]))
          (Bytes.repAddressRef_heapMono₂ addrTy hext hb₀_rep) ev_cprj
      rw [hld_c] at ld_cprj
      injection ld_cprj with h1; injection h1 with _ _ h1
      injection h1 with _ h1; injection h1 with hcty_eq h1
      injection h1 with _ h1; injection h1 with _ h1; injection h1 with _ h1
      injection h1 with _ h1; injection h1 with hnf_eq _
      rcases hcty_eq.symm with rfl; rcases hnf_eq with rfl
      subst hcnf'
      have e1 := ev_cprj.heap_extends
      have e2 := ev_peel.heap_extends
      have e_nil : Heap.Extends m2 (m2 ++ [.construct kexprListEnum "Nil" []]) := Heap.Extends.snoc _ _
      have e3 := ev_abs.heap_extends
      have e4 := ev_mb.heap_extends
      have e5 := ev_sort.heap_extends
      have e_seg : Heap.Extends m5 m6 := by
        cases hseg with
        | n1 m_eq _ m_z hm_z ev_eq _ hh6 _ =>
          subst hm_z hh6; exact (Heap.Extends.snoc m5 _).trans ev_eq.heap_extends
        | other _ m_eq _ m_z _ hm_z ev_eq _ ev_fu _ =>
          subst hm_z; exact (Heap.Extends.snoc m5 _).trans (ev_eq.heap_extends.trans ev_fu.heap_extends)
      have e_fnil : Heap.Extends m6 (m6 ++ [.construct fieldListEnum "Nil" []]) := Heap.Extends.snoc _ _
      have e7 := ev_flds.heap_extends
      have e02 := e1.trans e2
      have e0nil := e02.trans e_nil
      have e03 := e0nil.trans e3
      have e04 := e03.trans e4
      have e05 := e04.trans e5
      have e06 := e05.trans e_seg
      have e0fnil := e06.trans e_fnil
      have e07 := e0fnil.trans e7
      -- 1. Peel nP leading parameters from cvCa₀.type under cS₁.κ
      have hcA_lps : cvCa₀.levelParams = List.range lps.length := by
        rw [hvs.2.1, hlps_ctors c (List.mem_of_getElem? hc_get)]; exact hlps
      let Γ_ph : Nat → KExpr := fun _ => .sort .zero
      have hcty_tm : Tm cS₁.κ 0 Γ_ph m1 0 cvCa₀.type x_cty := by
        have h0 := (hv_c.2.2.2 0 Γ_ph).toTm
        rwa [hcA_lps, posOf_range] at h0
      obtain ⟨hm2, E_ph, hu_ph, hE_ph⟩ := peel_n_foralls_tm_uInst_spec (Γ := Γ_ph) nP 0 hnP_lt hcty_tm ev_peel
      rw [Nat.zero_add] at hE_ph
      have hE_ph_nil : Tm cS₁.κ nP Γ_ph (m2 ++ [.construct kexprListEnum "Nil" []]) 0 E_ph v_peel :=
        (hm2 ▸ hE_ph).mono e_nil
      -- 2. Gate G2 → ConstsAtLevels memberNames (lps.map .param) E_ph
      obtain ⟨cA', canon, hcA'_get, hcanon, hocc⟩ := hg2_ctors cIdx hc_lt
      rw [hcA_get] at hcA'_get; injection hcA'_get with hcA_eq; subst hcA_eq
      have hu_ph_phs : uInstPisWith (uNestPhs nP) cvCa₀.type = some E_ph := by
        simpa [uNestPhs, Γ_ph] using hu_ph
      have hcanon_eq : canon = uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP E_ph := by
        simp only [uNestCanonCrest, hu_ph_phs, Option.map_some, Option.some.injEq] at hcanon
        exact hcanon.symm
      have hcal_ph : ConstsAtLevels memberNames (lps.map .param) E_ph :=
        constsAtLevels_of_uNestOcc_false (hcanon_eq ▸ hocc)
      -- 3. abstract_ctor_holes (is_root = 1) → Tm cS₀.κ (nP + k) Γ_root m3 0 openedCur v_abs
      let holes0 : List KExpr := (List.range memberNames.length).map fun m => .fvar (nP + m) (Γ_root (nP + m))
      have hholes_eq : ∀ m < memberNames.length, holes0[m]? = some (.fvar (nP + m) (Γ_root (nP + m))) := by
        intro m hm; simp [holes0, hm]
      have hfvsP_lbb : ∀ d ∈ fvsP, d.looseBVarsBounded 0 = true := by
        intro d hd
        obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.mp hd
        have h1 := hfvsP_eq p (by omega)
        rw [List.getElem?_eq_getElem hp] at h1
        injection h1 with h2; rw [← hget, h2]; rfl
      have hbd_abs : IxVM.Consistency.Bounded cs3 :=
        bounded_sub hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
      have hdesc_peel : ∀ d, RomBound.HeapDescent (m2 ++ [.construct kexprListEnum "Nil" []])
          (.enum kexprEnum) v_peel d → 0 + d < 2 ^ 39 := by
        intro d hd
        simpa using RomBound.bounded_descent_lt hgood_root.bounded
          (c := {
            name := "KernelModeled::abstract_ctor_holes",
            args := [v_peel, x_block, x_param_lvls, .field (nP : F), .field (memberNames.length : F),
              .ptr (.enum kexprListEnum) m2.length, .field 1, .field 0],
            heap := m2 ++ [.construct kexprListEnum "Nil" []] })
          (hsub _ (by simp [kexprListEnum])) (List.mem_cons_self ..) hd
      obtain ⟨_, htm_abs⟩ := abstract_ctor_holes_spec (κ_src := cS₁.κ) (κ_dst := cS₀.κ)
        (bBlk := b₀) (grpNames := memberNames) (us_k := lps.map .param) (us_rep := lps.map .param)
        (ds := fvsP) (holes := holes0) (n_params := nP) (n_holes := memberNames.length)
        (base_hi := nP) (Γ_ph := Γ_ph) (Γ_dst := Γ_root)
        (fun _ => rfl) rfl (fun i hi => by rw [← hb₀] at hκ₁_mems; exact hκ₁_mems i hi) hmem_nodup
        hfvsP_len (by simp [holes0]) hfvsP_lbb hholes_eq (.inl ⟨rfl, rfl, hfvsP_eq⟩)
        hnP_lt hnh_lt hroot_hi_lt hroot_gi
        (fun a ca xlvls xnode m1' m2' cs1' hext' =>
          hroot_ct a ca xlvls xnode m1' m2' cs1' (hext.trans (e0nil.trans hext')))
        hroot_pa (loc := 0) hdesc_peel hbd_abs
        (fun cl hcl => hsub cl (by simp [hcl])) (fun cl hcl => hsub cl (by simp [hcl]))
        (Bytes.repAddressRef_heapMono₂ addrTy (hext.trans e0nil) hb₀_rep)
        (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (hext.trans e0nil) hpl_rep)
        (fun h1 => absurd rfl h1) hcal_ph hE_ph_nil ev_abs (Heap.Extends.refl m3) ev_mb
      let openedCur : KExpr :=
        uReplaceFVars (uNestKeyMap fvsP holes0)
          (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP E_ph)
      have hcrest : uNestCrest memberNames (lps.map .param) fvsP holes0
          (cvCa₀.type.instantiateLevelParams cvCa₀.levelParams (lps.map .param)) = some openedCur := by
        have hself : cvCa₀.type.instantiateLevelParams cvCa₀.levelParams (lps.map .param) = cvCa₀.type := by
          rw [hcA_lps, ← hlps]; exact expr_instLevelParams_self lps cvCa₀.type
        rw [hself]
        simp only [uNestCrest, uNestCanonCrest, hfvsP_len, hu_ph_phs, Option.map_some, openedCur]
      -- 4. k_ensure_sort on openedCur in rootCtx
      have hcg_sort : CoreGood cS₀ cs5 := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
      obtain ⟨tyC, sC, _, hinf_cur, hred_cur, _, _⟩ :=
        scoped_core_ensure_sort (hrc.mono (hext.trans e04)) (hty_root.mono (hext.trans e04)) hsc_root
          hef₀ hlf₀ hcg_sort ev_sort (htm_abs.mono e4)
      -- 5. Pass-3 positivity telescope via pos_mutual_all.2.1 (P_fields)
      have hvhi : v_hi = .field ((nP + memberNames.length : Nat) : F) := evalBinOp_add_nat nP memberNames.length op_hi
      subst hvhi
      have hvtslot : v_tslot = .field ((S.rootCtx.totalHoles - 1 - mIdx : Nat) : F) := by
        have hk1 : x_k1 = .field ((memberNames.length - 1 : Nat) : F) :=
          evalBinOp_sub_nat (by omega) op_k1
        subst hk1
        have h2 := evalBinOp_sub_nat (by omega : mIdx ≤ memberNames.length - 1) op_tslot
        rw [h2]; simp only [S, PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, List.length_nil, Nat.add_zero]
      subst hvtslot
      have hni_holeAr : M.nIdx = S.rootCtx.holeAr mIdx := by
        simp only [S, PosShared.rootCtx, ModeledPosCtx.holeAr, ModeledPosCtx.k, ← hmem_len, hm_lt, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_map, hM_get, Option.map_some, Option.getD_some]
      have hroot_hi_eq : S.rootCtx.hi = nP + memberNames.length := by
        simp [S, PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k]
      have ev_flds' : ObsFn W "KernelModeled::check_modeled_pos_fields"
          [S.x_rc, v_abs, .field (c.2 : F),
            .field ((S.rootCtx.totalHoles - 1 - mIdx : Nat) : F),
            .field (S.rootCtx.holeAr mIdx : F), S.x_block, S.x_blocks, S.x_derived,
            .field (S.nP : F), .field ((S.nP + S.memberNames.length : Nat) : F),
            .field (S.rootCtx.hi : F), S.x_root_ars,
            .field (((nP + memberNames.length) + 0 : Nat) : F), S.x_types_root,
            .ptr (.enum fieldListEnum) m6.length, S.x_lvl0, S.x_types_root,
            S.x_types_root, S.x_root_ars, S.x_root_vals, S.x_root_vals]
          (m6 ++ [.construct fieldListEnum "Nil" []]) v_flds m7 cs_flds := by
        simpa [S, hroot_hi_eq, hni_holeAr] using ev_flds
      have hctx_root_fnil : CtxState S S.rootCtx S.rootTargets Γ_root (m6 ++ [.construct fieldListEnum "Nil" []])
          S.x_types_root S.x_root_ars S.x_root_vals :=
        CtxState.root S (hext.trans e0fnil)
      obtain ⟨ords, domNfs, resArgs, hords_len, hnfs_len, htele, _, _⟩ :=
        (pos_mutual_all S cs_flds.length).2.1 (forb := []) (Nat.le_refl _) (hext.trans e0fnil)
          (fun cl hcl => hsub cl (by simp [hcl])) hctx_root_fnil (by rw [hroot_hi_eq])
          (by simpa using hroot_hi_lt) (by have := hnF_lt c (List.mem_of_getElem? hc_get); omega)
          (by simp [S, PosShared.rootCtx, ModeledPosCtx.totalHoles, ModeledPosCtx.k, ← hmem_len, hm_lt])
          (fun _ _ => rfl)
          (by simpa [hroot_hi_eq] using hctx_root_fnil.ty_base)
          (by simpa [hroot_hi_eq] using hctx_root_fnil.len_base)
          (by simpa [hroot_hi_eq] using hctx_root_fnil.sc_base)
          (fun _ hf => nomatch hf)
          (.nil (by simp [fieldListEnum]))
          (by simpa using htm_abs.mono (e4.trans (e5.trans (e_seg.trans e_fnil)))) ev_flds'
      -- 6. Abstracted field universe bounds from Seg_iosdzlye
      have habs_sorts : ∃ (fvsAbs : List KExpr) (restAbs : KExpr) (absSorts : List KLevel),
          openPisAtFvars c.2 openedCur (nP + memberNames.length) = some (fvsAbs, restAbs) ∧
          absSorts.length = c.2 ∧
          ∀ i < c.2, ∃ fv ty u,
            fvsAbs[i]? = some fv ∧ absSorts[i]? = some u ∧
            rulesJ.infer cS₀.env (nP + memberNames.length + i) fv.fvarTypeD ty ∧
            rulesJ.sort cS₀.env (nP + memberNames.length + i) ty u ∧
            ((∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) →
              ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort) := by
        cases hseg with
        | n1 m_eq cs_eq m_z hm_z ev_eq _ _ hc_s =>
          subst hm_z hc_s
          have hbd_eq : IxVM.Consistency.Bounded cs_eq :=
            bounded_sub hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
          obtain ⟨hr_eq, _⟩ := Levels.levelEqual_step ev_eq x_lvl0
            (.ptr (.enum "KernelTypes::KLevelNode") m5.length) rfl hbd_eq resSort .zero
            (repKLevel_heapMono₂ ((hext.trans e05).trans (Heap.Extends.snoc m5 _)) hlvl0)
            (IxVM.Refinement.KernelLevels.RepKLevel.allocZero m5).1
          have hres0 : ∀ φ : LevelParam → Nat, Level.eval φ resSort = 0 := by
            have ht : IxVM.Refinement.KernelLevels.levelEqual resSort .zero = true := by
              by_contra hf; simp [hf] at hr_eq
            exact fun φ => IxVM.Refinement.KernelLevels.levelEqual_eq_true_sound ht φ
          obtain ⟨fvsAbs, restAbs, hop_abs, _⟩ := htele.openPisAtFvars_exists
          rw [Nat.add_zero] at hop_abs
          obtain ⟨absSorts, habs_len, habs_i⟩ := blockFieldSortsJ_prop_of_infer (resSort := resSort) hinf_cur hop_abs
          refine ⟨fvsAbs, restAbs, absSorts, hop_abs, habs_len, fun i hi => ?_⟩
          obtain ⟨fv, ty, u, hfv, hu, hinf_i, hsort_i, _, _⟩ := habs_i i hi
          exact ⟨fv, ty, u, hfv, hu, hinf_i, hsort_i, fun ⟨φ, hne⟩ => absurd (hres0 φ) hne⟩
        | other _ m_eq cs_eq m_z cs_fu hm_z ev_eq _ ev_fu hc_s =>
          subst hm_z hc_s
          have e_to_fu : Heap.Extends h_root m_eq :=
            (hext.trans e05).trans ((Heap.Extends.snoc m5 _).trans ev_eq.heap_extends)
          have e_abs_fu : Heap.Extends m3 m_eq :=
            e4.trans (e5.trans ((Heap.Extends.snoc m5 _).trans ev_eq.heap_extends))
          have hcg_fu : CoreGood cS₀ cs_fu := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
          obtain ⟨fvsAbs, restAbs, absSorts, hop_abs, habs_bfs⟩ :=
            check_aux_field_universes_spec hef₀ hlf₀ c.2 (nP + memberNames.length)
              (hnF_lt c (List.mem_of_getElem? hc_get))
              (hrc.mono e_to_fu) (hty_root.mono e_to_fu) hsc_root (repKLevel_heapMono₂ e_to_fu hlvl0)
              (htm_abs.mono e_abs_fu) hcg_fu ev_fu
          refine ⟨fvsAbs, restAbs, absSorts, hop_abs, habs_bfs.1, fun i hi => ?_⟩
          obtain ⟨fv, ty, u, hfv, hu, hinf_i, hsort_i, hle_i, _⟩ := habs_bfs.2 i hi
          exact ⟨fv, ty, u, hfv, hu, hinf_i, hsort_i, fun _ => hle_i rfl⟩
      obtain ⟨fvsAbs, restAbs, absSorts, hop_abs, habs_len, habs_i⟩ := habs_sorts
      have hhere : ModeledCtorPosOut WsGoal cS₀.env memberNames lps nP (members.map ModeledMemberData.nIdx)
          resSort fvsP holes0 mIdx c (cvCa₀, c.2) :=
        ⟨openedCur, tyC, sC, ords, domNfs, resArgs, fvsAbs, restAbs, absSorts,
          hcrest, hinf_cur, hred_cur, hop_abs, habs_len, habs_i, hords_len, hnfs_len, htele⟩
      -- 7. Recurse on cIdx + 1
      have hvc1 : v_c1 = .field ((cIdx + 1 : Nat) : F) := evalBinOp_add_nat cIdx 1 op_c1
      subst hvc1
      have hrec := ih (cIdx + 1) (by omega) (hext.trans e07) (fun cl hcl => hsub cl (by simp [hcl])) ev_rec
      dsimp only
      intro j hj1 hj2
      by_cases hjeq : j = cIdx
      · subst hjeq; exact ⟨c, (cvCa₀, c.2), hc_get, hcA_get, hhere⟩
      · exact hrec j (by omega) hj2

/-- Pass-3 peer loop (`KernelModeled::peers_check_pos`): checks every member `pos ..< members.length`
and every constructor of each member, producing `ModeledCtorPosOut`. -/
theorem peers_check_pos_spec {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {WsGoal : KExpr → KExpr → Prop} {addrOk : _root_.Address → Prop}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP d₀ : Nat} {resSort : KLevel}
    {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData}
    {fvsP : List KExpr} {Γ_root : Nat → KExpr}
    {x_rc x_block x_param_lvls x_derived x_lvl0 x_types_root x_root_ars x_root_vals : SourceValue F}
    {h_root : Heap F} {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hmem_nodup : memberNames.Nodup)
    (hlps : lps = List.range lps.length)
    (hd₀_le : d₀ ≤ nP) (hnP_lt : nP < 72057594037927936)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hroot_hi_lt : nP + memberNames.length < 144115188075855872)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ M ∈ members, ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hfvsP_len : fvsP.length = nP)
    (hfvsP_eq : ∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p)))
    (hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T)
    (hwt : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : KExpr},
      RCRep cS₀.t cS₀.lim h_w x_rc →
      (∀ cl ∈ cs_w, cl ∈ cs_root) →
      TmOExact (Core.keyOf cS₀.t) h_w E xty →
      AddrIn addrOk (Core.keyOf cS₀.t) E →
      ObsFn W "KernelCheck::whnf_tele" [x_rc, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : KExpr, WsGoal E ws ∧ TmOExact (Core.keyOf cS₀.t) h_w' ws r)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ unresolvedKey → ProjPermitted cS₁.κ a →
      cS₀.κ a = cS₁.κ a ∧ ProjPermitted cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hcont₀ : InstalledContFacts cS₀) (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood_root : CoreGood cS₀ cs_root) (hgoodR : Good cR.toCtx cs_root)
    (hscopeR : RawRecordCoverage cR cs_root)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hg2_all : ∀ mIdx < members.length, ∀ M, members[mIdx]? = some M →
      ∀ j < M.ctors.length, ∃ cA canon,
        M.ctorsA[j]? = some cA ∧
        uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
        uNestOcc memberNames 0 0 canon = false)
    (hrc : RCRep cS₀.t cS₀.lim h_root x_rc)
    (hb₀_rep : Bytes.RepAddressRef addrTy h_root b₀ x_block)
    (hpl_rep : RepKLevelList h_root (lps.map .param) x_param_lvls)
    (hlvl0 : RepKLevel h_root resSort x_lvl0)
    (hty_root : TypesRep cS₀.κ Γ_root h_root (nP + memberNames.length) x_types_root)
    (hlen_root : RepList kexprListEnum (fun _ _ _ => True) h_root
      (List.replicate (nP + memberNames.length - d₀) ()) x_types_root)
    (hsc_root : GhostScoped Γ_root (nP + memberNames.length))
    (hars_root : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h_root
      (members.map ModeledMemberData.nIdx).reverse x_root_ars)
    (hvals_root : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h_root
      (rootHoleTargets memberNames (lps.map .param) nP).reverse x_root_vals) :
    ∀ (as_suf : List Bytes.Address) (pos : Nat) {x_ta r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      pos + as_suf.length = members.length →
      (∀ t_idx a, as_suf[t_idx]? = some a → ixAddr a = iprjAddr B (pos + t_idx)) →
      Heap.Extends h_root h →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_suf x_ta →
      ObsFn W "KernelModeled::peers_check_pos"
        [x_rc, x_block, x_ta, .field (nP : F), .field (members.length : F),
          x_param_lvls, x_derived, x_lvl0, x_types_root, x_root_ars, x_root_vals] h r h' cs →
      let holes0 := (List.range memberNames.length).map fun m => .fvar (nP + m) (Γ_root (nP + m))
      ∀ mIdx, pos ≤ mIdx → mIdx < members.length →
        ∃ M, members[mIdx]? = some M ∧
          ∀ j < M.ctors.length, ∃ c cA, M.ctors[j]? = some c ∧ M.ctorsA[j]? = some cA ∧
            ModeledCtorPosOut WsGoal cS₀.env memberNames lps nP (members.map ModeledMemberData.nIdx)
              resSort fvsP holes0 mIdx c cA := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro pos _ _ _ _ _ hpos _ _ _ _ _ _ mIdx hm1 hm2
    simp only [List.length_nil, Nat.add_zero] at hpos; omega
  | cons a_pos rest ih =>
    intro pos x_ta r h h' cs hpos hiprj hext hsub hta ev
    match Obs.«KernelModeled::peers_check_pos».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hta ld) (by simp)
    | .Cons x_t x_rest m1 p1 cs1 _ _ _ x_ni x_nctors _ x_mblk x_iidx
        m_cons m_nil _ m2 cs_ctors cs_rec
        ld ev_ci ld_ci hm_cons hm_nil ev_ctors ev_rec hc =>
      subst hc hm_cons hm_nil
      obtain ⟨a', rest', hcons, ha_pos, hrest_rep⟩ := RepList.cons_of_load hta ld
      injection hcons with ha' hrest'; subst ha' hrest'
      have hpos_lt : pos < members.length := by simp only [List.length_cons] at hpos; omega
      have ha_ix : ixAddr a_pos = iprjAddr (ixAddr b₀) pos := by
        rw [hb₀]; simpa using hiprj 0 a_pos rfl
      obtain ⟨M, hM_get, _, hcload, hload_m⟩ := hmload pos hpos_lt
      obtain ⟨_, _, _, ni', nctors', mblk', b_m, hld_m, hb_m, hbm_eq, _, _, _, _, hni', hnc'⟩ :=
        hload_m x_t p1 a_pos h m1 cs1 (fun cl hcl => hsub cl (by simp [hcl])) ha_pos ha_ix ev_ci
      rw [hld_m] at ld_ci
      injection ld_ci with h1; injection h1 with _ _ h1
      injection h1 with _ h1; injection h1 with _ h1; injection h1 with _ h1
      injection h1 with hni_eq h1; injection h1 with hnc_eq h1
      injection h1 with _ h1; injection h1 with hblk_eq h1; injection h1 with hidx_eq _
      rcases hni_eq with rfl; rcases hnc_eq with rfl; rcases hblk_eq with rfl; rcases hidx_eq with rfl
      subst hni' hnc'
      rcases (Claim.ixAddr_injective hbm_eq).symm with rfl
      have e1 := ev_ci.heap_extends
      have e_nil : Heap.Extends m1 (m1 ++ [Value.construct addrListEnum "Nil" []]) := Heap.Extends.snoc _ _
      have e_cons : Heap.Extends (m1 ++ [Value.construct addrListEnum "Nil" []])
          ((m1 ++ [Value.construct addrListEnum "Nil" []]) ++
            [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m1.length]]) :=
        Heap.Extends.snoc _ _
      have e0cons : Heap.Extends h_root
          ((m1 ++ [Value.construct addrListEnum "Nil" []]) ++
            [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m1.length]]) :=
        hext.trans (e1.trans (e_nil.trans e_cons))
      have hblocks_cons : RepList addrListEnum (Bytes.RepAddressRef addrTy)
          ((m1 ++ [Value.construct addrListEnum "Nil" []]) ++
            [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m1.length]])
          [b₀] (.ptr (.enum addrListEnum) (m1 ++ [Value.construct addrListEnum "Nil" []]).length) := by
        have hnil_cell : (m1 ++ [Value.construct addrListEnum "Nil" []])[m1.length]? =
            some (Value.construct addrListEnum "Nil" []) := by simp [addrListEnum]
        have hcons_cell :
            ((m1 ++ [Value.construct addrListEnum "Nil" []]) ++
              [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m1.length]])[
                (m1 ++ [Value.construct addrListEnum "Nil" []]).length]? =
            some (Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m1.length]) := by
          simp [addrListEnum]
        exact .cons hcons_cell (Bytes.repAddressRef_heapMono₂ addrTy e0cons hb₀_rep)
          (.nil (e_cons.getElem?_eq hnil_cell))
      have hM_mem : M ∈ members := List.mem_of_getElem? hM_get
      have hsub_ctors : ∀ cl ∈ cs_ctors, cl ∈ cs_root := fun cl hcl => hsub cl (by simp [hcl])
      have hctors_pos := check_modeled_ctor_pos_spec ht₁ htR hb₀ hmem_len hmem_nodup
        hpos_lt hM_get hlps hd₀_le hnP_lt hnh_lt hroot_hi_lt hnIdx_lt
        (hnCtors_lt M hM_mem) (hnF_lt M hM_mem) hfvsP_len hfvsP_eq
        hfresh_mems hfresh_κ₀ haddrOk_κ₀ haddrOk_mems hwt hκ₁_mems hκ_off_mems hproj_transfer
        hef₀ hlf₀ hcont₀ hraw hpeer hgood_root hgoodR hscopeR hcload
        (hlps_ctors M hM_mem) (hg2_all pos hpos_lt M hM_get)
        (hrc.mono e0cons) (Bytes.repAddressRef_heapMono₂ addrTy (e_nil.trans e_cons) hb_m)
        hblocks_cons (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e0cons hpl_rep)
        (repKLevel_heapMono₂ e0cons hlvl0) (hty_root.mono e0cons)
        (typesLen_mono e0cons hlen_root) hsc_root
        (repList_heapMono₂ fieldListEnum (fun _ _ _ _ _ r => r) e0cons hars_root)
        (tmOExactList_mono e0cons hvals_root)
        M.ctors.length 0 (Nat.zero_add _) (Heap.Extends.refl _) hsub_ctors
        (by simpa [hmem_len] using ev_ctors)
      have e_to_rec : Heap.Extends h m2 := e1.trans (e_nil.trans (e_cons.trans ev_ctors.heap_extends))
      have hrec := ih (pos + 1) (by simp only [List.length_cons] at hpos; omega)
        (fun t_idx a ha => by
          have h0 := hiprj (t_idx + 1) a (by simpa using ha)
          simpa [Nat.add_assoc, Nat.add_comm 1 t_idx] using h0)
        (hext.trans e_to_rec) (fun cl hcl => hsub cl (by simp [hcl]))
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_to_rec hrest_rep)
        ev_rec
      dsimp only
      intro mIdx hm1 hm2
      by_cases hmeq : mIdx = pos
      · subst hmeq
        exact ⟨M, hM_get, fun j hj => hctors_pos j (Nat.zero_le _) hj⟩
      · exact hrec mIdx (by omega) hm2

/-- One entry `(addr, isAux, sp, us)` in the Pass-2 `derived` list traversed by
`KernelModeled::check_aux_members`. -/
structure AuxDerivedEntry where
  addr : Bytes.Address
  isAux : Bool
  sp : List KExpr
  us : List KLevel

/-- Heap representation of a Pass-2 `derived` entry for Pass-4 (`check_aux_members`). -/
def AuxDerivedEntryRep (κ : _root_.Address → KKey) (nP : Nat) (Γ_ph : Nat → KExpr)
    (h : Heap F) (e : AuxDerivedEntry) (v : SourceValue F) : Prop :=
  ∃ (x_a x_flag x_sp x_us : SourceValue F),
    v = .tuple [x_a, x_flag, x_sp, x_us] ∧
    Bytes.RepAddressRef addrTy h e.addr x_a ∧
    (e.isAux = false ↔ x_flag = .field 0) ∧
    (e.isAux = true →
      RepList kexprListEnum (fun hp A p => Tm κ nP Γ_ph hp 0 A p) h e.sp x_sp ∧
      LvListRep h e.us x_us)

private theorem auxDerivedEntryRep_heapMono₂ {κ : _root_.Address → KKey} {nP : Nat}
    {Γ_ph : Nat → KExpr} {h₁ h₂ : Heap F} {e : AuxDerivedEntry} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (h : AuxDerivedEntryRep κ nP Γ_ph h₁ e v) :
    AuxDerivedEntryRep κ nP Γ_ph h₂ e v := by
  rcases h with ⟨xa, xf, xs, xu, hv, hra, hfl, haux⟩
  refine ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra, hfl, fun ht => ?_⟩
  obtain ⟨hsp, hus⟩ := haux ht
  exact ⟨repList_heapMono₂ kexprListEnum (fun _ _ _ _ e' r => r.mono e') ext hsp, hus.mono ext⟩

/-- Pass-4 witness produced by `KernelModeled::check_aux_members` for an auxiliary entry
`e` (`e.isAux = true`): safety, outside-block membership, level/parameter arity match, and
when `aidx = 0` (the group head), full depth-1 container seed (`ModeledPosContMem` for every
member `c < ak` plus `rulesJW.infer` on the abstracted seed). -/
def ModeledAuxEntryOut (WsGoal : KExpr → KExpr → Prop) (cS₀ : ScopedCtx) (B : _root_.Address)
    (memberNames : List KKey) (lps : List LevelParam) (nP : Nat) (nIdxs : List Nat)
    (resSort : KLevel) (fvsP holes0 : List KExpr) (e : AuxDerivedEntry) : Prop :=
  ∃ (bCblk : Bytes.Address) (aidx : Nat) (cvC : KConstantVal) (capsC : IndCaps .anon) (nPc nIc : Nat),
    cS₀.env.find? (cS₀.κ (ixAddr e.addr)) = some (.indInfo cvC capsC) ∧
    cS₀.κ (ixAddr e.addr) ≠ Ix.Kernel.quotName ∧
    ixAddr e.addr = iprjAddr (ixAddr bCblk) aidx ∧
    (∃ cmC, Ix.Cert.recordAt cS₀.E (ixAddr e.addr) = some cmC ∧
      cmC.info = .iPrj ⟨aidx.toUInt64, ixAddr bCblk⟩ ∧ aidx < UInt64.size) ∧
    ixAddr bCblk ≠ B ∧
    e.us.length = cvC.levelParams.length ∧
    e.sp.length = nPc ∧
    (∀ s ∈ e.sp, s.fvarsBelow nP) ∧
    (aidx = 0 →
      let pArgs_abs := e.sp.map fun s =>
        uReplaceFVars (uNestKeyMap fvsP holes0)
          (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP s)
      let rootCtx : ModeledPosCtx .anon := ⟨memberNames, nP, nIdxs, [], some resSort⟩
      let rootTgts := rootHoleTargets memberNames (lps.map .param) nP
      ∃ (ak : Nat) (cIdxs : List Nat) (instTys : List KExpr),
        let grpNames := (List.range ak).map fun m => cS₀.κ (iprjAddr (ixAddr bCblk) m)
        0 < ak ∧
        grpNames.Nodup ∧
        capsC.all = grpNames ∧
        capsC.nparams = e.sp.length ∧
        cIdxs.length = ak ∧
        instTys.length = ak ∧
        grpNames.getD 0 default = cS₀.κ (ixAddr e.addr) ∧
        (∀ d ∈ pArgs_abs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow (nP + memberNames.length) ∧
          exprMemberFree memberNames d = true) ∧
        (∃ tyF, rulesJW.infer cS₀.env (nP + memberNames.length)
          (Expr.mkAppN (.const (grpNames.getD 0 default) e.us) pArgs_abs) tyF) ∧
        ∀ c < ak, ModeledPosContMem rulesJWFramed WsGoal cS₀.env rootTgts rootCtx rootCtx rootTgts
          (List.range e.us.length) pArgs_abs.length e.us pArgs_abs resSort grpNames cIdxs instTys c)

/-- Pass-4 auxiliary-member loop (`KernelModeled::check_aux_members`): certifies every auxiliary
entry `e ∈ entries` (`e.isAux = true`) with `ModeledAuxEntryOut`. -/
theorem check_aux_members_spec {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {WsGoal : KExpr → KExpr → Prop} {addrOk : _root_.Address → Prop}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP d₀ : Nat} {resSort : KLevel}
    {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData}
    {fvsP : List KExpr} {Γ_root : Nat → KExpr}
    {x_rc x_block x_param_lvls x_derived x_lvl0 x_types_root x_root_ars x_root_vals : SourceValue F}
    {h_root : Heap F} {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hmem_nodup : memberNames.Nodup)
    (hd₀_le : d₀ ≤ nP) (hnP_lt : nP < 72057594037927936)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hroot_hi_lt : nP + memberNames.length < 144115188075855872)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hfvsP_len : fvsP.length = nP)
    (hfvsP_eq : ∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p)))
    (hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T)
    (hwt : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : KExpr},
      RCRep cS₀.t cS₀.lim h_w x_rc →
      (∀ cl ∈ cs_w, cl ∈ cs_root) →
      TmOExact (Core.keyOf cS₀.t) h_w E xty →
      AddrIn addrOk (Core.keyOf cS₀.t) E →
      ObsFn W "KernelCheck::whnf_tele" [x_rc, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : KExpr, WsGoal E ws ∧ TmOExact (Core.keyOf cS₀.t) h_w' ws r)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ unresolvedKey → ProjPermitted cS₁.κ a →
      cS₀.κ a = cS₁.κ a ∧ ProjPermitted cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hcont₀ : InstalledContFacts cS₀) (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood_root : CoreGood cS₀ cs_root) (hgoodR : Good cR.toCtx cs_root)
    (hscopeR : RawRecordCoverage cR cs_root)
    (hrc : RCRep cS₀.t cS₀.lim h_root x_rc)
    (hb₀_rep : Bytes.RepAddressRef addrTy h_root b₀ x_block)
    (hpl_rep : RepKLevelList h_root (lps.map .param) x_param_lvls)
    (hlvl0 : RepKLevel h_root resSort x_lvl0)
    (hty_root : TypesRep cS₀.κ Γ_root h_root (nP + memberNames.length) x_types_root)
    (hlen_root : RepList kexprListEnum (fun _ _ _ => True) h_root
      (List.replicate (nP + memberNames.length - d₀) ()) x_types_root)
    (hsc_root : GhostScoped Γ_root (nP + memberNames.length))
    (hars_root : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) h_root
      (members.map ModeledMemberData.nIdx).reverse x_root_ars)
    (hvals_root : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) h_root
      (rootHoleTargets memberNames (lps.map .param) nP).reverse x_root_vals) :
    let Γ_ph : Nat → KExpr := fun _ => .sort .zero
    ∀ (entries : List AuxDerivedEntry) {x_cur r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h_root h →
      (∀ cl ∈ cs, cl ∈ cs_root) →
      (∀ e ∈ entries, e.isAux = true →
        cS₀.κ (ixAddr e.addr) ≠ unresolvedKey ∧
        ∀ s ∈ e.sp, ConstsAtLevels memberNames (lps.map .param) s) →
      RepList derivedEntryListEnum (AuxDerivedEntryRep cS₁.κ nP Γ_ph) h entries x_cur →
      ObsFn W "KernelModeled::check_aux_members"
        [x_rc, x_block, x_cur, .field (nP : F), .field (members.length : F),
          x_param_lvls, x_derived, x_lvl0, x_types_root, x_root_ars, x_root_vals] h r h' cs →
      let holes0 := (List.range memberNames.length).map fun m => .fvar (nP + m) (Γ_root (nP + m))
      ∀ e ∈ entries, e.isAux = true →
        ModeledAuxEntryOut WsGoal cS₀ B memberNames lps nP (members.map ModeledMemberData.nIdx)
          resSort fvsP holes0 e := by
  intro Γ_ph
  have hroot_gi := root_hget_ind (cS₁ := cS₁) (by rw [htR]; exact hef₀.tableWf) hb₀ hnh_lt
    hraw hpeer hgoodR hscopeR
  have hroot_pa : ∀ a : Bytes.Address, Resolved (cS₁.κ (ixAddr a)) → ProjPermitted cS₁.κ (ixAddr a) →
      cS₀.κ (ixAddr a) = cS₁.κ (ixAddr a) ∧ Resolved (cS₀.κ (ixAddr a)) ∧
      ProjPermitted cS₀.κ (ixAddr a) := fun a hres hpp => by
    obtain ⟨heq, hpp0⟩ := hproj_transfer (ixAddr a) hres.ne hpp
    exact ⟨heq, ⟨by rw [heq]; exact hres.ne⟩, hpp0⟩
  intro entries
  induction entries with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ e he; exact nomatch he
  | cons e rest ih =>
    intro x_cur r h h' cs hext hsub haux_pre hent_rep ev
    match Obs.«KernelModeled::check_aux_members».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hent_rep ld) (by simp)
    | .Cons_n0 x_rest x_aux x_sp x_us cs_rec ld ev_rec hc =>
      subst hc
      obtain ⟨e', rest', hcons, he_rep, hrest_rep⟩ := RepList.cons_of_load hent_rep ld
      injection hcons with he' hrest'; subst he' hrest'
      rcases he_rep with ⟨_, _, _, _, htup, _, hflag, _⟩
      injection htup with hl; injection hl with _ hl; injection hl with hf0 _
      have he_not_aux : e.isAux = false := hflag.mpr hf0.symm
      have hrec := ih hext (fun cl hcl => hsub cl (by simp [hcl]))
        (fun x hx => haux_pre x (.tail _ hx)) hrest_rep ev_rec
      dsimp only
      intro x hx hx_aux
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [he_not_aux] at hx_aux; exact Bool.noConfusion hx_aux
      · exact hrec x hx hx_aux
    | .Cons_other x_rest x_aux x_is_aux x_sp x_us m1 p1 cs1
        x_anl _ x_anp _ _ x_a_uns x_ablk x_aidx v_aeq m2 cs2
        v_lus m3 cs3 v_lsp m4 cs4 m_cons m_nil _ m5 cs_seg cs_rec
        ld hne_flag ev_ci ld_ci huns0 ev_aeq haeq0 ev_lus hlus ev_lsp hlsp
        hm_cons hm_nil hseg ev_rec hc =>
      subst hc huns0 haeq0 hlus hlsp hm_cons hm_nil
      obtain ⟨e', rest', hcons, he_rep, hrest_rep⟩ := RepList.cons_of_load hent_rep ld
      injection hcons with he' hrest'; subst he' hrest'
      rcases he_rep with ⟨xa, xf, xs, xu, htup, ha_rep, hflag, haux_r⟩
      injection htup with hl; injection hl with hxa hl; injection hl with hxf hl
      injection hl with hxs hl; injection hl with hxu _; subst hxa hxf hxs hxu
      have he_aux : e.isAux = true := by
        cases hf : e.isAux with
        | true => rfl
        | false => exact absurd (hflag.mp hf) hne_flag
      obtain ⟨hsp_rep, ⟨us_heap, hus_heap, hus_eq⟩⟩ := haux_r he_aux
      obtain ⟨hres_e, hcal_sp⟩ := haux_pre e (.head _) he_aux
      have hcg1 : CoreGood cS₀ cs1 := hgood_root.sub (fun cl hcl => hsub cl (by simp [hcl]))
      have hall_ci : cS₀.allowedTop "Ingress::get_ci" [x_aux] h :=
        hgood_root.allowedTop (hsub _ (by simp))
      obtain ⟨ci, hfind_ci, hci_rep⟩ := hlf₀.getCI x_aux p1 h m1 cs1 e.addr ev_ci hall_ci hres_e hcg1 ha_rep
      rcases hci_rep with ⟨ci_v, hld_ci, hci_v⟩
      rw [ld_ci] at hld_ci; injection hld_ci with hveq
      have e1 := ev_ci.heap_extends
      have e2 := ev_aeq.heap_extends
      have e3 := ev_lus.heap_extends
      have e4 := ev_lsp.heap_extends
      have e_nil : Heap.Extends m4 (m4 ++ [Value.construct addrListEnum "Nil" []]) := Heap.Extends.snoc _ _
      have e_cons : Heap.Extends (m4 ++ [Value.construct addrListEnum "Nil" []])
          ((m4 ++ [Value.construct addrListEnum "Nil" []]) ++
            [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m4.length]]) :=
        Heap.Extends.snoc _ _
      have e_seg : Heap.Extends ((m4 ++ [Value.construct addrListEnum "Nil" []]) ++
          [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m4.length]]) m5 := by
        cases hseg with
        | n0 _ _ _ _ _ _ ev_asl _ ev_cg _ => exact ev_asl.heap_extends.trans ev_cg.heap_extends
        | other _ _ hh5 _ => subst hh5; exact Heap.Extends.refl _
      have e02 := e1.trans e2
      have e03 := e02.trans e3
      have e04 := e03.trans e4
      have e0cons := e04.trans (e_nil.trans e_cons)
      have e05 := e0cons.trans e_seg
      have hhere : ModeledAuxEntryOut WsGoal cS₀ B memberNames lps nP (members.map ModeledMemberData.nIdx)
          resSort fvsP ((List.range memberNames.length).map fun m => .fvar (nP + m) (Γ_root (nP + m))) e := by
        match hci_v with
        | .induct (cv := cvC) (caps := capsC) hv_ci hcounts_ci hkey_ci =>
          injection hveq with _ _ hargs
          injection hargs with hnl_eq hargs; injection hargs with _ hargs
          injection hargs with hnp_eq hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with hblk_eq hargs; injection hargs with hidx_eq _
          subst hnl_eq hnp_eq hblk_eq hidx_eq
          obtain ⟨nPc, nIc, nCc, hnp_f, _, _, hnp_lt, _, _⟩ := hcounts_ci
          subst hnp_f
          obtain ⟨bCblk, iv_a, hbCblk, hiv_eq, hcvC_key⟩ := hkey_ci
          subst hiv_eq
          have hC_name : cvC.name = cS₀.κ (ixAddr e.addr) := env_find_ind_name hfind_ci
          have ha_iprj : ixAddr e.addr = iprjAddr (ixAddr bCblk) (ZMod.val iv_a) :=
            scopedKey_inj hef₀ hres_e (hC_name.symm.trans hcvC_key)
          obtain ⟨hba_eq, _⟩ := Lib.address_eq_spec ev_aeq hbCblk
            (Bytes.repAddressRef_heapMono₂ addrTy (hext.trans e1) hb₀_rep)
          have hblk_ne : ixAddr bCblk ≠ B := by
            intro hEq
            have hb_eq : bCblk = b₀ := Claim.ixAddr_injective (hEq.trans hb₀.symm)
            simp [hb_eq] at hba_eq
          have hus_m2 := repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e02 hus_heap
          obtain ⟨hus_len_f, hm3⟩ := klevelList_length_spec ev_lus hus_m2
          have hus_lt39 : us_heap.length < 2 ^ 39 :=
            RomBound.bounded_length_lt hgood_root.bounded
              (c := { name := Obs.Names.«Lists::length<&KernelTypes::KLevelNode>», args := [x_us], heap := m2 })
              (hsub _ (by simp)) (List.mem_cons_self ..) hus_m2
          have hus_heq_len : e.us.length = us_heap.length := lvEqList_length hus_eq
          have hus_len : e.us.length = cvC.levelParams.length :=
            nat_eq_of_field_eq_bounded (by omega) (by have := hv_ci.2.1; omega)
              (by rw [hus_heq_len, ← hus_len_f, hv_ci.1])
          have hsp_m3 := repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e03 hsp_rep
          obtain ⟨hsp_len_f, hm4⟩ := kexprList_length_spec ev_lsp hsp_m3
          have hsp_lt39 : e.sp.length < 2 ^ 39 :=
            RomBound.bounded_length_lt hgood_root.bounded
              (c := { name := Obs.Names.«Lists::length<&KernelTypes::KExprNode>», args := [x_sp], heap := m3 })
              (hsub _ (by simp)) (List.mem_cons_self ..) hsp_m3
          have hsp_len : e.sp.length = nPc :=
            nat_eq_of_field_eq_bounded (by omega) (by omega) hsp_len_f.symm
          have hsp_fv : ∀ s ∈ e.sp, s.fvarsBelow nP := fun s hs => by
            obtain ⟨_, htm_s⟩ := repList_mem hsp_rep hs
            exact tm_fvarsBelow htm_s
          obtain ⟨cm_ir0, b_ir0, i_ir0, hcm_ir0, hb_ir0, hir0_eq, hcm_ir0_info⟩ :=
            hlf₀.inductRecord x_aux p1 h m1 cs1 e.addr _ _ _ _ _ _ _ _
              ev_ci hall_ci hres_e hcg1.raw ha_rep ld_ci
          have hne_quot_e : cS₀.κ (ixAddr e.addr) ≠ Ix.Kernel.quotName :=
            hcont₀.ind_ne_quot hcm_ir0 hcm_ir0_info
          have hb_ir_eq : b_ir0 = bCblk :=
            Bytes.repAddressRef_inj U32.Goldilocks.compatible hb_ir0 hbCblk
          have hi_ir_eq : i_ir0 = iv_a := (Value.field.inj hir0_eq).symm
          have ha_rec_e : ∃ cmC, Ix.Cert.recordAt cS₀.E (ixAddr e.addr) = some cmC ∧
              cmC.info = .iPrj ⟨(ZMod.val iv_a).toUInt64, ixAddr bCblk⟩ ∧
              ZMod.val iv_a < UInt64.size :=
            ⟨cm_ir0, hcm_ir0, by rw [← hb_ir_eq, ← hi_ir_eq]; exact hcm_ir0_info,
              Nat.lt_trans (ZMod.val_lt iv_a) (by decide)⟩
          refine ⟨bCblk, ZMod.val iv_a, cvC, capsC, nPc, nIc, hfind_ci, hne_quot_e, ha_iprj,
            ha_rec_e, hblk_ne,
            hus_len, hsp_len, hsp_fv, fun haidx0 => ?_⟩
          cases hseg with
          | other hne _ _ _ =>
            exfalso
            have hv0 : iv_a = 0 := by
              have := ZMod.natCast_zmod_val iv_a
              rw [haidx0, Nat.cast_zero] at this; exact this.symm
            exact hne (congrArg Value.field hv0)
          | n0 v_pargs m_asl cs_asl v_hi cs_cg _ ev_asl op_hi ev_cg hc_s =>
            subst hc_s
            have hblocks_cons : RepList addrListEnum (Bytes.RepAddressRef addrTy)
                ((m4 ++ [Value.construct addrListEnum "Nil" []]) ++
                  [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m4.length]])
                [b₀] (.ptr (.enum addrListEnum) (m4 ++ [Value.construct addrListEnum "Nil" []]).length) := by
              have hnil_cell : (m4 ++ [Value.construct addrListEnum "Nil" []])[m4.length]? =
                  some (Value.construct addrListEnum "Nil" []) := by simp [addrListEnum]
              have hcons_cell :
                  ((m4 ++ [Value.construct addrListEnum "Nil" []]) ++
                    [Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m4.length]])[
                      (m4 ++ [Value.construct addrListEnum "Nil" []]).length]? =
                  some (Value.construct addrListEnum "Cons" [x_block, .ptr (.enum addrListEnum) m4.length]) := by
                simp [addrListEnum]
              exact .cons hcons_cell (Bytes.repAddressRef_heapMono₂ addrTy (hext.trans e0cons) hb₀_rep)
                (.nil (e_cons.getElem?_eq hnil_cell))
            have hroot_ct := root_hconst_transfer ht₁ htR hb₀ hpeer hraw hgoodR hscopeR hκ_off_mems hblocks_cons
            let holes0 : List KExpr := (List.range memberNames.length).map fun m => .fvar (nP + m) (Γ_root (nP + m))
            have hbd_asl : IxVM.Consistency.Bounded cs_asl :=
              bounded_sub hgood_root.bounded (fun cl hcl => hsub cl (by simp [hcl]))
            have hpArgs_rep := abstract_sp_list_spec (κ_src := cS₁.κ) (κ_dst := cS₀.κ)
              (bBlk := b₀) (grpNames := memberNames) (us_k := lps.map .param) (us_rep := lps.map .param)
              (ds := fvsP) (holes := holes0) (n_params := nP) (n_holes := memberNames.length)
              (Γ_ph := Γ_ph) (Γ_dst := Γ_root)
              (fun _ => rfl) rfl (fun i hi => by rw [← hb₀] at hκ₁_mems; exact hκ₁_mems i hi)
              hmem_nodup hfvsP_len (by simp [holes0]) hfvsP_eq (fun m hm => by simp [holes0, hm])
              hnP_lt hnh_lt hroot_hi_lt hroot_gi hroot_ct hroot_pa
              (Heap.Extends.refl _) hbd_asl (fun cl hcl => hsub cl (by simp [hcl]))
              (Bytes.repAddressRef_heapMono₂ addrTy (hext.trans e0cons) hb₀_rep)
              (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (hext.trans e0cons) hpl_rep)
              hcal_sp
              (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e0cons hsp_rep)
              (by simpa [hmem_len] using ev_asl)
            let S : PosShared := {
              cS₀ := cS₀, b₀ := b₀, memberNames := memberNames, nP := nP,
              nIdxs := members.map ModeledMemberData.nIdx, resSort := resSort,
              rootTargets := rootHoleTargets memberNames (lps.map .param) nP,
              wsGoal := WsGoal, addrOk := addrOk, Γ_root := Γ_root,
              d₀ := d₀, x_rc := x_rc, x_block := x_block,
              x_blocks := .ptr (.enum addrListEnum) (m4 ++ [Value.construct addrListEnum "Nil" []]).length,
              x_derived := x_derived, x_lvl0 := x_lvl0, x_types_root := x_types_root,
              x_root_ars := x_root_ars, x_root_vals := x_root_vals,
              h_root := h_root, cs_root := cs_root,
              hnIdx_len := by simp [hmem_len],
              hnIdx_lt := fun ni hni => by
                rcases List.mem_map.mp hni with ⟨M', hM', rfl⟩; exact hnIdx_lt M' hM',
              hd₀_le := hd₀_le, hnP_lt := hnP_lt, hroot_hi_lt := hroot_hi_lt,
              hfresh_mems := hfresh_mems, hfresh_κ₀ := hfresh_κ₀,
              haddrOk_κ₀ := haddrOk_κ₀, haddrOk_mems := haddrOk_mems,
              hwt := fun hext' => hwt (hrc.mono hext'),
              hroot_targets_len := by simp [rootHoleTargets],
              hroot_targets_addrIn := rootHoleTargets_addrIn haddrOk_mems,
              hef₀ := hef₀, hlf₀ := hlf₀, hcont₀ := hcont₀, hgood_root := hgood_root,
              hrc := hrc, hb₀ := hb₀_rep, hlvl0 := hlvl0, hty_root := hty_root,
              hlen_root := hlen_root, hsc_root := hsc_root, hars_root := hars_root,
              hvals_root := hvals_root }
            have hvhi : v_hi = .field ((nP + memberNames.length : Nat) : F) := by
              rw [hmem_len] at op_hi; exact evalBinOp_add_nat nP memberNames.length op_hi
            subst hvhi
            have hroot_hi_eq : S.rootCtx.hi = nP + memberNames.length := by
              simp [S, PosShared.rootCtx, ModeledPosCtx.hi, ModeledPosCtx.totalHoles, ModeledPosCtx.k]
            have e_to_cg := (hext.trans e0cons).trans ev_asl.heap_extends
            have e_ci_cg : Heap.Extends m1 m_asl :=
              (e2.trans (e3.trans (e4.trans (e_nil.trans e_cons)))).trans ev_asl.heap_extends
            obtain ⟨cm_ir, b_ir, i_ir, hcm_ir, hb_ir, _, hcm_ir_info⟩ :=
              hlf₀.inductRecord x_aux p1 h m1 cs1 e.addr _ _ _ _ _ _ _ _
                ev_ci hall_ci hres_e hcg1.raw ha_rep ld_ci
            have hbir_eq : ixAddr b_ir = ixAddr bCblk := repAddressRef_ixAddr_unique hb_ir hbCblk
            have hhas_mem : ∃ i cm ip cv caps,
                cS₀.env.find? (cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) ∧
                Ix.Cert.recordAt cS₀.E (iprjAddr (ixAddr bCblk) i) = some cm ∧
                cm.info = .iPrj ip ∧ ip.block = ixAddr bCblk :=
              ⟨ZMod.val iv_a, cm_ir, ⟨(ZMod.val i_ir).toUInt64, ixAddr b_ir⟩, cvC, capsC,
                by rwa [← ha_iprj], by rwa [← ha_iprj], hcm_ir_info, hbir_eq⟩
            obtain ⟨c_sp_ex, hc_sp_len, hc_sp_eq_raw, hc_sp_addr, hc_sp_rep⟩ :=
              aux_sp_to_tmOExact ht₁ hκ_off_mems haddrOk_κ₀ haddrOk_mems hsp_rep
            let pArgs_abs := e.sp.map fun s => uReplaceFVars (uNestKeyMap fvsP holes0)
              (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP s)
            have hc_sp_eq : ∀ i < pArgs_abs.length, ExprEqPW
                (substHolesConcrete S.rootCtx.nP S.rootCtx.hi S.rootTargets 0 0 (pArgs_abs.getD i (.sort .zero)))
                (c_sp_ex.getD i (.sort .zero)) := by
              intro i hi
              have hi_sp : i < e.sp.length := by simpa [pArgs_abs] using hi
              have hget_pa : pArgs_abs.getD i (.sort .zero) =
                  uReplaceFVars (uNestKeyMap fvsP holes0)
                    (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP (e.sp.getD i (.sort .zero))) := by
                simp [pArgs_abs, List.getD_eq_getElem?_getD, hi_sp]
              rw [hget_pa]
              have hs_fv : (e.sp.getD i (.sort .zero)).fvarsBelow nP := by
                have hget_s : e.sp.getD i (.sort .zero) = e.sp[i] := by simp [List.getD_eq_getElem?_getD, hi_sp]
                rw [hget_s]; exact hsp_fv _ (List.getElem_mem hi_sp)
              have hsub_eq := substHolesConcrete_uNestAbs_eq (memberNames := memberNames)
                (us := lps.map .param) (holes0 := holes0)
                (by simp [holes0]) hfvsP_len
                (fun p hp => ⟨Γ_root p, hfvsP_eq p hp⟩)
                (fun m hm => ⟨Γ_root (nP + m), by simp [holes0, hm]⟩) 0 _ hs_fv
              have hhi_eq : S.rootCtx.hi = nP + memberNames.length := hroot_hi_eq
              rw [hhi_eq]
              dsimp only [S, PosShared.rootCtx]
              rw [hsub_eq]
              exact hc_sp_eq_raw i hi_sp
            obtain ⟨ak, cb_g, ms_g, _, blkBytes_g, cIdxs, instTys, _, hak_pos, hak_le_g, _,
                hhash_g, haddr_g, hde_g, hcb_g_rec, hcb_g_info, hprefix_g,
                hnodup_g, hc_len, ht_len, _, hrec_g, hinf_grp, hcont_mems⟩ :=
              (pos_mutual_all S cs_cg.length).2.2.1 (Nat.le_refl _) e_to_cg
                (fun cl hcl => hsub cl (by simp [hcl]))
                (CtxState.root S e_to_cg) hhas_mem
                (Bytes.repAddressRef_heapMono₂ addrTy e_ci_cg hbCblk)
                (by rw [hroot_hi_eq]; exact hpArgs_rep)
                (by simpa [pArgs_abs] using hc_sp_len) hc_sp_eq hc_sp_addr
                (tmOExactList_mono (e0cons.trans ev_asl.heap_extends) hc_sp_rep)
                ⟨us_heap, repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂
                  (e0cons.trans ev_asl.heap_extends) hus_heap, hus_eq⟩
                (by rw [hroot_hi_eq]; simpa [S, List.length_append] using ev_cg)
            obtain ⟨ind0_g, hind0_g⟩ := (hprefix_g 0 (by omega)).mpr hak_pos
            have hcaps0 := (hrec_g 0 hak_pos).2.1 ind0_g cvC capsC hind0_g (by rwa [← haidx0, ← ha_iprj])
            have hcaps0_all : capsC.all = ((List.range ak).map fun m => cS₀.κ (iprjAddr (ixAddr bCblk) m)) :=
              hcaps0.1
            have hcaps0_np : capsC.nparams = e.sp.length := by
              rw [hcaps0.2.1, hsp_len]
              obtain ⟨rawB', _, cm', _, _, _, b_r', iv_r', hh_cm', ha_cm', hde_cm', _,
                  _, _, _, _, hb_r', hiv_r_eq', _, hcm'_info, _, _⟩ :=
                Ingress.inductRecord_raw_of_get_ci ev_ci hcg1.bounded ha_rep ld_ci
              have hbr'_eq : ixAddr b_r' = ixAddr bCblk := repAddressRef_ixAddr_unique hb_r' hbCblk
              have hiv'_val : (ZMod.val iv_r').toUInt64.toNat = 0 := by
                have heq : iv_r' = iv_a := Value.field.inj hiv_r_eq'.symm
                rw [heq, haidx0]; decide
              obtain ⟨_, rawB, c_raw, _, hh_r, ha_r, hde_r, _, _, _, hraw_res⟩ :=
                Ingress.get_ci_spec hcg1.bounded ha_rep ev_ci
              have hcm_eq : c_raw = cm' := by
                have hbr : rawB = rawB' := by
                  by_contra hne
                  exact hcg1.noCollision (.inl ⟨ixAddr e.addr, rawB', rawB,
                    .inr (.inr ⟨hh_cm', ha_cm'⟩), hh_r, hne, ha_r⟩)
                rw [hbr, hde_cm'] at hde_r
                exact (Except.ok.inj hde_r).symm
              subst hcm_eq
              rw [Ingress.GetCIRawResult, hcm'_info] at hraw_res
              obtain ⟨_, blkB, cb_r, ms_r, ind_r, v_r, hh_b, ha_b, hde_b, _, hcb_r_info, hind_r, hld_r, hraw_i⟩ :=
                hraw_res
              have hcb_r_eq : cb_r = cb_g := by
                have hbb : blkB = blkBytes_g := by
                  by_contra hne
                  exact hgood_root.noCollision (.inl ⟨ixAddr bCblk, blkBytes_g, blkB,
                    .inr (.inr ⟨hhash_g, haddr_g⟩),
                    hashed_mono (fun cl hcl => hsub cl (by simp [hcl])) hh_b, hne,
                    ha_b.trans hbr'_eq⟩)
                rw [hbb, hde_g] at hde_b
                exact (Except.ok.inj hde_b).symm
              subst hcb_r_eq
              have hms_r_eq : ms_r = ms_g := Ixon.ConstantInfo.muts.inj (hcb_r_info.symm.trans hcb_g_info)
              subst hms_r_eq
              rw [hiv'_val, Array.getElem?_toList] at hind_r
              have hind_r_eq : ind_r = ind0_g := Ixon.MutConst.indc.inj (Option.some.inj (hind_r.symm.trans hind0_g))
              subst hind_r_eq
              obtain ⟨_, hnp_ind_lt, _, _, _, _, _, _, _, _, hv_r_eq, _⟩ := hraw_i
              rw [ld_ci] at hld_r
              injection hld_r with hv_eq
              rw [hv_r_eq] at hv_eq
              injection hv_eq with _ _ hargs_eq
              injection hargs_eq with _ hargs_eq; injection hargs_eq with _ hargs_eq
              injection hargs_eq with hnp_eq_f _
              exact (nat_eq_of_field_eq_bounded (by omega) (by omega) hnp_eq_f).symm
            have hgrp0 : ((List.range ak).map fun m => cS₀.κ (iprjAddr (ixAddr bCblk) m)).getD 0 default =
                cS₀.κ (ixAddr e.addr) := by
              rw [List.getD_eq_getElem?_getD]; simp [hak_pos, ha_iprj, haidx0]
            have hpArgs_ok : ∀ d ∈ (e.sp.map fun s => uReplaceFVars (uNestKeyMap fvsP holes0)
                (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP s)),
                d.looseBVarsBounded 0 = true ∧ d.fvarsBelow (nP + memberNames.length) ∧
                exprMemberFree memberNames d = true := by
              intro d hd
              obtain ⟨_, htm_d⟩ := repList_mem hpArgs_rep hd
              exact ⟨tm_looseBVarsBounded htm_d, tm_fvarsBelow htm_d, tm_exprMemberFree hfresh_κ₀ htm_d⟩
            exact ⟨ak, cIdxs, instTys, hak_pos, hnodup_g, hcaps0_all, hcaps0_np, hc_len, ht_len, hgrp0, hpArgs_ok,
              by simpa [hroot_hi_eq] using hinf_grp,
              fun c hc => hcont_mems S.rootCtx rfl c hc⟩
        | .axio _ | .opaq _ | .defn _ _ | .thm _ _ | .quot _ _ | .ctor _ _ _ _ _
        | .recr _ _ _ _ _ _ _ _ _ _ _ => simp [kciEnum] at hveq
      have hrec := ih (hext.trans e05) (fun cl hcl => hsub cl (by simp [hcl]))
        (fun x hx => haux_pre x (.tail _ hx))
        (repList_heapMono₂ derivedEntryListEnum (R := AuxDerivedEntryRep cS₁.κ nP Γ_ph)
          (fun _ _ _ _ ext r => auxDerivedEntryRep_heapMono₂ ext r) e05 hrest_rep) ev_rec
      dsimp only
      intro x hx hx_aux
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hhere
      · exact hrec x hx hx_aux

/-- Headline Pass-3 positivity inversion from `ModeledBlockInfoOut` (no assumption on `x_derived`):
builds the root hole context `(fvsP, holes0, Γ_root)` via `build_root_holes_spec` and proves
`ModeledCtorPosOut` for every constructor of every block member, while returning the Pass-4
`check_aux_members` state (`m_brh`, `m_pc`, `x_derived`, `Γ_root`, `holes0`) ready for
`check_aux_members_spec`. -/
theorem modeled_block_pass3_of_info_obs {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {WsGoal : KExpr → KExpr → Prop} {addrOk : _root_.Address → Prop}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData} {xrc xb : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    {cb : Ixon.Constant} {msB : Array Ixon.MutConst} {ind₀ : Ixon.Inductive}
    {as_t : List Bytes.Address} {resSort : KLevel} {off : Nat}
    {isortss : List (List KLevel)} {sortsss : List (List (List KLevel))}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hmem_keyOf : ∀ i < memberNames.length, memberNames[i]? = some (Core.keyOf cS₀.t (iprjAddr B i)))
    (hmem_nodup : memberNames.Nodup)
    (hlps : lps = List.range lps.length)
    (hnP_lt : nP < 72057594037927936)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hroot_hi_lt : nP + memberNames.length < 144115188075855872)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ M ∈ members, ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T)
    (hwt : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : KExpr},
      RCRep cS₀.t cS₀.lim h_w xrc →
      (∀ cl ∈ cs_w, cl ∈ cs) →
      TmOExact (Core.keyOf cS₀.t) h_w E xty →
      AddrIn addrOk (Core.keyOf cS₀.t) E →
      ObsFn W "KernelCheck::whnf_tele" [xrc, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : KExpr, WsGoal E ws ∧ TmOExact (Core.keyOf cS₀.t) h_w' ws r)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ unresolvedKey → ProjPermitted cS₁.κ a →
      cS₀.κ a = cS₁.κ a ∧ ProjPermitted cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hcont₀ : InstalledContFacts cS₀) (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood : CoreGood cS₀ cs) (hgoodR : Good cR.toCtx cs)
    (hscopeR : RawRecordCoverage cR cs)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs members)
    (hlps_mems : ∀ M ∈ members, M.cv.levelParams = lps)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hinfo : ModeledBlockInfoOut cS₀.env cS₁.env cS₀.t B memberNames lps nP members
      cS₀.κ cS₀.lim xrc xb h h' cs cb msB ind₀ as_t resSort off isortss sortsss) :
    ∃ (M₀ : ModeledMemberData) (fvsP : List KExpr) (rest₀ : KExpr) (Γ_root : Nat → KExpr)
      (holes0 : List KExpr) (d₀ : Nat)
      (x_lvl0 x_derived x_param_lvls x_types_root x_root_ars x_root_vals r_au : SourceValue F)
      (m_brh m_pc : Heap F) (cs_au : List (Call F)),
      members[0]? = some M₀ ∧
      openPisAtFvars nP M₀.cvA.type 0 = some (fvsP, rest₀) ∧
      fvsP.length = nP ∧
      (∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p))) ∧
      holes0 = (List.range memberNames.length).map (fun m => .fvar (nP + m) (Γ_root (nP + m))) ∧
      (∀ m < members.length, ∃ M, members[m]? = some M ∧
        uInstPisWith fvsP M.cvA.type = some (Γ_root (nP + m))) ∧
      (∀ mIdx < members.length, ∃ M, members[mIdx]? = some M ∧
        ∀ j < M.ctors.length, ∃ c cA, M.ctors[j]? = some c ∧ M.ctorsA[j]? = some cA ∧
          ModeledCtorPosOut WsGoal cS₀.env memberNames lps nP (members.map ModeledMemberData.nIdx)
            resSort fvsP holes0 mIdx c cA) ∧
      d₀ ≤ nP ∧
      Heap.Extends m_brh m_pc ∧
      (∀ cl ∈ cs_au, cl ∈ cs) ∧
      RCRep cS₀.t cS₀.lim m_brh xrc ∧
      Bytes.RepAddressRef addrTy m_brh b₀ xb ∧
      RepKLevelList m_brh (lps.map .param) x_param_lvls ∧
      RepKLevel m_brh resSort x_lvl0 ∧
      TypesRep cS₀.κ Γ_root m_brh (nP + memberNames.length) x_types_root ∧
      RepList kexprListEnum (fun _ _ _ => True) m_brh
        (List.replicate (nP + memberNames.length - d₀) ()) x_types_root ∧
      GhostScoped Γ_root (nP + memberNames.length) ∧
      RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m_brh
        (members.map ModeledMemberData.nIdx).reverse x_root_ars ∧
      RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) m_brh
        (rootHoleTargets memberNames (lps.map .param) nP).reverse x_root_vals ∧
      ObsFn W "KernelModeled::check_aux_members"
        [xrc, xb, x_derived, .field (nP : F), .field (members.length : F),
          x_param_lvls, x_derived, x_lvl0, x_types_root, x_root_ars, x_root_vals]
        m_pc r_au h' cs_au := by
  obtain ⟨x_ta, x_lvl0, x_ptypes, _, x_derived, x_param_lvls,
      x_types_root, x_root_ars, x_root_vals,
      m_pt, m_pa, m_bo, m_nw, m_pl, m_n1, m_n2, m_brh, m_pc,
      cs_bo, cs_nw, cs_brh, cs_pc, cs_au, fvsP, rest₀, ΓP, M₀, r_pc, r_au,
      hM0, e_h_pt, e_pt_pa, e_pa_bo, e_bo_nw, e_nw_pl, e_pl_n1, e_n1_n2, e_n2_brh, e_brh_pc, _,
      _, _, hsub_brh, hsub_pc, hsub_au, hrc_nw, ⟨b_pa, hb_pa_ix, hb_pa_rep⟩,
      hta_nw, hlvl0_nw, hpl_pl, hm_n1, hm_n2, hopP, hΓP, htyP_nw, hscP, _, _,
      ev_brh, ev_pc, ev_au⟩ := hinfo.sub_obs
  have hb_pa_eq : b_pa = b₀ := Claim.ixAddr_injective (hb_pa_ix.trans hb₀.symm)
  subst hb_pa_eq
  have e_pa_nw := e_pa_bo.trans e_bo_nw
  have e_nw_n2 := e_nw_pl.trans (e_pl_n1.trans e_n1_n2)
  have e_nw_brh := e_nw_n2.trans e_n2_brh
  have e_pl_brh := (e_pl_n1.trans e_n1_n2).trans e_n2_brh
  have hta_len : as_t.length = members.length := hinfo.as_t_len.trans hinfo.ms_size
  have hnil_ars : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m_n2 []
      (.ptr (.enum fieldListEnum) m_pl.length) := by
    have hcell : m_n1[m_pl.length]? = some (.construct fieldListEnum "Nil" []) := by
      rw [hm_n1]; simp [fieldListEnum]
    exact .nil (e_n1_n2.getElem?_eq hcell)
  have hnil_vals : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) m_n2 []
      (.ptr (.enum kexprListEnum) m_n1.length) := by
    rw [hm_n2]; exact .nil (by simp [kexprListEnum])
  obtain ⟨Γ_root, x_rt', x_ra', x_rv', htup_brh, hΓ_root_below, hΓ_root_mems,
      hty_root_m, hsc_root_m, hars_root_m, hvals_root_m⟩ :=
    build_root_holes_spec hmem_len (by simpa [hb₀] using hmem_keyOf) hlps hlps_mems hnP_lt (by rwa [hmem_len])
      hmload as_t 0 [] [] ΓP
      (by omega) (fun t_idx a ha => by rw [Nat.zero_add, hb₀]; exact hinfo.as_t_iprj t_idx a ha)
      (fun _ _ => rfl) (bounded_sub hgood.bounded hsub_brh) hsub_brh
      (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e_pl_n1.trans e_n1_n2) hpl_pl)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_nw_n2 hta_nw)
      (by simpa using htyP_nw.mono e_nw_n2) (by simpa using hscP) hnil_ars hnil_vals ev_brh
  injection htup_brh with hl; injection hl with hxrt hl; injection hl with hxra hl
  injection hl with hxrv _; subst hxrt hxra hxrv
  obtain ⟨d₀, hd₀_le, hlenP_nw⟩ := typesRep_to_len htyP_nw
  have hlen_root_m : RepList kexprListEnum (fun _ _ _ => True) m_brh
      (List.replicate (nP + memberNames.length - d₀) ()) x_types_root := by
    have h0 := build_root_holes_typesLen hd₀_le as_t 0
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_nw_n2 hta_nw)
      (by simpa using typesLen_mono e_nw_n2 hlenP_nw) ev_brh
    simpa [hta_len, hmem_len] using h0
  obtain ⟨hfvsP_len, hfvsP_sh⟩ := openPisAtFvars_fvar_shape nP 0 hopP
  have hfvsP_eq_P : ∀ p < nP, fvsP[p]? = some (.fvar p (ΓP p)) := by
    intro p hp
    obtain ⟨ty, hty⟩ := hfvsP_sh p hp
    obtain ⟨fv, hfv, hΓp⟩ := hΓP p hp
    rw [Nat.zero_add] at hty
    rw [hty] at hfv; injection hfv with hfv_eq; subst hfv_eq
    rw [hΓp]; exact hty
  have hfvsP_eq : ∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p)) := by
    intro p hp
    rw [hΓ_root_below p (by omega)]; exact hfvsP_eq_P p hp
  have hfvsP_map : fvsP = (List.range nP).map fun p => .fvar p (ΓP p) := by
    apply List.ext_getElem (by simp [hfvsP_len])
    intro p hp1 hp2
    have hp : p < nP := by omega
    have h1 := hfvsP_eq_P p hp
    rw [List.getElem?_eq_getElem hp1] at h1
    injection h1 with h2; simp [h2]
  have hty_root : TypesRep cS₀.κ Γ_root m_brh (nP + memberNames.length) x_types_root := by
    rwa [← hmem_len]
  have hsc_root : GhostScoped Γ_root (nP + memberNames.length) := by
    rwa [← hmem_len]
  have hars_root : RepList fieldListEnum (fun _ (n : Nat) v => v = .field (n : F)) m_brh
      (members.map ModeledMemberData.nIdx).reverse x_root_ars := by
    simpa using hars_root_m
  have hvals_root : RepList kexprListEnum (TmOExact (Core.keyOf cS₀.t)) m_brh
      (rootHoleTargets memberNames (lps.map .param) nP).reverse x_root_vals := by
    simpa using hvals_root_m
  have hg2_all : ∀ mIdx < members.length, ∀ M, members[mIdx]? = some M →
      ∀ j < M.ctors.length, ∃ cA canon,
        M.ctorsA[j]? = some cA ∧
        uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
        uNestOcc memberNames 0 0 canon = false := by
    intro mIdx hm M hM j hj
    obtain ⟨_, M', _, _, _, _, hM', _, _, _, hshape⟩ := hinfo.members_out mIdx hm
    rw [hM] at hM'; injection hM' with hMeq; subst hMeq
    obtain ⟨_, cA, _, _, hcA, _, hcs⟩ := hshape.ctors_out j hj
    obtain ⟨canon, hcanon, hocc⟩ := hcs.canon_g2
    exact ⟨cA, canon, hcA, hcanon, hocc⟩
  have hpass3 := peers_check_pos_spec ht₁ htR hb₀ hmem_len hmem_nodup hlps hd₀_le hnP_lt hnh_lt
    hroot_hi_lt hnIdx_lt hnCtors_lt hnF_lt hfvsP_len hfvsP_eq hfresh_mems hfresh_κ₀
    haddrOk_κ₀ haddrOk_mems hwt hκ₁_mems
    hκ_off_mems hproj_transfer hef₀ hlf₀ hcont₀ hraw hpeer hgood hgoodR hscopeR hmload
    hlps_ctors hg2_all (hrc_nw.mono e_nw_brh)
    (Bytes.repAddressRef_heapMono₂ addrTy (e_pa_nw.trans e_nw_brh) hb_pa_rep)
    (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e_pl_brh hpl_pl)
    (repKLevel_heapMono₂ e_nw_brh hlvl0_nw) hty_root hlen_root_m hsc_root hars_root hvals_root
    as_t 0 (by omega) (fun t_idx a ha => by rw [Nat.zero_add]; exact hinfo.as_t_iprj t_idx a ha)
    (Heap.Extends.refl m_brh) hsub_pc
    (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_nw_brh hta_nw) ev_pc
  refine ⟨M₀, fvsP, rest₀, Γ_root,
    (List.range memberNames.length).map (fun m => .fvar (nP + m) (Γ_root (nP + m))), d₀,
    x_lvl0, x_derived, x_param_lvls, x_types_root, x_root_ars, x_root_vals, r_au, m_brh, m_pc, cs_au,
    hM0, hopP, hfvsP_len, hfvsP_eq, rfl, ?_, fun mIdx hm => hpass3 mIdx (Nat.zero_le _) hm,
    hd₀_le, e_brh_pc, hsub_au, hrc_nw.mono e_nw_brh,
    Bytes.repAddressRef_heapMono₂ addrTy (e_pa_nw.trans e_nw_brh) hb_pa_rep,
    repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e_pl_brh hpl_pl,
    repKLevel_heapMono₂ e_nw_brh hlvl0_nw, hty_root, hlen_root_m, hsc_root, hars_root, hvals_root, ev_au⟩
  intro m hm
  obtain ⟨M, hM, hinst⟩ := hΓ_root_mems m (by omega)
  rw [Nat.zero_add] at hM
  rw [Nat.add_zero] at hinst
  exact ⟨M, hM, by rw [hfvsP_map]; exact hinst⟩

/-- Headline combined Pass-3 + Pass-4 positivity & aux-seed inversion from `ModeledBlockInfoOut`
plus a representation of Pass-2's `x_derived` entries. -/
theorem modeled_block_pos_of_info_obs {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {WsGoal : KExpr → KExpr → Prop} {addrOk : _root_.Address → Prop}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData} {xrc xb : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    {cb : Ixon.Constant} {msB : Array Ixon.MutConst} {ind₀ : Ixon.Inductive}
    {as_t : List Bytes.Address} {resSort : KLevel} {off : Nat}
    {isortss : List (List KLevel)} {sortsss : List (List (List KLevel))}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hmem_keyOf : ∀ i < memberNames.length, memberNames[i]? = some (Core.keyOf cS₀.t (iprjAddr B i)))
    (hmem_nodup : memberNames.Nodup)
    (hlps : lps = List.range lps.length)
    (hnP_lt : nP < 72057594037927936)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hroot_hi_lt : nP + memberNames.length < 144115188075855872)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ M ∈ members, ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, KeyIn addrOk (Core.keyOf cS₀.t) T)
    (hwt : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : KExpr},
      RCRep cS₀.t cS₀.lim h_w xrc →
      (∀ cl ∈ cs_w, cl ∈ cs) →
      TmOExact (Core.keyOf cS₀.t) h_w E xty →
      AddrIn addrOk (Core.keyOf cS₀.t) E →
      ObsFn W "KernelCheck::whnf_tele" [xrc, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : KExpr, WsGoal E ws ∧ TmOExact (Core.keyOf cS₀.t) h_w' ws r)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ unresolvedKey → ProjPermitted cS₁.κ a →
      cS₀.κ a = cS₁.κ a ∧ ProjPermitted cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hcont₀ : InstalledContFacts cS₀) (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood : CoreGood cS₀ cs) (hgoodR : Good cR.toCtx cs)
    (hscopeR : RawRecordCoverage cR cs)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs members)
    (hlps_mems : ∀ M ∈ members, M.cv.levelParams = lps)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hinfo : ModeledBlockInfoOut cS₀.env cS₁.env cS₀.t B memberNames lps nP members
      cS₀.κ cS₀.lim xrc xb h h' cs cb msB ind₀ as_t resSort off isortss sortsss)
    (hderived_spec : ∀ x_derived m_brh m_pc,
      Heap.Extends m_brh m_pc →
      (∃ x_lvl0 x_param_lvls x_types_root x_root_ars x_root_vals r_au cs_au,
        ObsFn W "KernelModeled::check_aux_members"
          [xrc, xb, x_derived, .field (nP : F), .field (members.length : F),
            x_param_lvls, x_derived, x_lvl0, x_types_root, x_root_ars, x_root_vals]
          m_pc r_au h' cs_au) →
      ∃ entries : List AuxDerivedEntry,
        (∀ e ∈ entries, e.isAux = true →
          cS₀.κ (ixAddr e.addr) ≠ unresolvedKey ∧
          ∀ s ∈ e.sp, ConstsAtLevels memberNames (lps.map .param) s) ∧
        RepList derivedEntryListEnum (AuxDerivedEntryRep cS₁.κ nP (fun _ => .sort .zero))
          m_pc entries x_derived) :
    ∃ (M₀ : ModeledMemberData) (fvsP : List KExpr) (rest₀ : KExpr) (Γ_root : Nat → KExpr)
      (holes0 : List KExpr) (entries : List AuxDerivedEntry),
      members[0]? = some M₀ ∧
      openPisAtFvars nP M₀.cvA.type 0 = some (fvsP, rest₀) ∧
      fvsP.length = nP ∧
      (∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p))) ∧
      holes0 = (List.range memberNames.length).map (fun m => .fvar (nP + m) (Γ_root (nP + m))) ∧
      (∀ m < members.length, ∃ M, members[m]? = some M ∧
        uInstPisWith fvsP M.cvA.type = some (Γ_root (nP + m))) ∧
      (∀ mIdx < members.length, ∃ M, members[mIdx]? = some M ∧
        ∀ j < M.ctors.length, ∃ c cA, M.ctors[j]? = some c ∧ M.ctorsA[j]? = some cA ∧
          ModeledCtorPosOut WsGoal cS₀.env memberNames lps nP (members.map ModeledMemberData.nIdx)
            resSort fvsP holes0 mIdx c cA) ∧
      ∀ e ∈ entries, e.isAux = true →
        ModeledAuxEntryOut WsGoal cS₀ B memberNames lps nP (members.map ModeledMemberData.nIdx)
          resSort fvsP holes0 e := by
  obtain ⟨M₀, fvsP, rest₀, Γ_root, holes0, d₀, x_lvl0, x_derived, x_param_lvls,
      x_types_root, x_root_ars, x_root_vals, r_au, m_brh, m_pc, cs_au,
      hM0, hopP, hfvsP_len, hfvsP_eq, hholes0, hmems_inst, hpass3,
      hd₀_le, e_brh_pc, hsub_au, hrc_brh, hb₀_brh, hpl_brh, hlvl0_brh,
      hty_brh, hlen_brh, hsc_brh, hars_brh, hvals_brh, ev_au⟩ :=
    modeled_block_pass3_of_info_obs ht₁ htR hb₀ hmem_len hmem_keyOf hmem_nodup hlps hnP_lt hnh_lt
      hroot_hi_lt hnIdx_lt hnCtors_lt hnF_lt hfresh_mems hfresh_κ₀ haddrOk_κ₀ haddrOk_mems hwt
      hκ₁_mems hκ_off_mems
      hproj_transfer hef₀ hlf₀ hcont₀ hraw hpeer hgood hgoodR hscopeR hmload hlps_mems
      hlps_ctors hinfo
  obtain ⟨entries, hent_pre, hent_rep⟩ :=
    hderived_spec x_derived m_brh m_pc e_brh_pc
      ⟨x_lvl0, x_param_lvls, x_types_root, x_root_ars, x_root_vals, r_au, cs_au, ev_au⟩
  have hpass4 := check_aux_members_spec ht₁ htR hb₀ hmem_len hmem_nodup hd₀_le hnP_lt hnh_lt
    hroot_hi_lt hnIdx_lt hfvsP_len hfvsP_eq hfresh_mems hfresh_κ₀ haddrOk_κ₀ haddrOk_mems hwt
    hκ₁_mems hκ_off_mems
    hproj_transfer hef₀ hlf₀ hcont₀ hraw hpeer hgood hgoodR hscopeR
    hrc_brh hb₀_brh hpl_brh hlvl0_brh hty_brh hlen_brh hsc_brh hars_brh hvals_brh
    entries e_brh_pc hsub_au hent_pre hent_rep ev_au
  exact ⟨M₀, fvsP, rest₀, Γ_root, holes0, entries,
    hM0, hopP, hfvsP_len, hfvsP_eq, hholes0, hmems_inst, hpass3,
    fun e he haux => hholes0 ▸ hpass4 e he haux⟩

end IxVM.Refinement.Decl
