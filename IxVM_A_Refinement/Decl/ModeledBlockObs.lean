import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Decl.ModeledTele
import IxVM_A_Refinement.Decl.AuxRoot
import IxVM_A_Refinement.Decl.DeclSpecs
import IxVM_A_Refinement.Assembly.FamilyArm
import IxVM_A_Refinement.Assembly.NativeBlockCtorSpecs
import IxVM_A_Refinement.Callees.Modeled
import IxVM_A_Refinement.Claim.TopSeed
import IxVM_A_Refinement.Claim.TopDefn
import IxVM_A_Refinement.Levels.Spec
import IxVM_A_Refinement.Whnf.Scans
import IxVM_A.Obs.KernelModeled
import IxVM_A.Obs.KernelRoles
import IxCK.Kernel.Model.Inductives.Uniform.NativeBridge
import IxCK.Kernel.Verify.Inductives.StructBody

/-! # Pass-1, Gate-G2, and Projection-Eligibility Observation Inversions for Modeled Blocks

Inverts `KernelModeled::check_modeled_block_info` and its Pass-1 / Gate-G2 / projection-eligibility
callees into rules-tier kernel judgements (`ConstantValCheckJ`, `StructDomsShared`, `FieldSortsJ`,
`BlockFieldSortsJ`, `structCtorResidOk`, `uNestCanonCrest`/`uNestOcc = false`, `structProjBodies`,
`TowerHead`, `TowerO5`) together with the Pass-2 (`build_flat_originals`, `nested_walk`),
Pass-3 (`peers_check_pos`), and Pass-4 (`check_aux_members`) sub-observations. -/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Refinement.Core
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList repKLevel_heapMono₂)
open Ix.Kernel (Mode ConstantInfo ConstantVal Declaration Expr Level LevelParam BinderMeta
  IndCaps ProjTable ProjEntry Env EnvExt Key openPisAtFvars)
open Ix.Kernel.Rules (Red DefEq Infer)
open Ix.Kernel.Semantics (Judgements ConstantValRunJ ConstantValCheckJ FieldSortsJ StructDomsJ)
open Ix.Kernel.Model (rulesJ TowerO5)
open Ix.Kernel.Model.Uniform (exprMemberFree exprNoFvarIn)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1: Canonical Constructor Crests and `BlockFieldSortsJ` Mirrors -/

/-- Instantiate the leading `∀`-binders of `e` at `args`, in order. -/
def uInstPisWith {md : Mode} : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, .forallE _ body _ => uInstPisWith as (body.instantiate1 a)
  | _ :: _, _ => none

/-- Canonical parameter placeholder variables `fvar 0, ..., fvar (n - 1)`. -/
def uNestPhs {md : Mode} (n : Nat) : List (Expr md) :=
  (List.range n).map fun i => .fvar i (.sort .zero)

/-- `e` is a constant applied to exact placeholder variables `fvar b, ..., fvar (b + n - 1)`. -/
def uPhApp? {md : Mode} (b : Nat) : Expr md → Nat → Option (Key md × List Level)
  | .const c us, 0 => some (c, us)
  | .app f (.fvar j _), n + 1 => if j = b + n then uPhApp? b f n else none
  | _, _ => none

def uAppHole? {md : Mode} (f : Key md → List Level → Option (Expr md)) (b n : Nat) (e : Expr md) :
    Option (Expr md) :=
  (uPhApp? b e n).bind fun p => f p.1 p.2

/-- Whole-application pre-order replacement of `f`-matched constant applications. -/
def uReplaceApps {md : Mode} (f : Key md → List Level → Option (Expr md)) (b n : Nat) :
    Expr md → Expr md
  | .app a x => (uAppHole? f b n (.app a x)).getD (.app (uReplaceApps f b n a) (uReplaceApps f b n x))
  | .const c us => (uAppHole? f b n (.const c us)).getD (.const c us)
  | .lam t body m => .lam (uReplaceApps f b n t) (uReplaceApps f b n body) m
  | .forallE t body m => .forallE (uReplaceApps f b n t) (uReplaceApps f b n body) m
  | .letE t v body lm => .letE (uReplaceApps f b n t) (uReplaceApps f b n v) (uReplaceApps f b n body) lm
  | .proj s i x => .proj s i (uReplaceApps f b n x)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-- Whole free-variable replacement (annotations not descended). -/
def uReplaceFVars {md : Mode} (f : Nat → Option (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => (f i).getD (.fvar i ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (uReplaceFVars f a) (uReplaceFVars f b)
  | .lam t b m => .lam (uReplaceFVars f t) (uReplaceFVars f b) m
  | .forallE t b m => .forallE (uReplaceFVars f t) (uReplaceFVars f b) m
  | .letE t v b lm => .letE (uReplaceFVars f t) (uReplaceFVars f v) (uReplaceFVars f b) lm
  | .lit l => .lit l
  | .proj s i e => .proj s i (uReplaceFVars f e)

/-- Canonical whole-application substitution of group `names` at levels `us` over `n` params. -/
def uNestCanonSub {md : Mode} (names : List (Key md)) (us : List Level) (n : Nat) :
    Key md → List Level → Option (Expr md) :=
  fun c v => if v == us then (names.findIdx? (· == c)).map fun m => .fvar (n + m) (.sort .zero)
    else none

/-- Stored constructor type canonically abstracted at placeholder parameters `0 ..< n`. -/
def uNestCanonCrest {md : Mode} (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  (uInstPisWith (uNestPhs n) cty).map (uReplaceApps (uNestCanonSub names us n) 0 n)

/-- Key variable replacement: canonical params `0..|ds|-1` → `ds`, canonical holes → `holes`. -/
def uNestKeyMap {md : Mode} (ds holes : List (Expr md)) : Nat → Option (Expr md) :=
  fun i => if i < ds.length then ds[i]? else holes[i - ds.length]?

/-- Stored constructor type instantiated at key `(us, ds)` with frame holes `holes`. -/
def uNestCrest {md : Mode} (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  (uNestCanonCrest names us ds.length cty).map (uReplaceFVars (uNestKeyMap ds holes))

/-- Does `e` mention any member constant in `names` (including `.proj` struct names) or
any free variable `fvar i _` with `lo ≤ i < hi`? -/
def uNestOcc {md : Mode} (names : List (Key md)) (lo hi : Nat) : Expr md → Bool
  | .bvar _ | .sort _ | .lit _ => false
  | .const n _ => names.contains n
  | .fvar i _ => decide (lo ≤ i && i < hi)
  | .app f a => uNestOcc names lo hi f || uNestOcc names lo hi a
  | .lam t b _ | .forallE t b _ => uNestOcc names lo hi t || uNestOcc names lo hi b
  | .letE t v b _ => uNestOcc names lo hi t || uNestOcc names lo hi v || uNestOcc names lo hi b
  | .proj s _ e => names.contains s || uNestOcc names lo hi e

/-- Per-field universe bounds (enforced when `!isProp`) plus exact Gate G5
subsingleton tracking (`sub = true → ∀ j, Level.isZero u_j ∨ idxArgs.contains fv_j`). -/
def BlockFieldSortsJ {md : Mode} (J : Judgements md) (env : Env md) (isProp : Bool) (s : Level)
    (nP : Nat) (fvs idxArgs : List (Expr md)) (n : Nat) (sorts : List Level) (sub : Bool) : Prop :=
  sorts.length = n ∧
  ∀ i, i < n → ∃ (fv ty : Expr md) (u : Level),
    fvs[i]? = some fv ∧ sorts[i]? = some u ∧
    J.infer env (nP + i) fv.fvarTypeD ty ∧
    J.sort env (nP + i) ty u ∧
    (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ s) ∧
    (sub = true → Level.isZero u = true ∨ idxArgs.contains fv = true)

theorem BlockFieldSortsJ.of_fieldSortsJ {md : Mode} {J : Judgements md} {env : Env md}
    {isProp : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat}
    {sorts : List Level}
    (h : FieldSortsJ J env isProp false s nP fvs idxArgs n sorts) :
    BlockFieldSortsJ J env isProp s nP fvs idxArgs n sorts false := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hu, hinf, hsort, hle, _⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hu, hinf, hsort, hle, fun hfalse => nomatch hfalse⟩

/-! ### Algebraic Lemmas for `uNestCanonCrest`, `uReplaceApps`, `uNestOcc`, `NoProjIn`, and `TmExact` -/

theorem uNestOcc_zero_iff_not_memberFree {md : Mode} (names : List (Key md)) :
    ∀ (e : Expr md), uNestOcc names 0 0 e = false ↔ exprMemberFree names e = true
  | .bvar _ | .sort _ | .lit _ => by simp [uNestOcc, exprMemberFree]
  | .fvar i _ => by simp [uNestOcc, exprMemberFree]
  | .const n _ => by simp [uNestOcc, exprMemberFree]
  | .app f a => by
    simp only [uNestOcc, exprMemberFree, Bool.or_eq_false_iff, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(uNestOcc_zero_iff_not_memberFree names f).mp h1,
        (uNestOcc_zero_iff_not_memberFree names a).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(uNestOcc_zero_iff_not_memberFree names f).mpr h1,
        (uNestOcc_zero_iff_not_memberFree names a).mpr h2⟩⟩
  | .lam t b _ | .forallE t b _ => by
    simp only [uNestOcc, exprMemberFree, Bool.or_eq_false_iff, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(uNestOcc_zero_iff_not_memberFree names t).mp h1,
        (uNestOcc_zero_iff_not_memberFree names b).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(uNestOcc_zero_iff_not_memberFree names t).mpr h1,
        (uNestOcc_zero_iff_not_memberFree names b).mpr h2⟩⟩
  | .letE t v b _ => by
    simp only [uNestOcc, exprMemberFree, Bool.or_eq_false_iff, Bool.and_eq_true]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(uNestOcc_zero_iff_not_memberFree names t).mp h1,
        (uNestOcc_zero_iff_not_memberFree names v).mp h2⟩,
        (uNestOcc_zero_iff_not_memberFree names b).mp h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(uNestOcc_zero_iff_not_memberFree names t).mpr h1,
        (uNestOcc_zero_iff_not_memberFree names v).mpr h2⟩,
        (uNestOcc_zero_iff_not_memberFree names b).mpr h3⟩⟩
  | .proj s _ e => by
    simp only [uNestOcc, exprMemberFree, Bool.or_eq_false_iff, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (uNestOcc_zero_iff_not_memberFree names e).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (uNestOcc_zero_iff_not_memberFree names e).mpr h2⟩⟩

theorem uNestOcc_uNestCanonSub_some {md : Mode} {names : List (Key md)} {us : List Level}
    {n : Nat} {c : Key md} {v : List Level} {r : Expr md}
    (h : uNestCanonSub names us n c v = some r) :
    uNestOcc names 0 0 r = false := by
  unfold uNestCanonSub at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨m, _, rfl⟩ := h
    rfl
  · exact nomatch h

theorem uNestOcc_uAppHole_some {md : Mode} {names : List (Key md)} {us : List Level}
    {b n : Nat} {e r : Expr md}
    (h : uAppHole? (uNestCanonSub names us n) b n e = some r) :
    uNestOcc names 0 0 r = false := by
  unfold uAppHole? at h
  cases hp : uPhApp? b e n with
  | none => rw [hp] at h; exact nomatch h
  | some p =>
    rw [hp, Option.bind_some] at h
    exact uNestOcc_uNestCanonSub_some h

theorem uNestOcc_uReplaceApps_of_memberFree {md : Mode} {names : List (Key md)} {us : List Level}
    {b n : Nat} :
    ∀ {e : Expr md}, exprMemberFree names e = true →
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) b n e) = false
  | .bvar _, _ | .sort _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .const c vs, h => by
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.const c vs) with
    | some r => exact uNestOcc_uAppHole_some hh
    | none =>
      simp only [Option.getD_none]
      exact (uNestOcc_zero_iff_not_memberFree names (.const c vs)).mpr h
  | .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.app f a) with
    | some r => exact uNestOcc_uAppHole_some hh
    | none =>
      simp only [Option.getD_none, uNestOcc, Bool.or_eq_false_iff]
      exact ⟨uNestOcc_uReplaceApps_of_memberFree h.1, uNestOcc_uReplaceApps_of_memberFree h.2⟩
  | .lam t bo _, h | .forallE t bo _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff]
    exact ⟨uNestOcc_uReplaceApps_of_memberFree h.1, uNestOcc_uReplaceApps_of_memberFree h.2⟩
  | .letE t v bo _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨uNestOcc_uReplaceApps_of_memberFree h.1.1, uNestOcc_uReplaceApps_of_memberFree h.1.2⟩,
      uNestOcc_uReplaceApps_of_memberFree h.2⟩
  | .proj s i e, h => by
    simp only [exprMemberFree, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff]
    exact ⟨h.1, uNestOcc_uReplaceApps_of_memberFree h.2⟩

theorem uPhApp?_liftLooseBVars {md : Mode} (b s k : Nat) :
    ∀ (n : Nat) (e : Expr md),
      uPhApp? b (e.liftLooseBVars s k) n = uPhApp? b e n
  | 0, .bvar i => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | 0, .const _ _ | 0, .fvar _ _ | 0, .sort _ | 0, .lit _ => rfl
  | 0, .app _ _ | 0, .lam _ _ _ | 0, .forallE _ _ _ | 0, .letE _ _ _ _ | 0, .proj _ _ _ => by
    simp [Expr.liftLooseBVars, uPhApp?]
  | n + 1, .app f (.fvar j ty) => by
    simp only [Expr.liftLooseBVars, uPhApp?]
    split
    · exact uPhApp?_liftLooseBVars b s k n f
    · rfl
  | n + 1, .app f (.bvar i) => by
    simp only [Expr.liftLooseBVars]
    split <;> rfl
  | n + 1, .app _ (.sort _) | n + 1, .app _ (.const _ _) | n + 1, .app _ (.app _ _)
  | n + 1, .app _ (.lam _ _ _) | n + 1, .app _ (.forallE _ _ _) | n + 1, .app _ (.letE _ _ _ _)
  | n + 1, .app _ (.lit _) | n + 1, .app _ (.proj _ _ _) => by
    simp [Expr.liftLooseBVars, uPhApp?]
  | n + 1, .bvar i => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | n + 1, .fvar _ _ | n + 1, .sort _ | n + 1, .const _ _ | n + 1, .lit _ => rfl
  | n + 1, .lam _ _ _ | n + 1, .forallE _ _ _ | n + 1, .letE _ _ _ _ | n + 1, .proj _ _ _ => by
    simp [Expr.liftLooseBVars, uPhApp?]

theorem uNestOcc_liftLooseBVars {md : Mode} (names : List (Key md)) (lo hi : Nat) :
    ∀ (e : Expr md) (s k : Nat),
      uNestOcc names lo hi (e.liftLooseBVars s k) = uNestOcc names lo hi e
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, s, k => by
    simp [Expr.liftLooseBVars, uNestOcc,
      uNestOcc_liftLooseBVars names lo hi f s k, uNestOcc_liftLooseBVars names lo hi a s k]
  | .lam t b _, s, k | .forallE t b _, s, k => by
    simp [Expr.liftLooseBVars, uNestOcc,
      uNestOcc_liftLooseBVars names lo hi t s k, uNestOcc_liftLooseBVars names lo hi b s (k + 1)]
  | .letE t v b _, s, k => by
    simp [Expr.liftLooseBVars, uNestOcc,
      uNestOcc_liftLooseBVars names lo hi t s k,
      uNestOcc_liftLooseBVars names lo hi v s k,
      uNestOcc_liftLooseBVars names lo hi b s (k + 1)]
  | .proj _ _ e, s, k => by
    simp [Expr.liftLooseBVars, uNestOcc, uNestOcc_liftLooseBVars names lo hi e s k]

theorem uReplaceApps_liftLooseBVars {md : Mode} {names : List (Key md)} {us : List Level}
    {b n : Nat} :
    ∀ (e : Expr md) (s k : Nat),
      uReplaceApps (uNestCanonSub names us n) b n (e.liftLooseBVars s k) =
        (uReplaceApps (uNestCanonSub names us n) b n e).liftLooseBVars s k
  | .bvar i, s, k => by simp only [Expr.liftLooseBVars, uReplaceApps]; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const c vs, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceApps]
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
          obtain ⟨m, _, rfl⟩ := hh
          rfl
        · exact nomatch hh
  | .app f a, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceApps]
    have hph : uAppHole? (uNestCanonSub names us n) b n
        (.app (f.liftLooseBVars s k) (a.liftLooseBVars s k)) =
        uAppHole? (uNestCanonSub names us n) b n (.app f a) := by
      unfold uAppHole?
      exact congrArg (Option.bind · _) (uPhApp?_liftLooseBVars b s k n (.app f a))
    rw [hph]
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.app f a) with
    | none =>
      simp only [Option.getD_none, Expr.liftLooseBVars]
      rw [uReplaceApps_liftLooseBVars f s k, uReplaceApps_liftLooseBVars a s k]
    | some r =>
      unfold uAppHole? uNestCanonSub at hh
      cases hp : uPhApp? b (.app f a) n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp, Option.bind_some] at hh
        split at hh
        · simp only [Option.map_eq_some_iff] at hh
          obtain ⟨m, _, rfl⟩ := hh
          rfl
        · exact nomatch hh
  | .lam t bo _, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceApps]
    rw [uReplaceApps_liftLooseBVars t s k, uReplaceApps_liftLooseBVars bo s (k + 1)]
  | .forallE t bo _, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceApps]
    rw [uReplaceApps_liftLooseBVars t s k, uReplaceApps_liftLooseBVars bo s (k + 1)]
  | .letE t v bo _, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceApps]
    rw [uReplaceApps_liftLooseBVars t s k, uReplaceApps_liftLooseBVars v s k,
      uReplaceApps_liftLooseBVars bo s (k + 1)]
  | .proj sn i e, s, k => by
    simp only [Expr.liftLooseBVars, uReplaceApps]
    rw [uReplaceApps_liftLooseBVars e s k]

theorem uPhApp?_instantiate1Lift_of_some {md : Mode} {b : Nat} {v : Expr md} {s : Nat} :
    ∀ {n : Nat} {e : Expr md} {p : Key md × List Level},
      uPhApp? b e n = some p →
      uPhApp? b (e.instantiate1Lift v s) n = some p
  | 0, .const _ _, _, h => h
  | 0, .bvar _, _, h | 0, .fvar _ _, _, h | 0, .sort _, _, h | 0, .app _ _, _, h
  | 0, .lam _ _ _, _, h | 0, .forallE _ _ _, _, h | 0, .letE _ _ _ _, _, h
  | 0, .lit _, _, h | 0, .proj _ _ _, _, h => by simp [uPhApp?] at h
  | n + 1, .app f (.fvar j ty), p, h => by
    simp only [uPhApp?] at h
    split at h
    · rename_i hj
      simp only [Expr.instantiate1Lift, uPhApp?, hj, ↓reduceIte]
      exact uPhApp?_instantiate1Lift_of_some h
    · exact nomatch h
  | n + 1, .app _ (.bvar _), _, h | n + 1, .app _ (.sort _), _, h | n + 1, .app _ (.const _ _), _, h
  | n + 1, .app _ (.app _ _), _, h | n + 1, .app _ (.lam _ _ _), _, h
  | n + 1, .app _ (.forallE _ _ _), _, h | n + 1, .app _ (.letE _ _ _ _), _, h
  | n + 1, .app _ (.lit _), _, h | n + 1, .app _ (.proj _ _ _), _, h
  | n + 1, .bvar _, _, h | n + 1, .fvar _ _, _, h | n + 1, .sort _, _, h | n + 1, .const _ _, _, h
  | n + 1, .lam _ _ _, _, h | n + 1, .forallE _ _ _, _, h | n + 1, .letE _ _ _ _, _, h
  | n + 1, .lit _, _, h | n + 1, .proj _ _ _, _, h => by simp [uPhApp?] at h

theorem uNestOcc_uReplaceApps_instantiate1Lift {md : Mode} {names : List (Key md)}
    {us : List Level} {b n : Nat} {v : Expr md} :
    ∀ {e : Expr md} {s : Nat},
      (e.hasLooseBVar s = true →
        uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) b n v) = false) →
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) b n e) = false →
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) b n (e.instantiate1Lift v s)) = false
  | .bvar i, s, hv, _ => by
    simp only [Expr.instantiate1Lift]
    by_cases his : i = s
    · subst his
      simp only [↓reduceIte, uReplaceApps_liftLooseBVars, uNestOcc_liftLooseBVars]
      exact hv (by simp [Expr.hasLooseBVar])
    · rw [ite_eq_right his]
      split <;> rfl
  | .fvar _ _, _, _, h | .sort _, _, _, h | .lit _, _, _, h => h
  | .const c vs, _, _, h => h
  | .app f a, s, hv, h => by
    simp only [Expr.instantiate1Lift]
    unfold uReplaceApps at h ⊢
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.app f a) with
    | some r =>
      unfold uAppHole? at hh
      cases hp : uPhApp? b (.app f a) n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp, Option.bind_some] at hh
        have hp' : uPhApp? b (.app (f.instantiate1Lift v s) (a.instantiate1Lift v s)) n = some p :=
          uPhApp?_instantiate1Lift_of_some hp
        have hh' : uAppHole? (uNestCanonSub names us n) b n
            (.app (f.instantiate1Lift v s) (a.instantiate1Lift v s)) = some r := by
          unfold uAppHole?; rw [hp', Option.bind_some]; exact hh
        rw [hh']; exact uNestOcc_uNestCanonSub_some hh
    | none =>
      rw [hh] at h
      simp only [Option.getD_none, uNestOcc, Bool.or_eq_false_iff] at h
      cases hh' : uAppHole? (uNestCanonSub names us n) b n
          (.app (f.instantiate1Lift v s) (a.instantiate1Lift v s)) with
      | some r => exact uNestOcc_uAppHole_some hh'
      | none =>
        simp only [Option.getD_none, uNestOcc, Bool.or_eq_false_iff]
        exact ⟨uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.1,
          uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.2⟩
  | .lam t bo _, s, hv, h | .forallE t bo _, s, hv, h => by
    simp only [Expr.instantiate1Lift, uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.1,
      uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.2⟩
  | .letE t va bo _, s, hv, h => by
    simp only [Expr.instantiate1Lift, uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.1.1,
        uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.1.2⟩,
      uNestOcc_uReplaceApps_instantiate1Lift (fun hb => hv (by simp [Expr.hasLooseBVar, hb])) h.2⟩
  | .proj sn i e, s, hv, h => by
    simp only [Expr.instantiate1Lift, uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, uNestOcc_uReplaceApps_instantiate1Lift hv h.2⟩

private theorem mkAppN_append_poly {md : Mode} :
    ∀ (f : Expr md) (xs ys : List (Expr md)),
      Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => mkAppN_append_poly (.app f x) xs ys

theorem uPhApp?_mkAppN_uNestPhs {md : Mode} (c : Key md) (us : List Level) :
    ∀ (n : Nat), uPhApp? 0 (Expr.mkAppN (.const c us) (uNestPhs n)) n = some (c, us)
  | 0 => rfl
  | n + 1 => by
    have hrange : uNestPhs (md := md) (n + 1) = uNestPhs n ++ [.fvar n (.sort .zero)] := by
      simp [uNestPhs, List.range_succ]
    rw [hrange, mkAppN_append_poly]
    simp only [Expr.mkAppN, uPhApp?, Nat.zero_add, ↓reduceIte]
    exact uPhApp?_mkAppN_uNestPhs c us n

theorem uNestOcc_uReplaceApps_mkAppN {md : Mode} {names : List (Key md)} {us : List Level}
    {n : Nat} :
    ∀ (rest : List (Expr md)) {H : Expr md},
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) 0 n H) = false →
      (∀ r ∈ rest, uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) 0 n r) = false) →
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) 0 n (Expr.mkAppN H rest)) = false
  | [], _, hH, _ => hH
  | r :: rs, H, hH, hrest => by
    dsimp only [Expr.mkAppN]
    refine uNestOcc_uReplaceApps_mkAppN rs ?_ (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
    unfold uReplaceApps
    cases hh : uAppHole? (uNestCanonSub names us n) 0 n (.app H r) with
    | some h => exact uNestOcc_uAppHole_some hh
    | none =>
      simp only [Option.getD_none, uNestOcc, Bool.or_eq_false_iff]
      exact ⟨hH, hrest r List.mem_cons_self⟩

theorem uNestOcc_uReplaceApps_peer_app {md : Mode} {names : List (Key md)} {us : List Level}
    {n : Nat} {c : Key md} {args : List (Expr md)}
    (hc : names.contains c = true)
    (htake : args.take n = uNestPhs n)
    (hdrop : ∀ r ∈ args.drop n,
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) 0 n r) = false) :
    uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) 0 n (Expr.mkAppN (.const c us) args)) =
      false := by
  have hsplit : args = uNestPhs n ++ args.drop n := by
    rw [← htake, List.take_append_drop]
  rw [hsplit, mkAppN_append_poly]
  refine uNestOcc_uReplaceApps_mkAppN (args.drop n) ?_ hdrop
  have hidx : ∃ m, names.findIdx? (· == c) = some m := by
    rw [List.contains_iff_exists_mem_beq] at hc
    obtain ⟨x, hx, hxc⟩ := hc
    have hxc' : (x == c) = true := by
      rw [beq_iff_eq] at hxc ⊢; exact hxc.symm
    cases hfi : names.findIdx? (· == c) with
    | some m => exact ⟨m, rfl⟩
    | none =>
      have hnone := List.findIdx?_eq_none_iff.mp hfi x hx
      rw [hxc'] at hnone
      exact nomatch hnone
  obtain ⟨m, hm⟩ := hidx
  have hhole : uAppHole? (uNestCanonSub names us n) 0 n (Expr.mkAppN (.const c us) (uNestPhs n)) =
      some (.fvar (n + m) (.sort .zero)) := by
    unfold uAppHole? uNestCanonSub
    rw [uPhApp?_mkAppN_uNestPhs c us n, Option.bind_some, beq_self_eq_true]
    simp [hm]
  cases n with
  | zero =>
    simp only [uNestPhs, List.range_zero, List.map_nil, Expr.mkAppN] at hhole ⊢
    unfold uReplaceApps
    rw [hhole]
    rfl
  | succ n' =>
    have hrange : uNestPhs (md := md) (n' + 1) = uNestPhs n' ++ [.fvar n' (.sort .zero)] := by
      simp [uNestPhs, List.range_succ]
    rw [hrange, mkAppN_append_poly] at hhole ⊢
    dsimp only [Expr.mkAppN] at hhole ⊢
    unfold uReplaceApps
    rw [hhole]
    rfl

theorem uInstPisWith_append {md : Mode} :
    ∀ (xs ys : List (Expr md)) (e : Expr md),
      uInstPisWith (xs ++ ys) e = (uInstPisWith xs e).bind (uInstPisWith ys)
  | [], _, _ => rfl
  | _ :: _, _, .bvar _ | _ :: _, _, .fvar _ _ | _ :: _, _, .sort _ | _ :: _, _, .const _ _
  | _ :: _, _, .app _ _ | _ :: _, _, .lam _ _ _ | _ :: _, _, .letE _ _ _ _
  | _ :: _, _, .lit _ | _ :: _, _, .proj _ _ _ => rfl
  | a :: xs, ys, .forallE _ body _ => uInstPisWith_append xs ys (body.instantiate1 a)

theorem noProjIn_liftLooseBVars (bad : List KKey) :
    ∀ (e : KExpr) (s n : Nat), NoProjIn bad (e.liftLooseBVars s n) = NoProjIn bad e
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, s, n => by
    simp [Expr.liftLooseBVars, NoProjIn, noProjIn_liftLooseBVars bad f s n,
      noProjIn_liftLooseBVars bad a s n]
  | .lam ty bo _, s, n | .forallE ty bo _, s, n => by
    simp [Expr.liftLooseBVars, NoProjIn, noProjIn_liftLooseBVars bad ty s n,
      noProjIn_liftLooseBVars bad bo s (n + 1)]
  | .letE ty v bo _, s, n => by
    simp [Expr.liftLooseBVars, NoProjIn, noProjIn_liftLooseBVars bad ty s n,
      noProjIn_liftLooseBVars bad v s n, noProjIn_liftLooseBVars bad bo s (n + 1)]
  | .proj _ _ e, s, n => by
    simp [Expr.liftLooseBVars, NoProjIn, noProjIn_liftLooseBVars bad e s n]

theorem noProjIn_of_instantiate1Lift {bad : List KKey} {v : KExpr} :
    ∀ {e : KExpr} {s : Nat},
      NoProjIn bad (e.instantiate1Lift v s) = true →
      NoProjIn bad e = true ∧ (e.hasLooseBVar s = true → NoProjIn bad v = true)
  | .bvar i, s, h => by
    simp only [Expr.instantiate1Lift] at h
    by_cases his : i = s
    · subst his
      simp only [↓reduceIte, noProjIn_liftLooseBVars] at h
      exact ⟨rfl, fun _ => h⟩
    · refine ⟨rfl, fun hb => ?_⟩
      simp only [Expr.hasLooseBVar, beq_iff_eq] at hb
      exact absurd hb.symm his
  | .fvar _ _, _, h => ⟨h, fun hb => nomatch hb⟩
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => ⟨rfl, fun hb => nomatch hb⟩
  | .app f a, s, h => by
    simp only [Expr.instantiate1Lift, NoProjIn, Bool.and_eq_true] at h
    obtain ⟨hf, hvf⟩ := noProjIn_of_instantiate1Lift h.1
    obtain ⟨ha, hva⟩ := noProjIn_of_instantiate1Lift h.2
    refine ⟨by simp [NoProjIn, hf, ha], fun hb => ?_⟩
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact hvf hb
    · exact hva hb
  | .lam ty bo _, s, h | .forallE ty bo _, s, h => by
    simp only [Expr.instantiate1Lift, NoProjIn, Bool.and_eq_true] at h
    obtain ⟨hty, hvty⟩ := noProjIn_of_instantiate1Lift h.1
    obtain ⟨hbo, hvbo⟩ := noProjIn_of_instantiate1Lift h.2
    refine ⟨by simp [NoProjIn, hty, hbo], fun hb => ?_⟩
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact hvty hb
    · exact hvbo hb
  | .letE ty val bo _, s, h => by
    simp only [Expr.instantiate1Lift, NoProjIn, Bool.and_eq_true] at h
    obtain ⟨hty, hvty⟩ := noProjIn_of_instantiate1Lift h.1.1
    obtain ⟨hval, hvval⟩ := noProjIn_of_instantiate1Lift h.1.2
    obtain ⟨hbo, hvbo⟩ := noProjIn_of_instantiate1Lift h.2
    refine ⟨by simp [NoProjIn, hty, hval, hbo], fun hb => ?_⟩
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hb
    rcases hb with (hb | hb) | hb
    · exact hvty hb
    · exact hvval hb
    · exact hvbo hb
  | .proj sn idx e, s, h => by
    simp only [Expr.instantiate1Lift, NoProjIn, Bool.and_eq_true] at h
    obtain ⟨he, hve⟩ := noProjIn_of_instantiate1Lift h.2
    exact ⟨by simp only [NoProjIn, Bool.and_eq_true]; exact ⟨h.1, he⟩, hve⟩

theorem noProjIn_instantiate1 {bad : List KKey} {v : KExpr} (hv : NoProjIn bad v = true) :
    ∀ {e : KExpr} (k : Nat), NoProjIn bad e = true → NoProjIn bad (e.instantiate1 v k) = true
  | .bvar _, _, _ => by simp only [Expr.instantiate1]; split; exact hv; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [NoProjIn, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, NoProjIn, Bool.and_eq_true]
    exact ⟨noProjIn_instantiate1 hv k h.1, noProjIn_instantiate1 hv k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [NoProjIn, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, NoProjIn, Bool.and_eq_true]
    exact ⟨noProjIn_instantiate1 hv k h.1, noProjIn_instantiate1 hv (k + 1) h.2⟩
  | .letE t va b _, k, h => by
    simp only [NoProjIn, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, NoProjIn, Bool.and_eq_true]
    exact ⟨⟨noProjIn_instantiate1 hv k h.1.1, noProjIn_instantiate1 hv k h.1.2⟩,
      noProjIn_instantiate1 hv (k + 1) h.2⟩
  | .proj sn i e, k, h => by
    simp only [NoProjIn, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, NoProjIn, Bool.and_eq_true]
    exact ⟨h.1, noProjIn_instantiate1 hv k h.2⟩

theorem noProjIn_stripPis {bad : List KKey} :
    ∀ {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.stripPis n = some (bs, body) → NoProjIn bad e = true →
      (∀ b ∈ bs, NoProjIn bad b.1 = true) ∧ NoProjIn bad body = true
  | 0, _, _, _, hst, hnp => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨(fun _ hb => nomatch hb), hnp⟩
  | n + 1, .forallE dom bo _, bs, body, hst, hnp => by
    simp only [NoProjIn, Bool.and_eq_true] at hnp
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', body'⟩, hst', heq⟩ := hst
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hbs', hbo'⟩ := noProjIn_stripPis hst' hnp.2
    refine ⟨fun b hb => ?_, hbo'⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hnp.1
    · exact hbs' b hb
  | _ + 1, .bvar _, _, _, hst, _ | _ + 1, .fvar _ _, _, _, hst, _ | _ + 1, .sort _, _, _, hst, _
  | _ + 1, .const _ _, _, _, hst, _ | _ + 1, .app _ _, _, _, hst, _ | _ + 1, .lam _ _ _, _, _, hst, _
  | _ + 1, .letE _ _ _ _, _, _, hst, _ | _ + 1, .lit _, _, _, hst, _
  | _ + 1, .proj _ _ _, _, _, hst, _ => by simp [Expr.stripPis] at hst

theorem noProjIn_getApp {bad : List KKey} :
    ∀ {e : KExpr}, NoProjIn bad e = true →
      NoProjIn bad e.getAppFn = true ∧ ∀ a ∈ e.getAppArgs, NoProjIn bad a = true
  | .app f a, h => by
    simp only [NoProjIn, Bool.and_eq_true] at h
    obtain ⟨hfn, hargs⟩ := noProjIn_getApp h.1
    refine ⟨hfn, fun x hx => ?_⟩
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hargs x hx
    · exact h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h =>
    ⟨h, fun _ hx => nomatch hx⟩

theorem noProjIn_mkAppN {bad : List KKey} {H : KExpr} {args : List KExpr}
    (h : NoProjIn bad (Expr.mkAppN H args) = true)
    (hH_not_app : ∀ f a, H ≠ .app f a) :
    NoProjIn bad H = true ∧ ∀ a ∈ args, NoProjIn bad a = true := by
  obtain ⟨hfn, hga⟩ := noProjIn_getApp h
  have hfn' : (Expr.mkAppN H args).getAppFn = H := by
    rw [nat_getAppFn_mkAppN]
    cases H with
    | app f a => exact (hH_not_app f a rfl).elim
    | _ => rfl
  have hga' : (Expr.mkAppN H args).getAppArgs = args := by
    rw [nat_getAppArgs_mkAppN]
    cases H with
    | app f a => exact (hH_not_app f a rfl).elim
    | _ => rfl
  rw [hfn'] at hfn
  rw [hga'] at hga
  exact ⟨hfn, hga⟩

theorem exprMemberFree_liftLooseBVars (names : List KKey) :
    ∀ (e : KExpr) (s n : Nat),
      exprMemberFree names (e.liftLooseBVars s n) = exprMemberFree names e
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, s, n => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars names f s n, exprMemberFree_liftLooseBVars names a s n]
  | .lam ty bo _, s, n | .forallE ty bo _, s, n => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars names ty s n, exprMemberFree_liftLooseBVars names bo s (n + 1)]
  | .letE ty v bo _, s, n => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars names ty s n, exprMemberFree_liftLooseBVars names v s n,
      exprMemberFree_liftLooseBVars names bo s (n + 1)]
  | .proj _ _ e, s, n => by
    simp [Expr.liftLooseBVars, exprMemberFree, exprMemberFree_liftLooseBVars names e s n]

theorem exprMemberFree_instantiate1Lift_true {names : List KKey} {v : KExpr} :
    ∀ {e : KExpr} {s : Nat},
      exprMemberFree names e = true →
      (e.hasLooseBVar s = true → exprMemberFree names v = true) →
      exprMemberFree names (e.instantiate1Lift v s) = true
  | .bvar i, s, _, hv => by
    simp only [Expr.instantiate1Lift]
    by_cases his : i = s
    · subst his
      simp only [↓reduceIte, exprMemberFree_liftLooseBVars]
      exact hv (by simp [Expr.hasLooseBVar])
    · rw [ite_eq_right his]
      split <;> rfl
  | .fvar _ _, _, he, _ | .sort _, _, he, _ | .lit _, _, he, _ | .const _ _, _, he, _ => he
  | .app f a, s, he, hv => by
    simp only [exprMemberFree, Bool.and_eq_true] at he
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_instantiate1Lift_true he.1 (fun hb => hv (by simp [Expr.hasLooseBVar, hb])),
      exprMemberFree_instantiate1Lift_true he.2 (fun hb => hv (by simp [Expr.hasLooseBVar, hb]))⟩
  | .lam ty bo _, s, he, hv | .forallE ty bo _, s, he, hv => by
    simp only [exprMemberFree, Bool.and_eq_true] at he
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_instantiate1Lift_true he.1 (fun hb => hv (by simp [Expr.hasLooseBVar, hb])),
      exprMemberFree_instantiate1Lift_true he.2 (fun hb => hv (by simp [Expr.hasLooseBVar, hb]))⟩
  | .letE ty val bo _, s, he, hv => by
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprMemberFree_instantiate1Lift_true he.1.1 (fun hb => hv (by simp [Expr.hasLooseBVar, hb])),
        exprMemberFree_instantiate1Lift_true he.1.2 (fun hb => hv (by simp [Expr.hasLooseBVar, hb]))⟩,
      exprMemberFree_instantiate1Lift_true he.2 (fun hb => hv (by simp [Expr.hasLooseBVar, hb]))⟩
  | .proj sn idx e, s, he, hv => by
    simp only [exprMemberFree, Bool.and_eq_true] at he
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true]
    exact ⟨he.1, exprMemberFree_instantiate1Lift_true he.2 hv⟩

/-- Opening a binder preserves `TmExact` (exact-level counterpart of `Tm.open`). -/
theorem TmExact.open_at {κ : _root_.Address → KKey} {d : Nat} {Γ Γ' : Nat → KExpr} {h : Heap F}
    {T : KExpr} (hT : Γ' d = T) (hΓ : ∀ j, j < d → Γ' j = Γ j) {k' : Nat} {E : KExpr}
    {p : SourceValue F} (rep : TmExact κ d Γ h k' E p) :
    ∀ k, k' = k + 1 → TmExact κ (d + 1) Γ' h k (E.instantiate1 (.fvar d T) k) p := by
  induction rep with
  | @bvarLocal k₁ addr i cell hs hi =>
    intro k hk; subst hk
    simp only [Expr.instantiate1]
    by_cases hik : ZMod.val i = k
    · rw [ite_eq_left hik]
      have hf := TmExact.bvarFree (κ := κ) (d := d + 1) (Γ := Γ') cell hs (k := k) (by omega) (by omega)
      have e : fvIdx (d + 1) k (ZMod.val i) = d := by unfold fvIdx; omega
      rw [e, hT] at hf
      exact hf
    · rw [ite_eq_right hik, ite_eq_right (by omega)]
      exact .bvarLocal cell hs (by omega)
  | @bvarFree k₁ addr i cell hs hk hd =>
    intro k hk'; subst hk'
    simp only [Expr.instantiate1]
    have hf := TmExact.bvarFree (κ := κ) (d := d + 1) (Γ := Γ') cell hs (k := k) (by omega) (by omega)
    have e : fvIdx (d + 1) k (ZMod.val i) = fvIdx d (k + 1) (ZMod.val i) := by
      unfold fvIdx; omega
    rw [e, hΓ _ (by unfold fvIdx; omega)] at hf
    exact hf
  | sort cell rl => intro _ _; exact .sort cell rl
  | const cell ra rls => intro _ _; exact .const cell ra rls
  | app cell _ _ ihf iha =>
    intro k hk; simp only [Expr.instantiate1]; exact .app cell (ihf k hk) (iha k hk)
  | lam cell _ _ rl iht ihb =>
    intro k hk; simp only [Expr.instantiate1]; exact .lam cell (iht k hk) (ihb (k + 1) (by omega)) rl
  | forallE cell _ _ rl iht ihb =>
    intro k hk; simp only [Expr.instantiate1]; exact .forallE cell (iht k hk) (ihb (k + 1) (by omega)) rl
  | @letE k₁ addr tp vp bp T₀ V B cell _ _ _ iht ihv ihb =>
    intro k hk
    have hcomm := Expr.instantiate1Lift_instantiate1 (a := V) (s := (.fvar d T : KExpr))
      (by simp [Expr.looseBVarsBounded]) B 0 k
    simp only [Nat.zero_add] at hcomm
    rw [show (instShift V 0 B).instantiate1 (.fvar d T) k =
        (B.instantiate1Lift V 0).instantiate1 (.fvar d T) k from rfl, hcomm, Nat.add_comm 1 k]
    exact .letE cell (iht k hk) (ihv k hk) (ihb (k + 1) (by omega))
  | litNat cell rl hc => intro _ _; exact .litNat cell rl hc
  | litStr cell rb hs => intro _ _; exact .litStr cell rb hs
  | proj cell ra _ ihe =>
    intro k hk; simp only [Expr.instantiate1]; exact .proj cell ra (ihe k hk)

/-- Peeling `n` leading `Forall` binders via `KernelCheck::peel_n_foralls` instantiates `E`
at canonical placeholder variables `fvar d, ..., fvar (d + n - 1)` (`uInstPisWith`) while
keeping `TmExact` on `h₀`, `NoProjIn`, and the `HeapDescent` bound. -/
theorem peel_n_foralls_uNestPhs_go {κ : _root_.Address → KKey} {bad : List KKey} {h₀ : Heap F} :
    ∀ (n d : Nat) {E : KExpr} {pe r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 18446744069414584321 →
      Heap.Extends h₀ h →
      (∀ m, RomBound.HeapDescent h₀ (.enum kexprEnum) pe m → d + m < 9223372036854775808) →
      TmExact κ d (fun _ => .sort .zero) h₀ 0 E pe →
      NoProjIn bad E = true →
      ObsFn W "KernelCheck::peel_n_foralls" [pe, .field (n : F)] h r h' cs →
      h' = h ∧ ∃ body : KExpr,
        uInstPisWith ((List.range n).map fun i => .fvar (d + i) (.sort .zero)) E = some body ∧
        TmExact κ (d + n) (fun _ => .sort .zero) h₀ 0 body r ∧
        NoProjIn bad body = true ∧
        ∀ m, RomBound.HeapDescent h₀ (.enum kexprEnum) r m → (d + n) + m < 9223372036854775808
  | 0, d, E, pe, r, h, h', cs, _, _, hd, hE, hnp, ev => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, hne, _, _, _, _⟩
    · exact ⟨rfl, E, rfl, by simpa using hE, hnp, by simpa using hd⟩
    · exact absurd rfl hne
  | n + 1, d, E, pe, r, h, h', cs, hn, ext₀, hd, hE, hnp, ev => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨hv, _, _, _⟩ | ⟨_, xb, _, _, _, _, ld, op, ev_rec, _⟩
    · exact absurd hv (succ_field_ne_zero_bounded (by omega))
    · cases hE with
      | @forallE _ _ _ bp₀ _ T B ℓ cell₀ _ hB _ =>
        obtain ⟨-, hxs⟩ := load_cell (ext₀.getElem?_eq cell₀) ld
        injection hxs with _ hxs; injection hxs with hxb _; subst hxb
        simp only [NoProjIn, Bool.and_eq_true] at hnp
        rw [evalBinOp_sub_succ n op] at ev_rec
        have hd_bo : ∀ m, RomBound.HeapDescent h₀ (.enum kexprEnum) bp₀ m →
            (d + 1) + m < 9223372036854775808 := by
          intro m dstep
          have d0 : RomBound.HeapDescent h₀ (.enum kexprEnum) _ (m + 1) :=
            .down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep
          have := hd (m + 1) d0
          omega
        have hB_open : TmExact κ (d + 1) (fun _ => .sort .zero) h₀ 0
            (B.instantiate1 (.fvar d (.sort .zero))) bp₀ :=
          hB.open_at rfl (fun _ _ => rfl) 0 rfl
        have hnp_bo : NoProjIn bad (B.instantiate1 (.fvar d (.sort .zero))) = true :=
          noProjIn_instantiate1 rfl 0 hnp.2
        obtain ⟨hh, body, hu, hbody, hnp_body, hd_body⟩ :=
          peel_n_foralls_uNestPhs_go n (d + 1) (by omega) ext₀ hd_bo hB_open hnp_bo ev_rec
        refine ⟨hh, body, ?_, ?_, hnp_body, ?_⟩
        · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.comp_def, Nat.add_zero, uInstPisWith]
          have hmap : ((List.range n).map fun x => Expr.fvar (md := .anon) (d + (x + 1)) (.sort .zero)) =
              (List.range n).map fun i => Expr.fvar (md := .anon) ((d + 1) + i) (.sort .zero) := by
            apply List.map_congr_left; intro x _; congr 1; omega
          rw [hmap]
          exact hu
        · rwa [show d + (n + 1) = d + 1 + n by omega]
        · intro m dstep
          have := hd_body m dstep
          omega
      | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
      | app cell₀ _ _ | lam cell₀ _ _ _ | letE cell₀ _ _ _ | litNat cell₀ _ _
      | litStr cell₀ _ _ | proj cell₀ _ _ =>
        exact (load_cell_ne (ext₀.getElem?_eq cell₀) ld (by decide)).elim

/-! ## Section 2: Small Modeled-Block Helpers -/

/-- `KernelRoles::role_ctx_without_axioms` is the identity on `Claim.RCLimRep` (which already
has an empty axiom map `Nil`), emitting no calls and leaving the heap unchanged. -/
theorem role_ctx_without_axioms_lim_spec {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address}
    {lim : Option Nat} {x_rc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hrc : Claim.RCLimRep t bAddr lim h x_rc)
    (ev : ObsFn W "KernelRoles::role_ctx_without_axioms" [x_rc] h r h' cs) :
    r = x_rc ∧ h' = h ∧ cs = [] ∧ Claim.RCLimRep t bAddr lim h' r ∧ RCRep t lim h' r := by
  obtain ⟨tbl, htbl, hcases⟩ := hrc.cases
  rcases hcases with ⟨n, rfl, hn, hld⟩ | ⟨rfl, hld⟩
  · match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
    | .Mk_Nil _ _ hld' hr hh hcs =>
      subst hr hh hcs
      exact ⟨rfl, rfl, rfl, hrc, hrc.toRCRep⟩
    | .Mk_Node _ _ _ _ _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ _ h2
      simp only [List.cons.injEq, and_true] at h2
      injection h2.2.2 with _ htag _
      exact absurd htag (by decide)
    | .Assumed_Nil _ hld' .. | .Assumed_Node _ _ _ _ _ _ hld' ..
    | .MkEval _ _ _ _ hld' .. | .AssumedEval _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ htag _
      exact absurd htag (by decide)
  · match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
    | .Assumed_Nil _ hld' hr hh hcs =>
      subst hr hh hcs
      exact ⟨rfl, rfl, rfl, hrc, hrc.toRCRep⟩
    | .Assumed_Node _ _ _ _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ _ h2
      simp only [List.cons.injEq, and_true] at h2
      injection h2.2 with _ htag _
      exact absurd htag (by decide)
    | .Mk_Nil _ _ hld' .. | .Mk_Node _ _ _ _ _ _ _ hld' ..
    | .MkEval _ _ _ _ hld' .. | .AssumedEval _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ htag _
      exact absurd htag (by decide)

/-- `KernelModeled::muts_all_safe` returning `1` certifies that every member of `ms` is a safe
inductive (`ind.isUnsafe = false`) and leaves the heap unchanged. -/
theorem muts_all_safe_one_spec :
    ∀ {ms : List Ixon.MutConst} {xm : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList Ingress.mutConstListEnum Ingress.RepMutConst h ms xm →
      ObsFn W "KernelModeled::muts_all_safe" [xm] h (.field 1) h' cs →
      h' = h ∧ ∀ m ∈ ms, ∃ ind, m = .indc ind ∧ ind.isUnsafe = false
  | [], xm, h, h', cs, hrep, ev => by
    cases hrep with
    | nil cell =>
      match Obs.«KernelModeled::muts_all_safe».obs ev with
      | .Nil _ _ hh _ => exact ⟨hh, fun _ hm => nomatch hm⟩
      | .Cons_Indc_n0 _ _ _ _ _ _ _ ld .. | .Cons_Indc_other _ _ _ _ _ _ _ ld ..
      | .Cons_other _ _ ld .. => exact (load_cell_ne cell ld (by decide)).elim
  | m :: ms, xm, h, h', cs, hrep, ev => by
    cases hrep with
    | cons cell hm hrest =>
      match Obs.«KernelModeled::muts_all_safe».obs ev with
      | .Nil ld .. => exact (load_cell_ne cell ld (by decide)).elim
      | .Cons_Indc_other _ _ _ _ _ _ _ _ _ hr .. =>
        exact absurd (Value.field.inj hr) one_ne_zero
      | .Cons_other _ _ _ _ hr .. =>
        exact absurd (Value.field.inj hr) one_ne_zero
      | .Cons_Indc_n0 x_rest w77 w78 w79 w80 w81 cs_rec ld ev_rec _ =>
        obtain ⟨-, hxs⟩ := load_cell cell ld
        injection hxs with h1 hxs; injection hxs with h2 _
        subst h2
        cases m with
        | indc ind =>
          obtain ⟨iv, hiv_eq, typPtr, ctorsPtr, hind_eq, _, _⟩ := hm
          rw [hiv_eq] at h1
          injection h1 with _ _ h1'
          simp only [List.cons.injEq, and_true] at h1'
          rw [hind_eq] at h1'
          injection h1' with _ _ hfields
          injection hfields with huns _
          have hsafe : ind.isUnsafe = false := by
            cases hu : ind.isUnsafe with
            | false => rfl
            | true =>
              rw [hu] at huns
              simp only [Ingress.repBoolField, ↓reduceIte] at huns
              exact absurd (Value.field.inj huns) one_ne_zero
          obtain ⟨hh, hall⟩ := muts_all_safe_one_spec hrest ev_rec
          refine ⟨hh, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨ind, rfl, hsafe⟩
          · exact hall x hx'
        | defn d =>
          obtain ⟨dv, hdv, _⟩ := hm; rw [hdv] at h1
          injection h1 with _ htag _; exact absurd htag (by decide)
        | recr r =>
          obtain ⟨rv, hrv, _⟩ := hm; rw [hrv] at h1
          injection h1 with _ htag _; exact absurd htag (by decide)

/-- `KernelModeled::nparams_agree` returning `1` certifies that every member of `ms` is an
inductive whose `params.toNat = np` (`< 2^56`). -/
theorem nparams_agree_one_spec {np : Nat} (hnp : np < 72057594037927936) :
    ∀ {ms : List Ixon.MutConst} {xm : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList Ingress.mutConstListEnum Ingress.RepMutConst h ms xm →
      ObsFn W "KernelModeled::nparams_agree" [xm, .field (np : F)] h (.field 1) h' cs →
      h' = h ∧ ∀ m ∈ ms, ∃ ind, m = .indc ind ∧ ind.params.toNat = np
  | [], xm, h, h', cs, hrep, ev => by
    cases hrep with
    | nil cell =>
      match Obs.«KernelModeled::nparams_agree».obs ev with
      | .Nil _ _ hh _ => exact ⟨hh, fun _ hm => nomatch hm⟩
      | .Cons_Indc_n0 _ _ _ _ _ _ _ _ _ _ _ ld .. | .Cons_Indc_other _ _ _ _ _ _ _ _ _ _ _ ld ..
      | .Cons_other _ _ ld .. => exact (load_cell_ne cell ld (by decide)).elim
  | m :: ms, xm, h, h', cs, hrep, ev => by
    cases hrep with
    | cons cell hm hrest =>
      match Obs.«KernelModeled::nparams_agree».obs ev with
      | .Nil ld .. => exact (load_cell_ne cell ld (by decide)).elim
      | .Cons_Indc_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr .. =>
        exact absurd (Value.field.inj hr) one_ne_zero
      | .Cons_other _ _ _ _ hr .. =>
        exact absurd (Value.field.inj hr) one_ne_zero
      | .Cons_Indc_n0 x_rest _ _ x_params _ _ _ x121 m123 _ _ ld ev_tf op_sub ev_rec _ =>
        obtain ⟨-, hxs⟩ := load_cell cell ld
        injection hxs with h1 hxs; injection hxs with h2 _
        subst h2
        cases m with
        | indc ind =>
          obtain ⟨iv, hiv_eq, typPtr, ctorsPtr, hind_eq, _, _⟩ := hm
          rw [hiv_eq] at h1
          injection h1 with _ _ h1'
          simp only [List.cons.injEq, and_true] at h1'
          rw [hind_eq] at h1'
          injection h1' with _ _ hfields
          injection hfields with _ hfields; injection hfields with _ hfields
          injection hfields with hp_eq _
          rw [← hp_eq] at ev_tf
          obtain ⟨hp56, hx121, hm123⟩ := Ingress.u64ToField_refines ind.params.toNat_lt ev_tf.erase
          subst hx121 hm123
          simp only [evalBinOp, Except.ok.injEq, Value.field.injEq] at op_sub
          have hp_eq_np : ind.params.toNat = np :=
            Ingress.natCast_inj_56 hp56 hnp (sub_eq_zero.mp op_sub)
          obtain ⟨hh, hall⟩ := nparams_agree_one_spec hnp hrest ev_rec
          refine ⟨hh, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨ind, rfl, hp_eq_np⟩
          · exact hall x hx'
        | defn d =>
          obtain ⟨dv, hdv, _⟩ := hm; rw [hdv] at h1
          injection h1 with _ htag _; exact absurd htag (by decide)
        | recr r =>
          obtain ⟨rv, hrv, _⟩ := hm; rw [hrv] at h1
          injection h1 with _ htag _; exact absurd htag (by decide)

/-- `KernelModeled::block_nparams` extracts the shared parameter count `np < 2^56` of a nonempty
block of inductives and leaves the heap unchanged. -/
theorem block_nparams_spec {ms : List Ixon.MutConst} {xm r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hrep : RepList Ingress.mutConstListEnum Ingress.RepMutConst h ms xm)
    (ev : ObsFn W "KernelModeled::block_nparams" [xm] h r h' cs) :
    h' = h ∧ ∃ np : Nat, np < 72057594037927936 ∧ r = .field (np : F) ∧
      0 < ms.length ∧ ∀ m ∈ ms, ∃ ind, m = .indc ind ∧ ind.params.toNat = np := by
  cases Obs.«KernelModeled::block_nparams».obs ev with
  | run x_rest _ _ x_params _ _ _ v102 m103 _ v135 m138 _ ld ev_tf ev_ag hv135 hr hh _ =>
    subst hv135 hr hh
    obtain ⟨m, ms', rfl, hm, hrest⟩ := RepList.cons_of_load hrep ld
    cases m with
    | indc ind0 =>
      obtain ⟨iv, hiv_eq, typPtr, ctorsPtr, hind_eq, _, _⟩ := hm
      injection hiv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      rw [hind_eq] at h1
      injection h1 with _ _ hfields
      injection hfields with _ hfields; injection hfields with _ hfields
      injection hfields with hp_eq _
      rw [hp_eq] at ev_tf
      obtain ⟨hp56, hv102, hm103⟩ := Ingress.u64ToField_refines ind0.params.toNat_lt ev_tf.erase
      subst hv102 hm103
      obtain ⟨hm138, hall⟩ := nparams_agree_one_spec hp56 hrest ev_ag
      refine ⟨hm138, ind0.params.toNat, hp56, rfl, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ind0, rfl, rfl⟩
      · exact hall x hx'
    | defn d =>
      obtain ⟨dv, hdv, _⟩ := hm
      injection hdv with _ htag _; exact absurd htag (by decide)
    | recr r0 =>
      obtain ⟨rv, hrv, _⟩ := hm
      injection hrv with _ htag _; exact absurd htag (by decide)

/-- `KernelModeled::assert_no_type_role` certifies that no address in `as` is bound to any role
in `t` and leaves the heap unchanged. -/
theorem assert_no_type_role_spec {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address}
    {lim : Option Nat} {x_rc : SourceValue F} :
    ∀ {as : List Bytes.Address} {xs r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Claim.RCLimRep t bAddr lim h x_rc →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as xs →
      ObsFn W "KernelModeled::assert_no_type_role" [x_rc, xs] h r h' cs →
      h' = h ∧ ∀ a ∈ as, ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (ixAddr a)
  | [], xs, r, h, h', cs, _, hxs, ev => by
    cases hxs with
    | nil cell =>
      match Obs.«KernelModeled::assert_no_type_role».obs ev with
      | .Nil _ _ hh _ => exact ⟨hh, fun _ ha => nomatch ha⟩
      | .Cons _ _ _ _ _ _ ld .. => exact (load_cell_ne cell ld (by decide)).elim
  | a :: as, xs, r, h, h', cs, hrc, hxs, ev => by
    cases hxs with
    | cons cell ha hrest =>
      match Obs.«KernelModeled::assert_no_type_role».obs ev with
      | .Nil ld .. => exact (load_cell_ne cell ld (by decide)).elim
      | .Cons x_x x_rest v_r m1 _ _ ld ev_ri hv0 ev_rec _ =>
        obtain ⟨-, hxs'⟩ := load_cell cell ld
        injection hxs' with h1 hxs'; injection hxs' with h2 _
        subst h1 h2 hv0
        obtain ⟨hm1, hres⟩ := Claim.role_index_of_lim_spec hrc ⟨a, ha, rfl⟩ ev_ri
        subst hm1
        have hno_a : ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (ixAddr a) := by
          rcases hres with ⟨_, hnone⟩ | ⟨ro, heq, _⟩
          · exact hnone
          · exact absurd (Value.field.inj heq).symm (RolesAux.roleNum_add_one_ne_zero ro)
        obtain ⟨hh, hall⟩ := assert_no_type_role_spec hrc hrest ev_rec
        refine ⟨hh, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hno_a
        · exact hall x hx'

/-- Witness that `p` starts with `m` literal `"Forall"` heap cells (with no restriction on the
`(m+1)`-th cell, so indexed formers with `nIdx > 0` satisfy `HasLeadingForallCells nP`). -/
inductive HasLeadingForallCells : Nat → Heap F → SourceValue F → Prop where
  | zero {h : Heap F} {p : SourceValue F} : HasLeadingForallCells 0 h p
  | succ {m : Nat} {h : Heap F} {addr : Nat} {tp bp lp : SourceValue F}
      (cell : h[addr]? = some (.construct kexprEnum "Forall" [tp, bp, lp]))
      (rest : HasLeadingForallCells m h bp) :
      HasLeadingForallCells (m + 1) h (.ptr (.enum kexprEnum) addr)

theorem HasLeadingForallCells.mono {m : Nat} {h₁ h₂ : Heap F} {p : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (hs : HasLeadingForallCells m h₁ p) :
    HasLeadingForallCells m h₂ p :=
  match m, p, hs with
  | _, _, .zero => .zero
  | _, _, .succ cell rest => .succ (ext.getElem?_eq cell) (rest.mono ext)

theorem HasLeadingForallCells.succ_forall {m : Nat} {h : Heap F} {p v : SourceValue F}
    (hs : HasLeadingForallCells (m + 1) h p)
    (ld : loadValue h p = .ok v) :
    ∃ tp bp lp, v = .construct kexprEnum "Forall" [tp, bp, lp] ∧ HasLeadingForallCells m h bp := by
  cases hs with
  | @succ _ _ _ tp bp lp cell rest =>
    rw [loadValue_enum_cell cell] at ld
    injection ld with hv
    exact ⟨tp, bp, lp, hv.symm, rest⟩

theorem HasLeadingForallCells.of_rawTmExact_stripPis {κ : _root_.Address → KKey} {d : Nat}
    {Γ : Nat → KExpr} {h : Heap F} :
    ∀ (n : Nat) {k : Nat} {R E : KExpr} {pe : SourceValue F}
      {rbs : List (KExpr × BinderMeta)} {rbody : KExpr},
      RawTmExact κ d Γ h k R E pe →
      R.stripPis n = some (rbs, rbody) →
      HasLeadingForallCells n h pe
  | 0, _, _, _, _, _, _, _, _ => .zero
  | n + 1, _, R, _, _, _, _, hRaw, hst => by
    cases R with
    | forallE rdom rbo rm =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨rbs', rbody'⟩, hst', _⟩ := hst
      cases hRaw with
      | forallE cell _ hB _ =>
        exact .succ cell (HasLeadingForallCells.of_rawTmExact_stripPis n hB hst')
    | _ => simp [Expr.stripPis] at hst

/-- `KernelCheck::has_n_leading_foralls` returning `1` on a `RawTmExact` term gives
`HasLeadingForallCells n h pe` and `stripPis n` on both the raw heap term `R` and the
ζ-expanded kernel term `E`. -/
theorem has_n_leading_foralls_one_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (n : Nat) {k : Nat} {R E : KExpr} {pe : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 72057594037927936 →
      RawTmExact κ 0 Γ h k R E pe →
      ObsFn W "KernelCheck::has_n_leading_foralls" [pe, .field (n : F)] h (.field 1) h' cs →
      h' = h ∧ HasLeadingForallCells n h pe ∧
        ∃ rbs rbody bs body,
          R.stripPis n = some (rbs, rbody) ∧ E.stripPis n = some (bs, body) ∧
          rbs.length = n ∧ bs.length = n
  | 0, _, R, E, _, _, _, _, _, _, ev => by
    match Obs.«KernelCheck::has_n_leading_foralls».obs ev with
    | .n0 _ _ hh _ => exact ⟨hh, .zero, [], R, [], E, rfl, rfl, rfl, rfl⟩
    | .other_Forall _ _ _ _ _ hne .. | .other_other _ hne .. => exact absurd rfl hne
  | n + 1, k, R, E, pe, h, h', cs, hn, hRaw, ev => by
    match Obs.«KernelCheck::has_n_leading_foralls».obs ev with
    | .n0 hv0 .. =>
      have h0 : ((n + 1 : Nat) : F) = 0 := Value.field.inj hv0
      have := (Ingress.natCast_eq_zero_56 hn).mp h0
      omega
    | .other_other _ _ _ _ hr .. => exact absurd (Value.field.inj hr) one_ne_zero
    | .other_Forall w41 x_body w42 _ v65 _ ld op_sub ev_rec _ =>
      have hv65 : v65 = .field (n : F) := by
        simpa [Nat.add_sub_cancel] using evalBinOp_sub_nat (by omega : 1 ≤ n + 1) op_sub
      subst hv65
      cases hRaw with
      | @forallE _ _ _ _ _ RT RB T B ℓ cell _ hB _ =>
        obtain ⟨-, hxs⟩ := load_cell cell ld
        injection hxs with _ hxs; injection hxs with hxb _; subst hxb
        obtain ⟨hh, hnt, rbs, rbody, bs, body, hstR, hstE, hrlen, hblen⟩ :=
          has_n_leading_foralls_one_spec n (by omega) hB ev_rec
        refine ⟨hh, .succ cell hnt, (RT, bmeta ℓ) :: rbs, rbody, (T, bmeta ℓ) :: bs, body,
          by simp [Expr.stripPis, hstR], by simp [Expr.stripPis, hstE],
          by simp [hrlen], by simp [hblen]⟩
      | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
      | app cell _ _ | lam cell _ _ _ | letE cell _ _ _ | litNat cell _ _
      | litStr cell _ _ | proj cell _ _ =>
        exact (load_cell_ne cell ld (by decide)).elim

/-- `KernelCheck::peel_n_foralls_with_types` peels `n` syntactic `Forall` binders, returning the
inner body at opening depth `d + n` and extending `TypesRep` and `GhostScoped`. -/
theorem peel_n_foralls_with_types_spec {κ : _root_.Address → KKey} :
    ∀ (n : Nat) {d : Nat} {Γ : Nat → KExpr} {E : KExpr}
      {pe types r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 72057594037927936 →
      HasLeadingForallCells n h pe →
      Tm κ d Γ h 0 E pe →
      TypesRep κ Γ h d types →
      GhostScoped Γ d →
      ObsFn W "KernelCheck::peel_n_foralls_with_types" [pe, .field (n : F), types] h r h' cs →
      ∃ (fvs : List KExpr) (rest : KExpr) (Γ' : Nat → KExpr) (pbody ptypes : SourceValue F),
        r = .tuple [pbody, ptypes] ∧
        openPisAtFvars n E d = some (fvs, rest) ∧
        (∀ i < d, Γ' i = Γ i) ∧
        (∀ j < n, ∃ fv, fvs[j]? = some fv ∧ Γ' (d + j) = fv.fvarTypeD) ∧
        Tm κ (d + n) Γ' h' 0 rest pbody ∧
        TypesRep κ Γ' h' (d + n) ptypes ∧
        GhostScoped Γ' (d + n)
  | 0, d, Γ, E, pe, types, r, h, h', cs, _, _, hE, hty, hsc, ev => by
    match Obs.«KernelCheck::peel_n_foralls_with_types».obs ev with
    | .n0 _ hr hh _ =>
      subst hr hh
      exact ⟨[], E, Γ, pe, types, rfl, rfl, fun _ _ => rfl, fun _ hlt => absurd hlt (Nat.not_lt_zero _),
        by simpa using hE, by simpa using hty, by simpa using hsc⟩
    | .other_Forall _ _ _ _ _ _ hne .. | .other_other _ hne .. => exact absurd rfl hne
  | n + 1, d, Γ, E, pe, types, r, h, h', cs, hn, hnt, hE, hty, hsc, ev => by
    match Obs.«KernelCheck::peel_n_foralls_with_types».obs ev with
    | .n0 hv0 .. =>
      have := (Ingress.natCast_eq_zero_56 hn).mp (Value.field.inj hv0)
      omega
    | .other_other v40 _ ld hne .. =>
      obtain ⟨tp, bp, lp, hv, _⟩ := hnt.succ_forall ld
      exact absurd hv (hne [tp, bp, lp] rfl)
    | .other_Forall x_dom x_body w59 m76 _ v113 _ ld hm76 op_sub ev_rec _ =>
      have hv113 : v113 = .field (n : F) := by
        simpa [Nat.add_sub_cancel] using evalBinOp_sub_nat (by omega : 1 ≤ n + 1) op_sub
      subst hv113
      obtain ⟨tp, bp, lp, hv_nt, hnt_bo⟩ := hnt.succ_forall ld
      injection hv_nt with _ _ hxs_nt
      injection hxs_nt with h1 hxs_nt; injection hxs_nt with h2 _
      subst h1 h2
      obtain ⟨T, B, ℓ, rfl, hT, hB, _⟩ := hE.forallE_of_load ld
      obtain ⟨ext1, hty₁, hsc₁⟩ := push_binder_types hT hty hsc
      rw [← hm76] at ext1 hty₁
      have hB_open : Tm κ (d + 1) (Ghost.extend Γ d T) m76 0 (B.instantiate1 (.fvar d T)) x_body :=
        (hB.open_body (Ghost.extend_at Γ d T) (Ghost.extend_below Γ d T)).mono ext1
      obtain ⟨fvs', rest, Γ', pbody, ptypes, hr, hop', hag', hfv', hrest, hty', hsc'⟩ :=
        peel_n_foralls_with_types_spec n (d := d + 1) (by omega)
          (hnt_bo.mono ext1) hB_open hty₁ hsc₁ ev_rec
      refine ⟨.fvar d T :: fvs', rest, Γ', pbody, ptypes, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [openPisAtFvars, hop']
      · intro i hi
        exact (hag' i (by omega)).trans (Ghost.extend_below Γ d T i hi)
      · intro j hj
        cases j with
        | zero =>
          refine ⟨.fvar d T, rfl, ?_⟩
          rw [Nat.add_zero, hag' d (Nat.lt_succ_self d), Ghost.extend_at]
          rfl
        | succ j' =>
          obtain ⟨fv, hfv, hΓ⟩ := hfv' j' (by omega)
          refine ⟨fv, hfv, ?_⟩
          rwa [show d + (j' + 1) = d + 1 + j' by omega]
      · rwa [show d + (n + 1) = d + 1 + n by omega]
      · rwa [show d + (n + 1) = d + 1 + n by omega]
      · rwa [show d + (n + 1) = d + 1 + n by omega]

/-! ## Section 3: Multi-Member `BlockPeerReads`, Block-Mention, and `check_ctor_return_type` -/

/-- Multi-member observed metadata read correspondence for a `k`-member inductive block at `B`. -/
structure BlockPeerReads (c : ScopedCtx) (B : _root_.Address)
    (memberNames : List KKey) (nl nP : Nat)
    (memberNIdxs memberNCtors : List Nat) : Prop where
  len_nIdxs : memberNIdxs.length = memberNames.length
  len_nCtors : memberNCtors.length = memberNames.length
  len_lt : memberNames.length < 72057594037927936
  member_key : ∀ i < memberNames.length,
    memberNames[i]? = some (c.κ (iprjAddr B i))
  member_ind : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (mIdx : Nat) (T : KKey),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
    Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    memberNames[mIdx]? = some T →
    c.κ (ixAddr a) = T →
    ∃ (ty u blk : SourceValue F) (b' : Bytes.Address) (nIdx nCtors : Nat),
      memberNIdxs[mIdx]? = some nIdx ∧
      memberNCtors[mIdx]? = some nCtors ∧
      loadValue h' ptr = .ok (.construct kciEnum "Induct"
        [.field (nl : F), ty, .field (nP : F), .field (nIdx : F), .field (nCtors : F),
          u, blk, .field (mIdx : F)]) ∧
      Bytes.RepAddressRef addrTy h' b' blk ∧
      ixAddr b' = B
  peer_only_member : ∀ {addr ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {a : Bytes.Address} {nl' ty np ni nc u blk idx : SourceValue F} {b : Bytes.Address},
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
    c.allowedTop "Ingress::get_ci" [addr] h → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl', ty, np, ni, nc, u, blk, idx]) →
    Bytes.RepAddressRef addrTy h' b blk → ixAddr b = B →
    ∃ mIdx T, mIdx < memberNames.length ∧
      memberNames[mIdx]? = some T ∧
      idx = .field (mIdx : F) ∧
      c.κ (ixAddr a) = T

theorem caddr_is_peer_block_spec {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ a : Bytes.Address} {memberNames : List KKey} {nl nP : Nat}
    {memberNIdxs memberNCtors : List Nat}
    {ca bas r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hpeer : BlockPeerReads c B memberNames nl nP memberNIdxs memberNCtors)
    (hlf : RawRecordFacts c)
    (hgood : Good c.toCtx cs)
    (hscope : RawRecordCoverage c cs)
    (hca : Bytes.RepAddressRef addrTy h a ca)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b₀] bas)
    (ev : ObsFn W "KernelCheck::caddr_is_peer" [ca, bas] h r h' cs) :
    (r = .field 1 ∧ memberNames.contains (c.κ (ixAddr a)) = true) ∨
    (r = .field 0 ∧ memberNames.contains (c.κ (ixAddr a)) = false) := by
  match Obs.«KernelCheck::caddr_is_peer».obs ev with
  | .Induct (m2 := m2) (p9 := p9) (cs15 := cs15) (x_ba := xba) (ev17 := ev_ci)
      (ld11 := ld) (ev94 := ev_in) (hc111 := hc) .. =>
    subst hc
    have hg1 : Good c.toCtx cs15 := hgood.sub (fun x hx => by simp [hx])
    obtain ⟨cm, cb, xs, ind, b', idx, hcm, hb', rfl, hinfo, hcb, hxs, hind⟩ :=
      hlf.inductiveRead ca p9 h m2 cs15 a _ _ _ _ _ _ _ _ ev_ci (hscope _ _ (by simp)) hg1 hca ld
    have hbas' := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_ci.heap_extends hbas
    obtain ⟨_, hres⟩ := addr_list_contains_singleton_spec hbas' hb' ev_in
    rcases hres with ⟨hr1, heq⟩ | ⟨hr0, hne⟩
    · obtain ⟨mIdx, T, _, hmT, _, hκ⟩ :=
        hpeer.peer_only_member ev_ci (hscope _ _ (by simp)) hg1 hca ld hb' (heq.trans hb₀)
      refine Or.inl ⟨hr1, ?_⟩
      rw [hκ, List.contains_iff_mem]
      exact List.mem_of_getElem? hmT
    · refine Or.inr ⟨hr0, ?_⟩
      cases hcnt : memberNames.contains (c.κ (ixAddr a)) with
      | false => rfl
      | true =>
        exfalso
        have hmem := List.contains_iff_mem.mp hcnt
        obtain ⟨mIdx, hmIdx⟩ := List.getElem?_of_mem hmem
        obtain ⟨_, _, blk', b'', _, _, _, _, ld', hb'', hix⟩ :=
          hpeer.member_ind ca p9 h m2 cs15 a mIdx (c.κ (ixAddr a)) ev_ci hg1 hca hmIdx rfl
        rw [ld] at ld'
        simp only [Except.ok.injEq, Value.construct.injEq, List.cons.injEq] at ld'
        obtain ⟨-, -, -, -, -, -, -, -, hblk, -⟩ := ld'
        subst hblk
        exact hne ((repAddressRef_ixAddr_unique hb' hb'').trans (hix.trans hb₀.symm))
  | .other (v1 := v1) (m2 := m2) (p9 := p9) (cs15 := cs15) (ev17 := ev_ci)
      (ld11 := ld) (hne112 := hne_ind) (he116 := hr) (hc118 := hc) .. =>
    subst hc
    have hg1 : Good c.toCtx cs15 := hgood.sub (fun x hx => by simp [hx])
    refine Or.inr ⟨hr, ?_⟩
    cases hcnt : memberNames.contains (c.κ (ixAddr a)) with
    | false => rfl
    | true =>
      exfalso
      have hmem := List.contains_iff_mem.mp hcnt
      obtain ⟨mIdx, hmIdx⟩ := List.getElem?_of_mem hmem
      obtain ⟨ty', u', blk', b'', _, _, _, _, ld', _, _⟩ :=
        hpeer.member_ind ca p9 h m2 cs15 a mIdx (c.κ (ixAddr a)) ev_ci hg1 hca hmIdx rfl
      rw [ld] at ld'
      injection ld' with hv1
      exact hne_ind [_, ty', _, _, _, u', blk', _] rfl hv1

theorem expr_mentions_block_zero_block_spec {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ : Bytes.Address} {memberNames : List KKey} {nl nP : Nat}
    {memberNIdxs memberNCtors : List Nat} {d : Nat} {Γ : Nat → KExpr}
    {k : Nat} {E : KExpr} {pe bas : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hpeer : BlockPeerReads c B memberNames nl nP memberNIdxs memberNCtors)
    (hlf : RawRecordFacts c)
    (hgood : Good c.toCtx cs)
    (hscope : RawRecordCoverage c cs)
    (hE : TmExact c.κ d Γ h k E pe)
    (hnp : NoProjIn memberNames E = true)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b₀] bas)
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [pe, bas] h (.field 0) h' cs) :
    exprMemberFree memberNames E = true := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .BVar (ld12 := ld) .. =>
    obtain ⟨i, rfl, _, hcases⟩ := hE.bvar_of_load ld
    rcases hcases with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | .Srt (ld12 := ld) .. =>
    obtain ⟨_, rfl, _⟩ := hE.sort_of_load ld
    rfl
  | .Lit (ld12 := ld) .. =>
    rcases hE.lit_of_load ld with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  | .Const (cs66 := cs66) (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
    subst hc
    obtain ⟨a, ls, rfl, ha, _⟩ := hE.const_of_load ld
    have hg1 : Good c.toCtx cs66 := hgood.sub (fun x hx => by simp [hx])
    have hs1 : RawRecordCoverage c cs66 := hscope.sub (fun x hx => by simp [hx])
    rcases caddr_is_peer_block_spec hb₀ hpeer hlf hg1 hs1 ha hbas ev_peer with
      ⟨h01, _⟩ | ⟨_, hne⟩
    · exact nomatch h01
    · simp only [exprMemberFree, hne, Bool.not_false]
  | .App_n1 (he138 := hr) .. | .Lam_n1 (he226 := hr) .. | .Forall_n1 (he314 := hr) ..
  | .Let_n1 (he401 := hr) .. | .Let_other_n1 (he443 := hr) .. =>
    exact nomatch hr
  | .App_other (cs115 := cs1) (cs148 := cs2) (ld12 := ld) (ev117 := ev1) (hne141 := hne1)
      (ev150 := ev2) (hc167 := hc) .. =>
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hE.app_of_load ld
    simp only [NoProjIn, Bool.and_eq_true] at hnp
    rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hg1 : Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg2 : Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      have hmf := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg1 hs1 hf hnp.1 hbas ev1
      have hma := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg2 hs2 (ha.mono ev1.heap_extends)
        hnp.2 (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          ev1.heap_extends hbas) ev2
      simp [exprMemberFree, hmf, hma]
    · exact absurd hv1 hne1
  | .Lam_other (cs203 := cs1) (cs236 := cs2) (ld12 := ld) (ev205 := ev1) (hne229 := hne1)
      (ev238 := ev2) (hc255 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, ht, hb, _⟩ := hE.lam_of_load ld
    simp only [NoProjIn, Bool.and_eq_true] at hnp
    rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hg1 : Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg2 : Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      have hmt := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg1 hs1 ht hnp.1 hbas ev1
      have hmb := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg2 hs2 (hb.mono ev1.heap_extends)
        hnp.2 (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          ev1.heap_extends hbas) ev2
      simp [exprMemberFree, hmt, hmb]
    · exact absurd hv1 hne1
  | .Forall_other (cs291 := cs1) (cs324 := cs2) (ld12 := ld) (ev293 := ev1) (hne317 := hne1)
      (ev326 := ev2) (hc343 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, ht, hb, _⟩ := hE.forallE_of_load ld
    simp only [NoProjIn, Bool.and_eq_true] at hnp
    rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hg1 : Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg2 : Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      have hmt := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg1 hs1 ht hnp.1 hbas ev1
      have hmb := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg2 hs2 (hb.mono ev1.heap_extends)
        hnp.2 (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          ev1.heap_extends hbas) ev2
      simp [exprMemberFree, hmt, hmb]
    · exact absurd hv1 hne1
  | .Let_other_other (cs420 := cs2) (cs453 := cs3) (ld12 := ld) (ev380 := ev1) (ev422 := ev2)
      (hne446 := hne2) (ev455 := ev3) (hc472 := hc) .. =>
    obtain ⟨Et, Ev, Eb, rfl, _, hv, hb⟩ := hE.letE_of_load ld
    obtain ⟨hnp_b, hnp_v⟩ := noProjIn_of_instantiate1Lift hnp
    rcases expr_mentions_block_ret_bit ev2 with hv2_0 | hv2_1
    · rw [hv2_0] at ev2
      have hg2 : Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg3 : Good c.toCtx cs3 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs3 : RawRecordCoverage c cs3 := hscope.sub (fun x hx => by simp [hc, hx])
      have ext12 := ev1.heap_extends.trans ev2.heap_extends
      have hbas1 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev1.heap_extends hbas
      have hbas2 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ext12 hbas
      have hmb := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg3 hs3 (hb.mono ext12) hnp_b hbas2 ev3
      exact exprMemberFree_instantiate1Lift_true hmb fun hloose =>
        expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg2 hs2 (hv.mono ev1.heap_extends)
          (hnp_v hloose) hbas1 ev2
    · exact absurd hv2_1 hne2
  | .Proj (cs516 := cs1) (ld12 := ld) (ev518 := ev1) (hc535 := hc) .. =>
    obtain ⟨a, i, E1, _, rfl, _, he1⟩ := hE.proj_of_load ld
    simp only [NoProjIn, Bool.and_eq_true, Bool.not_eq_true'] at hnp
    have hg1 : Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
    have hs1 : RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
    have hm1 := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg1 hs1 he1 hnp.2 hbas ev1
    simp only [exprMemberFree, hnp.1, hm1, Bool.not_false, Bool.and_self]
termination_by cs.length
decreasing_by
  all_goals
    simp only [hc, List.length_cons, List.length_append]
    omega

theorem list_any_mentions_block_zero_block_spec {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ : Bytes.Address} {memberNames : List KKey} {nl nP : Nat}
    {memberNIdxs memberNCtors : List Nat} {d : Nat} {Γ : Nat → KExpr} {k : Nat} :
    ∀ {Es : List KExpr} {pes bas : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      ixAddr b₀ = B →
      BlockPeerReads c B memberNames nl nP memberNIdxs memberNCtors →
      RawRecordFacts c →
      Good c.toCtx cs →
      RawRecordCoverage c cs →
      RepList kexprListEnum (fun h₀ X p₀ => TmExact c.κ d Γ h₀ k X p₀) h Es pes →
      (∀ e ∈ Es, NoProjIn memberNames e = true) →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b₀] bas →
      ObsFn W "KernelCheck::list_any_mentions_block" [pes, bas] h (.field 0) h' cs →
      ∀ e ∈ Es, exprMemberFree memberNames e = true
  | _, _, _, _, _, _, _, _, _, _, _, .nil cell, _, _, ev => fun _ hm => nomatch hm
  | _, _, bas, h, h', cs, hb₀, hpeer, hlf, hgood, hscope, .cons cell he hes, hnp, hbas, ev => by
    match Obs.«KernelCheck::list_any_mentions_block».obs ev with
    | .Nil (ld12 := ld) .. => exact (load_cell_ne cell ld (by decide)).elim
    | .Cons_n1 (he75 := hr) .. => exact nomatch hr
    | .Cons_other (cs52 := cs1) (cs85 := cs2) (ld12 := ld) (ev54 := ev1)
        (hne78 := hne1) (ev87 := ev2) (hc104 := hc) .. =>
      subst hc
      obtain ⟨-, hxs⟩ := load_cell cell ld
      injection hxs with h1 h2; injection h2 with h2; subst h1 h2
      rcases expr_mentions_block_ret_bit ev1 with hv0 | hv1
      · rw [hv0] at ev1
        have hg1 : Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hx])
        have hs1 : RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hx])
        have hg2 : Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hx])
        have hs2 : RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hx])
        have hm_hd := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg1 hs1 he
          (hnp _ List.mem_cons_self) hbas ev1
        have hm_tl := list_any_mentions_block_zero_block_spec hb₀ hpeer hlf hg2 hs2
          (repList_heapMono₂ kexprListEnum tmExact_heapMono₂ ev1.heap_extends hes)
          (fun x hx => hnp x (List.mem_cons_of_mem _ hx))
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
            ev1.heap_extends hbas) ev2
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact hm_hd
        · exact hm_tl x hxtl
      · exact absurd hv1 hne1

/-- Multi-member `KernelCheck::check_ctor_return_type` inversion for member `mIdx` (`T`) of block
`B`, yielding `NoTopLetSpine (nP + nF)`, exact constructor residual shape (`structCtorResidOk`),
and block-member-free index arguments (`∀ a ∈ es, exprMemberFree memberNames a = true`). -/
theorem check_ctor_return_type_block_spec {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ : Bytes.Address} {memberNames : List KKey} {mIdx : Nat} {T : KKey}
    {lps : List LevelParam} {nP nIdx nF : Nat}
    {memberNIdxs memberNCtors : List Nat} {Γ : Nat → KExpr} {raw_cty cty : KExpr}
    {pcty pblk r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmIdx_lt : mIdx < memberNames.length)
    (hmT : memberNames[mIdx]? = some T)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnPF_lt : nP + nF < 144115188075855872)
    (hnPI_lt : nP + nIdx < 144115188075855872)
    (hpeer : BlockPeerReads c B memberNames lps.length nP memberNIdxs memberNCtors)
    (hlf : RawRecordFacts c)
    (hgood : Good c.toCtx cs)
    (hscope : RawRecordCoverage c cs)
    (hcty : RawTmExact c.κ 0 Γ h 0 raw_cty cty pcty)
    (hnp : NoProjIn memberNames cty = true)
    (hblk : Bytes.RepAddressRef addrTy h b₀ pblk)
    (ev : ObsFn W "KernelCheck::check_ctor_return_type"
      [pcty, .field (nP : F), .field (nIdx : F), .field (nF : F),
        .field (lps.length : F), pblk, .field (mIdx : F)] h r h' cs) :
    NoTopLetSpine (nP + nF) h' pcty ∧
    ∃ (rcbs : List (KExpr × BinderMeta)) (rargs : List KExpr)
      (cbs : List (KExpr × BinderMeta)) (es : List KExpr),
      raw_cty.stripPis (nP + nF) =
        some (rcbs, Expr.mkAppN (.const T (lps.map .param)) rargs) ∧
      rcbs.length = nP + nF ∧
      cty.stripPis (nP + nF) =
        some (cbs, Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt nF nP ++ es)) ∧
      cbs.length = nP + nF ∧
      es.length = nIdx ∧
      Ix.Kernel.structCtorResidOk T lps nP nF nIdx
        (Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt nF nP ++ es)) = true ∧
      ∀ a ∈ es, exprMemberFree memberNames a = true := by
  match Obs.«KernelCheck::check_ctor_return_type».obs ev with
  | .run (v1 := v1) (m2 := m2) (m41 := m41) (x_head := xhd) (x_args := xargs)
      (x_head_addr := xhda) (x_lvls := xlvls) (m109 := m109) (cs119 := cs_par)
      (m147 := m147) (cs157 := cs_lvls) (m197 := m197) (m234 := m234)
      (v278 := vdrop) (m279 := m279)
      (m309 := m309) (m333 := m333) (v356 := v_any) (m359 := m359) (cs367 := cs_any)
      (op37 := op_pf) (ev14 := ev_peel) (ev54 := ev_sp) (ld90 := ld_hd)
      (ev121 := ev_par) (ev159 := ev_lvls) (ev207 := ev_len) (op229 := op_pi)
      (heq232 := heq_len) (ev246 := ev_bvars) (ev291 := ev_drop)
      (hm319 := hm309) (hm341 := hm333) (ev369 := ev_any) (heq392 := heq_any)
      (he396 := hh') (hc397 := hc) .. =>
    subst hc hh'
    rw [evalBinOp_add_nat nP nF op_pf] at ev_peel
    obtain ⟨hm2, rcbs, rbody, cbs, body, hstR, hstrip, hrcbs_len, hcbs_len, hbody⟩ :=
      peel_n_foralls_raw_bounded_spec (nP + nF) (by omega) hcty ev_peel
    subst hm2
    rw [Nat.zero_add] at hbody
    obtain ⟨hd, sp, RH, H, RAs, As, htup, hH, _, hAs, rfl, rfl⟩ :=
      collect_spine_raw_spec hbody ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    have ext_sp := ev_sp.heap_extends
    have hsp0 : NoTopLetSpine 0 m41 v1 := collect_spine_const_noTopLetSpine hbody ev_sp ld_hd
    have hsp_peel : NoTopLetSpine (nP + nF) m41 pcty :=
      peel_n_foralls_noTopLetSpine_bounded (nP + nF) (by omega) hcty ev_peel ext_sp hsp0
    obtain ⟨a_hd, us_hd, rfl, rfl, ha_hd, hus_hd⟩ := hH.const_of_load ld_hd
    have hg_par : Good c.toCtx cs_par := hgood.sub (fun x hx => by simp [hx])
    have hs_par : RawRecordCoverage c cs_par := hscope.sub (fun x hx => by simp [hx])
    have hblk_41 := Bytes.repAddressRef_heapMono₂ addrTy ext_sp hblk
    have hpar_T : c.κ (ixAddr a_hd) = T := by
      match Obs.«KernelCheck::assert_return_head_is_parent».obs ev_par with
      | .run (m2 := mp2) (p9 := p9) (cs15 := csp1) (x_ii := xii)
          (ev17 := ev_ci) (ld11 := ld_ind) (ev112 := ev_aeq) (heq135 := heq1)
          (heq163 := heq_ii) (hc168 := hcp) .. =>
        subst hcp
        have hgp1 : Good c.toCtx csp1 := hg_par.sub (fun x hx => by simp [hx])
        obtain ⟨cm, cb, xs, ind, b', idx, hcm, hb', hidx_eq, hinfo, hcb, hxs, hind⟩ :=
          hlf.inductiveRead xhda p9 m41 mp2 csp1 a_hd _ _ _ _ _ _ _ _ ev_ci (hs_par _ _ (by simp)) hgp1 ha_hd ld_ind
        obtain ⟨hv_eq, _⟩ := Lib.address_eq_spec ev_aeq hb'
          (Bytes.repAddressRef_heapMono₂ addrTy ev_ci.heap_extends hblk_41)
        rw [heq1] at hv_eq
        by_cases hb_eq : b' = b₀
        · subst hb_eq
          obtain ⟨mIdx', T', hmIdx'_lt, hmT', hidx_f, hκ'⟩ :=
            hpeer.peer_only_member ev_ci (hs_par _ _ (by simp)) hgp1 ha_hd ld_ind hb' hb₀
          have hfeq : (.field (mIdx' : F) : SourceValue F) = .field (mIdx : F) :=
            hidx_f.symm.trans heq_ii
          have hmIdx_eq : mIdx' = mIdx :=
            nat_eq_of_field_eq_bounded (by have := hpeer.len_lt; omega)
              (by have := hpeer.len_lt; omega) hfeq
          subst hmIdx_eq
          rw [hmT] at hmT'; injection hmT' with hTeq; subst hTeq
          exact hκ'
        · simp [hb_eq] at hv_eq
    have ext_par := ev_par.heap_extends
    have hbnd_lvls : IxVM.Consistency.Bounded cs_lvls :=
      (hgood.sub (fun x hx => by simp [hx])).2
    obtain ⟨hus_eq, hm147⟩ := assert_lvls_are_params_spec lps.length 0 (by omega) hbnd_lvls
      (hus_hd.mono ext_par) ev_lvls
    rw [hm147] at ev_len
    have hus_lps : us_hd = lps.map .param := by
      rw [hus_eq]; conv_rhs => rw [hlps]
      simp [Nat.zero_add]
    have hAs_109 := repList_heapMono₂ kexprListEnum tmExact_heapMono₂ ext_par hAs
    obtain ⟨hv_len, hm197⟩ := klength_exact ev_len hAs_109
    rw [hm197] at ev_bvars
    rw [evalBinOp_add_nat nP nIdx op_pi, hv_len] at heq_len
    have hAs_lt : As.length < 549755813888 :=
      RomBound.bounded_length_lt hgood.2
        (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [xargs], m147⟩)
        (by simp) List.mem_cons_self (by rw [hm147]; exact hAs_109)
    have hAs_len : As.length = nP + nIdx :=
      nat_eq_of_field_eq_bounded (by omega) (by omega) heq_len
    obtain ⟨hm234, hAs_take⟩ := assert_first_args_are_param_bvars_bounded_go (nP := nP) (nF := nF)
      (by omega) nP 0 (by omega) (Nat.zero_le nP) hAs_109 ev_bvars
    rw [hm234] at ev_drop
    have hAs_take' : As.take nP = Ix.Kernel.structPsAt nF nP := by
      rw [hAs_take]; simp [Ix.Kernel.structPsAt, Nat.add_comm nF nP]
    obtain ⟨_, hAs_drop, hm279⟩ := kdrop_exact_bounded (by omega) ev_drop hAs_109
    rw [hm279] at hm333 hm309
    have ext_nil : Heap.Extends m109 m333 := by rw [hm333]; exact Heap.Extends.snoc _ _
    have ext_cons : Heap.Extends m333 m309 := by rw [hm309]; exact Heap.Extends.snoc _ _
    have ext_bas : Heap.Extends m109 m309 := ext_nil.trans ext_cons
    have hnil_cell : m309[m109.length]? = some (.construct addrListEnum "Nil" []) :=
      ext_cons.getElem?_eq (by rw [hm333]; simp)
    have hcons_cell :
        m309[m333.length]? =
          some (.construct addrListEnum "Cons" [pblk, .ptr (.enum addrListEnum) m109.length]) := by
      rw [hm309]; simp
    have hblk_309 := Bytes.repAddressRef_heapMono₂ addrTy
      (ext_sp.trans (ext_par.trans ext_bas)) hblk
    have hbas_309 : RepList addrListEnum (Bytes.RepAddressRef addrTy) m309 [b₀]
        (.ptr (.enum addrListEnum) m333.length) :=
      RepLinkedList.cons hcons_cell hblk_309 (RepLinkedList.nil hnil_cell)
    have hnp_body : NoProjIn memberNames (Expr.mkAppN (.const (c.κ (ixAddr a_hd)) us_hd) As) = true :=
      (noProjIn_stripPis hstrip hnp).2
    have hnp_As : ∀ a ∈ As, NoProjIn memberNames a = true := by
      have hga := (noProjIn_getApp hnp_body).2
      rwa [getAppArgs_mkAppN_const] at hga
    have hnp_drop : ∀ a ∈ As.drop nP, NoProjIn memberNames a = true :=
      fun a ha => hnp_As a (List.mem_of_mem_drop ha)
    rw [heq_any] at ev_any
    have hg_any : Good c.toCtx cs_any := hgood.sub (fun x hx => by simp [hx])
    have hs_any : RawRecordCoverage c cs_any := hscope.sub (fun x hx => by simp [hx])
    have hnoT_drop := list_any_mentions_block_zero_block_spec hb₀ hpeer hlf hg_any hs_any
      (repList_heapMono₂ kexprListEnum tmExact_heapMono₂ ext_bas hAs_drop)
      hnp_drop hbas_309 ev_any
    have ext_end : Heap.Extends m41 h' :=
      ext_par.trans (ext_bas.trans ev_any.heap_extends)
    have hdrop_len : (As.drop nP).length = nIdx := by rw [List.length_drop, hAs_len]; omega
    have hresid : Ix.Kernel.structCtorResidOk T lps nP nF nIdx
        (Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt nF nP ++ As.drop nP)) = true := by
      unfold Ix.Kernel.structCtorResidOk
      rw [nat_getAppFn_mkAppN, getAppArgs_mkAppN_const]
      have hps_len : (Ix.Kernel.structPsAt (md := .anon) nF nP).length = nP := by
        simp [Ix.Kernel.structPsAt]
      simp [Expr.getAppFn, hps_len, hdrop_len]
    refine ⟨hsp_peel.mono ext_end, rcbs, RAs, cbs, As.drop nP, ?_, hrcbs_len, ?_, hcbs_len,
      hdrop_len, hresid, hnoT_drop⟩
    · rw [hpar_T, hus_lps] at hstR; exact hstR
    · rw [hpar_T, hus_lps] at hstrip
      have hsplit : As = As.take nP ++ As.drop nP := (List.take_append_drop nP As).symm
      rw [hsplit, hAs_take'] at hstrip
      exact hstrip

/-! ## Section 4: Gate G2 (`check_ctor_uniform_occs` → `uNestCanonCrest` + `uNestOcc = false`) -/

private theorem assert_uniform_params_go {κ : _root_.Address → KKey} {nP k : Nat}
    (hnP_lt : nP < 72057594037927936) (hdepth_lt : nP + k < 9223372036854775808) :
    ∀ (rem i : Nat) {args : List KExpr} {pargs r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      rem = nP - i →
      i ≤ nP →
      RepList kexprListEnum (fun h₀ X p₀ => TmExact κ nP (fun _ => .sort .zero) h₀ k X p₀) h args pargs →
      ObsFn W "KernelModeled::assert_uniform_params"
        [pargs, .field (nP : F), .field ((nP + k : Nat) : F), .field (i : F)] h r h' cs →
      h' = h ∧ args.take rem = (List.range rem).map (fun t => .fvar (i + t) (.sort .zero))
  | 0, i, args, pargs, r, h, h', cs, hrem, hle, _, ev => by
    have hi_eq : i = nP := by omega
    subst i
    match Obs.«KernelModeled::assert_uniform_params».obs ev with
    | .n0 _ _ hh _ => exact ⟨hh, rfl⟩
    | .other _ _ _ _ _ _ _ _ op hne .. =>
      rw [evalBinOp_sub_nat (Nat.le_refl nP) op, Nat.sub_self] at hne
      exact absurd rfl hne
  | rem + 1, i, args, pargs, r, h, h', cs, hrem, hle, hargs, ev => by
    match Obs.«KernelModeled::assert_uniform_params».obs ev with
    | .n0 op .. =>
      have hsub : (.field ((0 : Nat) : F) : SourceValue F) = .field (((nP - i : Nat) : F)) := by
        simpa using evalBinOp_sub_nat hle op
      have heq := nat_eq_of_field_eq_bounded (by decide) (by omega) hsub
      omega
    | .other _ xarg xrest v_seg m_seg _ _ v_inc _ _ ld_cons sg hv1 op_inc ev_rec _ =>
      subst hv1
      obtain ⟨arg, rest, rfl, harg, hrest⟩ := RepList.cons_of_load hargs ld_cons
      cases sg with
      | other _ _ _ hr _ _ => exact absurd (Value.field.inj hr) one_ne_zero
      | BVar xj _ v_sub y_sub x_d1 ld_bv op_d1 op_sub1 op_sub2 ev_iz _ =>
        obtain ⟨jf, rfl, hsmall, hbv⟩ := harg.bvar_of_load ld_bv
        have hx_d1 : x_d1 = .field ((nP + k - 1 : Nat) : F) :=
          evalBinOp_sub_nat (by omega : 1 ≤ nP + k) op_d1
        subst hx_d1
        have hy_sub : y_sub = .field ((nP + k - 1 - i : Nat) : F) :=
          evalBinOp_sub_nat (by omega : i ≤ nP + k - 1) op_sub1
        subst hy_sub
        obtain ⟨hiz, hm_seg⟩ := Lib.is_zero_spec ev_iz
        subst hm_seg
        simp only [evalBinOp, Except.ok.injEq] at op_sub2
        subst op_sub2
        have hzero_f : jf - ((nP + k - 1 - i : Nat) : F) = 0 := by
          by_cases h0 : (Value.field (jf - ((nP + k - 1 - i : Nat) : F)) : SourceValue F) =
              Value.field 0
          · exact Value.field.inj h0
          · rw [ite_eq_right h0] at hiz
            exact absurd (Value.field.inj hiz) one_ne_zero
        have hjf_eq : jf = ((nP + k - 1 - i : Nat) : F) := sub_eq_zero.mp hzero_f
        have hj_val : ZMod.val jf = nP + k - 1 - i := by
          rw [hjf_eq]
          exact ZMod.val_natCast_of_lt
            (Nat.lt_trans (by omega : nP + k - 1 - i < 9223372036854775808) (by decide))
        have harg_eq : arg = .fvar i (.sort .zero) := by
          rcases hbv with ⟨hlt, _⟩ | ⟨hk, _, rfl⟩
          · omega
          · congr 1
            unfold fvIdx
            omega
        rw [evalBinOp_add_one i op_inc] at ev_rec
        obtain ⟨hh_rec, htake⟩ := assert_uniform_params_go hnP_lt hdepth_lt rem (i + 1)
          (by omega) (by omega) hrest ev_rec
        refine ⟨hh_rec, ?_⟩
        rw [harg_eq, List.take_succ_cons, htake, List.range_succ_eq_map]
        simp only [List.map_cons, Nat.add_zero, List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro t _
        congr 1; omega

private theorem spineChain_exact_descent_noProj {κ : _root_.Address → KKey} {bad : List KKey}
    {d k M : Nat} {Γ : Nat → KExpr} {h₀ h : Heap F} {e hd : SourceValue F}
    {ps : List (SourceValue F)}
    (ext₀ : Heap.Extends h₀ h)
    (sc : Core.SpineChain h e hd ps) :
    ∀ {E : KExpr},
      TmExact κ d Γ h₀ k E e →
      NoProjIn bad E = true →
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) e n → M + n < 9223372036854775808) →
      ∃ H As,
        TmExact κ d Γ h₀ k H hd ∧
        NoProjIn bad H = true ∧
        (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) hd n → M + n < 9223372036854775808) ∧
        List.Forall₂ (fun X p =>
          TmExact κ d Γ h₀ k X p ∧
          NoProjIn bad X = true ∧
          (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) p n → M + n < 9223372036854775808))
          As ps ∧
        E = Expr.mkAppN H As := by
  induction sc with
  | head _ _ =>
    intro E hE hnp hhd
    exact ⟨E, [], hE, hnp, hhd, .nil, rfl⟩
  | app ld _ ih =>
    intro E hE hnp hhd
    cases hE with
    | @app _ _ fp₀ ap₀ Ef Ea cell₀ hf ha =>
      obtain ⟨-, hxs⟩ := load_cell (ext₀.getElem?_eq cell₀) ld
      injection hxs with h1 hxs; injection hxs with h2 _
      subst h1 h2
      simp only [NoProjIn, Bool.and_eq_true] at hnp
      have hhd_f : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) fp₀ n → M + n < 9223372036854775808 := by
        intro n dstep
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hhd_a : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) ap₀ n → M + n < 9223372036854775808 := by
        intro n dstep
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      obtain ⟨H, As, hH, hH_np, hH_d, hAs, rfl⟩ := ih hf hnp.1 hhd_f
      exact ⟨H, As ++ [Ea], hH, hH_np, hH_d,
        Core.forall₂_append hAs (.cons ⟨ha, hnp.2, hhd_a⟩ .nil),
        (mkAppN_append_singleton H As Ea).symm⟩
    | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
    | lam cell₀ _ _ _ | forallE cell₀ _ _ _ | letE cell₀ _ _ _ | litNat cell₀ _ _
    | litStr cell₀ _ _ | proj cell₀ _ _ =>
      exact (load_cell_ne (ext₀.getElem?_eq cell₀) ld (by decide)).elim

private theorem collect_spine_exact_descent_noProj {κ : _root_.Address → KKey} {bad : List KKey}
    {d k M : Nat} {Γ : Nat → KExpr} {h₀ h h' : Heap F} {E : KExpr} {pe r : SourceValue F}
    {cs : List (Call F)}
    (ext₀ : Heap.Extends h₀ h)
    (hE : TmExact κ d Γ h₀ k E pe)
    (hnp : NoProjIn bad E = true)
    (hhd : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) pe n → M + n < 9223372036854775808)
    (ev : ObsFn W "KernelTypes::collect_spine" [pe] h r h' cs) :
    ∃ hd sp H As,
      r = .tuple [hd, sp] ∧
      TmExact κ d Γ h₀ k H hd ∧
      NoProjIn bad H = true ∧
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) hd n → M + n < 9223372036854775808) ∧
      RepList kexprListEnum (fun _ X p₀ =>
        TmExact κ d Γ h₀ k X p₀ ∧
        NoProjIn bad X = true ∧
        (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) p₀ n → M + n < 9223372036854775808))
        h' As sp ∧
      E = Expr.mkAppN H As := by
  obtain ⟨hd, sp, ps, rfl, hch, -, hrep⟩ := Core.collect_spine_chain ev
  obtain ⟨H, As, hH, hH_np, hH_d, hAs, hmk⟩ :=
    spineChain_exact_descent_noProj ext₀ hch hE hnp hhd
  exact ⟨hd, sp, H, As, rfl, hH, hH_np, hH_d, Core.repList_of_eq_forall₂ hrep hAs, hmk⟩

private theorem repList_drop_const {α : Type} {P : α → SourceValue F → Prop}
    {xs : List α} {l r : SourceValue F} {cnt : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hcnt : cnt < 18446744069414584321)
    (ev : ObsFn W Obs.Names.«Lists::drop<&KernelTypes::KExprNode>» [l, .field (cnt : F)] h r h' cs)
    (hl : RepList kexprListEnum (fun _ x p => P x p) h xs l) :
    cnt ≤ xs.length ∧ RepList kexprListEnum (fun _ x p => P x p) h (xs.drop cnt) r ∧ h' = h := by
  have hval : ZMod.val (cnt : F) = cnt := ZMod.val_natCast_of_lt hcnt
  have hres := Lib.Lists.drop_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
    (R := fun _ x p => P x p) cnt hval
    (by rw [Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)
  rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, hval] at hres
  exact hres

private theorem repList_imp {en : String} {α : Type} {R₁ R₂ : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p : SourceValue F}
    (himp : ∀ x v, R₁ h x v → R₂ h x v)
    (hl : RepList en R₁ h xs p) : RepList en R₂ h xs p := by
  induction hl with
  | nil cell => exact .nil cell
  | cons cell hd _ ih => exact .cons cell (himp _ _ hd) ih

/-! Mutual induction for `check_uniform_ind_occs` and `check_uniform_ind_occs_list` (Gate G2). -/

mutual

private theorem check_uniform_ind_occs_go {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ : Bytes.Address} {memberNames : List KKey} {lps : List LevelParam} {nP : Nat}
    {memberNIdxs memberNCtors : List Nat} {h₀ : Heap F}
    (hb₀ : ixAddr b₀ = B)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hpeer : BlockPeerReads c B memberNames lps.length nP memberNIdxs memberNCtors)
    (hlf : RawRecordFacts c)
    {k : Nat} {E : KExpr} {pe bas r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ext₀ : Heap.Extends h₀ h)
    (hhd : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) pe n → nP + k + n < 9223372036854775808)
    (hgood : Good c.toCtx cs)
    (hscope : RawRecordCoverage c cs)
    (hE : TmExact c.κ nP (fun _ => .sort .zero) h₀ k E pe)
    (hnp : NoProjIn memberNames E = true)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b₀] bas)
    (ev : ObsFn W "KernelModeled::check_uniform_ind_occs"
      [pe, bas, .field (lps.length : F), .field (nP : F), .field ((nP + k : Nat) : F)] h r h' cs) :
    uNestOcc memberNames 0 0 (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP E) =
      false := by
  have hdepth_lt : nP + k < 9223372036854775808 := by
    cases hE with
    | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
    | app cell₀ _ _ | lam cell₀ _ _ _ | forallE cell₀ _ _ _ | letE cell₀ _ _ _
    | litNat cell₀ _ _ | litStr cell₀ _ _ | proj cell₀ _ _ =>
      have := hhd 0 (.here cell₀ (by simp [Value.type]))
      omega
  cases Obs.«KernelModeled::check_uniform_ind_occs».obs ev with
  | n0 m1 cs_mb ev_mb _ _ hc =>
    have hg_mb : Good c.toCtx cs_mb := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_mb : RawRecordCoverage c cs_mb := hscope.sub (fun x hx => by simp [hc, hx])
    have hmf := expr_mentions_block_zero_block_spec hb₀ hpeer hlf hg_mb hs_mb
      (hE.mono ext₀) hnp hbas ev_mb
    exact uNestOcc_uReplaceApps_of_memberFree hmf
  | other_Const_n1 v1 m1 cs_mb xca xus m2 cs_peer v3 m3 cs_lvls ev_mb _ ld_c ev_peer ev_lvls
      hnp0 _ _ hc =>
    have hnP_eq : nP = 0 :=
      nat_eq_of_field_eq_bounded (by omega) (by decide) hnp0
    subst hnP_eq
    have ext₁ := ext₀.trans ev_mb.heap_extends
    obtain ⟨a, us, rfl, ha, hus⟩ := (hE.mono ext₁).const_of_load ld_c
    have hg_peer : Good c.toCtx cs_peer := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_peer : RawRecordCoverage c cs_peer := hscope.sub (fun x hx => by simp [hc, hx])
    have hbas₁ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_mb.heap_extends hbas
    rcases caddr_is_peer_block_spec hb₀ hpeer hlf hg_peer hs_peer ha hbas₁ ev_peer with
      ⟨_, hmem⟩ | ⟨h10, _⟩
    · have hbnd_lvls : IxVM.Consistency.Bounded cs_lvls :=
        (hgood.sub (fun x hx => by simp [hc, hx])).2
      obtain ⟨hus_eq, _⟩ := assert_lvls_are_params_spec lps.length 0 (by omega) hbnd_lvls
        (hus.mono ev_peer.heap_extends) ev_lvls
      have hus_lps : us = lps.map .param := by
        rw [hus_eq]
        calc List.map (fun i => Level.param (0 + i)) (List.range lps.length)
            = List.map Level.param (List.range lps.length) :=
              List.map_congr_left (fun i _ => by simp)
          _ = lps.map Level.param := by rw [← hlps]
      rw [hus_lps]
      simpa [Expr.mkAppN] using
        uNestOcc_uReplaceApps_peer_app (names := memberNames) (us := lps.map .param) (n := 0)
          (c := c.κ (ixAddr a)) (args := []) hmem rfl (fun _ hx => nomatch hx)
    · exact absurd (Value.field.inj h10) one_ne_zero
  | other_Const_other v1 m1 cs_mb xca xus v2 m2 cs_peer ev_mb _ ld_c ev_peer hne1 _ _ hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    obtain ⟨a, us, rfl, ha, _⟩ := (hE.mono ext₁).const_of_load ld_c
    have hg_peer : Good c.toCtx cs_peer := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_peer : RawRecordCoverage c cs_peer := hscope.sub (fun x hx => by simp [hc, hx])
    have hbas₁ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_mb.heap_extends hbas
    rcases caddr_is_peer_block_spec hb₀ hpeer hlf hg_peer hs_peer ha hbas₁ ev_peer with
      ⟨hr1, _⟩ | ⟨_, hnot⟩
    · exact absurd hr1 hne1
    · exact uNestOcc_uReplaceApps_of_memberFree (by simp only [exprMemberFree, hnot, Bool.not_false])
  | other_App_Const_n1 v1 m1 cs_mb w1 w2 m2 cs_sp xhd xargs xca xus m3 cs_peer v4 m4 cs_lvls
      v5 m5 cs_lt v6 m6 cs_len v7 m7 cs_up cs_list v8 m8 cs_drop
      ev_mb _ ld_app ev_sp ld_hd ev_peer ev_lvls ev_len ev_lt hv5 ev_up ev_drop ev_list hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    obtain ⟨hd', sp', H, As, htup, hH, hH_np, hH_d, hAs, rfl⟩ :=
      collect_spine_exact_descent_noProj ext₁ hE hnp hhd ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    have ext₂ := ext₁.trans ev_sp.heap_extends
    obtain ⟨a, us, rfl, ha, hus⟩ := (hH.mono ext₂).const_of_load ld_hd
    have hg_peer : Good c.toCtx cs_peer := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_peer : RawRecordCoverage c cs_peer := hscope.sub (fun x hx => by simp [hc, hx])
    have hbas₂ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      (ev_mb.heap_extends.trans ev_sp.heap_extends) hbas
    rcases caddr_is_peer_block_spec hb₀ hpeer hlf hg_peer hs_peer ha hbas₂ ev_peer with
      ⟨_, hmem⟩ | ⟨h10, _⟩
    · have hbnd_lvls : IxVM.Consistency.Bounded cs_lvls :=
        (hgood.sub (fun x hx => by simp [hc, hx])).2
      obtain ⟨hus_eq, _⟩ := assert_lvls_are_params_spec lps.length 0 (by omega) hbnd_lvls
        (hus.mono ev_peer.heap_extends) ev_lvls
      have hus_lps : us = lps.map .param := by
        rw [hus_eq]
        calc List.map (fun i => Level.param (0 + i)) (List.range lps.length)
            = List.map Level.param (List.range lps.length) :=
              List.map_congr_left (fun i _ => by simp)
          _ = lps.map Level.param := by rw [← hlps]
      rw [hus_lps]
      have ext_2_to_5 : Heap.Extends m2 m5 :=
        ev_peer.heap_extends.trans (ev_lvls.heap_extends.trans
          (ev_len.heap_extends.trans ev_lt.heap_extends))
      have hAs_5_const := repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ h => h) ext_2_to_5 hAs
      have hAs_5_tm : RepList kexprListEnum
          (fun h₁ X p₀ => TmExact c.κ nP (fun _ => .sort .zero) h₁ k X p₀) m5 As xargs :=
        repList_imp (fun _ _ hp => hp.1.mono (ext₂.trans ext_2_to_5)) hAs_5_const
      obtain ⟨hm7, htake⟩ := assert_uniform_params_go hnP_lt hdepth_lt nP 0 (by omega)
        (Nat.zero_le nP) hAs_5_tm ev_up
      rw [hm7] at ev_drop
      obtain ⟨_, hAs_drop, hm8⟩ := repList_drop_const (by omega) ev_drop hAs_5_const
      rw [hm8] at ev_list
      have ext_5 : Heap.Extends h₀ m5 := ext₂.trans ext_2_to_5
      have hbas_5 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ext_2_to_5 hbas₂
      have hg_list : Good c.toCtx cs_list := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_list : RawRecordCoverage c cs_list := hscope.sub (fun x hx => by simp [hc, hx])
      have hdrop := check_uniform_ind_occs_list_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext_5 hg_list hs_list hAs_drop hbas_5 ev_list
      have htake' : As.take nP = uNestPhs nP := by
        rw [htake]; simp [uNestPhs]
      exact uNestOcc_uReplaceApps_peer_app hmem htake' hdrop
    · exact absurd (Value.field.inj h10) one_ne_zero
  | other_App_Const_other v1 m1 cs_mb w1 w2 m2 cs_sp xhd xargs xca xus v2 m3 cs_peer cs_list
      ev_mb _ ld_app ev_sp ld_hd ev_peer hne1 ev_list hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    obtain ⟨hd', sp', H, As, htup, hH, hH_np, hH_d, hAs, rfl⟩ :=
      collect_spine_exact_descent_noProj ext₁ hE hnp hhd ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    have ext₂ := ext₁.trans ev_sp.heap_extends
    obtain ⟨a, us, rfl, ha, _⟩ := (hH.mono ext₂).const_of_load ld_hd
    have hg_peer : Good c.toCtx cs_peer := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_peer : RawRecordCoverage c cs_peer := hscope.sub (fun x hx => by simp [hc, hx])
    have hbas₂ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      (ev_mb.heap_extends.trans ev_sp.heap_extends) hbas
    rcases caddr_is_peer_block_spec hb₀ hpeer hlf hg_peer hs_peer ha hbas₂ ev_peer with
      ⟨hr1, _⟩ | ⟨_, hnot⟩
    · exact absurd hr1 hne1
    · have hH_occ : uNestOcc memberNames 0 0
          (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP
            (.const (c.κ (ixAddr a)) us)) = false :=
        uNestOcc_uReplaceApps_of_memberFree (by simp only [exprMemberFree, hnot, Bool.not_false])
      have ext₃ := ext₂.trans ev_peer.heap_extends
      have hAs₃ := repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ h => h) ev_peer.heap_extends hAs
      have hbas₃ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_peer.heap_extends hbas₂
      have hg_list : Good c.toCtx cs_list := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_list : RawRecordCoverage c cs_list := hscope.sub (fun x hx => by simp [hc, hx])
      have hAs_occ := check_uniform_ind_occs_list_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₃ hg_list hs_list hAs₃ hbas₃ ev_list
      exact uNestOcc_uReplaceApps_mkAppN As hH_occ hAs_occ
  | other_App_other v1 m1 cs_mb w1 w2 m2 cs_sp xhd xargs v_hd v_r1 m3 cs_hd cs_list
      ev_mb _ ld_app ev_sp _ _ ev_hd ev_list hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    obtain ⟨hd', sp', H, As, htup, hH, hH_np, hH_d, hAs, rfl⟩ :=
      collect_spine_exact_descent_noProj ext₁ hE hnp hhd ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    have ext₂ := ext₁.trans ev_sp.heap_extends
    have hbas₂ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      (ev_mb.heap_extends.trans ev_sp.heap_extends) hbas
    have hg_hd : Good c.toCtx cs_hd := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_hd : RawRecordCoverage c cs_hd := hscope.sub (fun x hx => by simp [hc, hx])
    have hH_occ := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
      ext₂ hH_d hg_hd hs_hd hH hH_np hbas₂ ev_hd
    have ext₃ := ext₂.trans ev_hd.heap_extends
    have hAs₃ := repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ h => h) ev_hd.heap_extends hAs
    have hbas₃ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_hd.heap_extends hbas₂
    have hg_list : Good c.toCtx cs_list := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_list : RawRecordCoverage c cs_list := hscope.sub (fun x hx => by simp [hc, hx])
    have hAs_occ := check_uniform_ind_occs_list_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
      ext₃ hg_list hs_list hAs₃ hbas₃ ev_list
    exact uNestOcc_uReplaceApps_mkAppN As hH_occ hAs_occ
  | other_Lam v1 m1 cs_mb xt xb w_l v2 m2 cs_t cs_b v_inc ev_mb _ ld_lam ev_t op_inc ev_b hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    cases hE with
    | @lam _ _ tp₀ bp₀ _ T B _ cell₀ hT hB _ =>
      obtain ⟨-, hxs⟩ := load_cell (ext₁.getElem?_eq cell₀) ld_lam
      injection hxs with h1 hxs; injection hxs with h2 _; subst h1 h2
      simp only [NoProjIn, Bool.and_eq_true] at hnp
      have hhd_t : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) tp₀ n →
          nP + k + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hhd_b : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bp₀ n →
          nP + (k + 1) + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hbas₁ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_mb.heap_extends hbas
      have hg_t : Good c.toCtx cs_t := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_t : RawRecordCoverage c cs_t := hscope.sub (fun x hx => by simp [hc, hx])
      have ihT := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₁ hhd_t hg_t hs_t hT hnp.1 hbas₁ ev_t
      rw [evalBinOp_add_one (nP + k) op_inc, show nP + k + 1 = nP + (k + 1) by omega] at ev_b
      have ext₂ := ext₁.trans ev_t.heap_extends
      have hbas₂ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_t.heap_extends hbas₁
      have hg_b : Good c.toCtx cs_b := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_b : RawRecordCoverage c cs_b := hscope.sub (fun x hx => by simp [hc, hx])
      have ihB := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₂ hhd_b hg_b hs_b hB hnp.2 hbas₂ ev_b
      simp [uReplaceApps, uNestOcc, ihT, ihB]
    | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
    | app cell₀ _ _ | forallE cell₀ _ _ _ | letE cell₀ _ _ _ | litNat cell₀ _ _
    | litStr cell₀ _ _ | proj cell₀ _ _ =>
      exact (load_cell_ne (ext₁.getElem?_eq cell₀) ld_lam (by decide)).elim
  | other_Forall v1 m1 cs_mb xt xb w_l v2 m2 cs_t cs_b v_inc ev_mb _ ld_fa ev_t op_inc ev_b hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    cases hE with
    | @forallE _ _ tp₀ bp₀ _ T B _ cell₀ hT hB _ =>
      obtain ⟨-, hxs⟩ := load_cell (ext₁.getElem?_eq cell₀) ld_fa
      injection hxs with h1 hxs; injection hxs with h2 _; subst h1 h2
      simp only [NoProjIn, Bool.and_eq_true] at hnp
      have hhd_t : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) tp₀ n →
          nP + k + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hhd_b : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bp₀ n →
          nP + (k + 1) + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hbas₁ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_mb.heap_extends hbas
      have hg_t : Good c.toCtx cs_t := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_t : RawRecordCoverage c cs_t := hscope.sub (fun x hx => by simp [hc, hx])
      have ihT := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₁ hhd_t hg_t hs_t hT hnp.1 hbas₁ ev_t
      rw [evalBinOp_add_one (nP + k) op_inc, show nP + k + 1 = nP + (k + 1) by omega] at ev_b
      have ext₂ := ext₁.trans ev_t.heap_extends
      have hbas₂ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_t.heap_extends hbas₁
      have hg_b : Good c.toCtx cs_b := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_b : RawRecordCoverage c cs_b := hscope.sub (fun x hx => by simp [hc, hx])
      have ihB := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₂ hhd_b hg_b hs_b hB hnp.2 hbas₂ ev_b
      simp [uReplaceApps, uNestOcc, ihT, ihB]
    | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
    | app cell₀ _ _ | lam cell₀ _ _ _ | letE cell₀ _ _ _ | litNat cell₀ _ _
    | litStr cell₀ _ _ | proj cell₀ _ _ =>
      exact (load_cell_ne (ext₁.getElem?_eq cell₀) ld_fa (by decide)).elim
  | other_Let v1 m1 cs_mb xt xv xb v2 m2 cs_t v3 m3 cs_v cs_b v_inc
      ev_mb _ ld_let ev_t ev_v op_inc ev_b hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    cases hE with
    | @letE _ _ tp₀ vp₀ bp₀ T V B cell₀ _ hV hB =>
      obtain ⟨-, hxs⟩ := load_cell (ext₁.getElem?_eq cell₀) ld_let
      injection hxs with h1 hxs; injection hxs with h2 hxs; injection hxs with h3 _
      subst h1 h2 h3
      obtain ⟨hnp_b, hnp_v⟩ := noProjIn_of_instantiate1Lift hnp
      have hhd_v : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) vp₀ n →
          nP + k + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hhd_b : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bp₀ n →
          nP + (k + 1) + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have ext₂ := ext₁.trans ev_t.heap_extends
      have ext₃ := ext₂.trans ev_v.heap_extends
      have hbas₂ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (ev_mb.heap_extends.trans ev_t.heap_extends) hbas
      have hbas₃ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_v.heap_extends hbas₂
      have hg_v : Good c.toCtx cs_v := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_v : RawRecordCoverage c cs_v := hscope.sub (fun x hx => by simp [hc, hx])
      have hg_b : Good c.toCtx cs_b := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_b : RawRecordCoverage c cs_b := hscope.sub (fun x hx => by simp [hc, hx])
      rw [evalBinOp_add_one (nP + k) op_inc, show nP + k + 1 = nP + (k + 1) by omega] at ev_b
      have ihB := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₃ hhd_b hg_b hs_b hB hnp_b hbas₃ ev_b
      exact uNestOcc_uReplaceApps_instantiate1Lift
        (fun hloose => check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
          ext₂ hhd_v hg_v hs_v hV (hnp_v hloose) hbas₂ ev_v) ihB
    | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
    | app cell₀ _ _ | lam cell₀ _ _ _ | forallE cell₀ _ _ _ | litNat cell₀ _ _
    | litStr cell₀ _ _ | proj cell₀ _ _ =>
      exact (load_cell_ne (ext₁.getElem?_eq cell₀) ld_let (by decide)).elim
  | other_Proj v1 m1 cs_mb w1 w2 xe1 cs_e1 ev_mb _ ld_proj ev_e1 hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    cases hE with
    | @proj _ _ _ ep₀ a i E1 _ _ cell₀ _ hE1 =>
      obtain ⟨-, hxs⟩ := load_cell (ext₁.getElem?_eq cell₀) ld_proj
      injection hxs with _ hxs; injection hxs with _ hxs; injection hxs with h3 _
      subst h3
      simp only [NoProjIn, Bool.and_eq_true, Bool.not_eq_true'] at hnp
      have hhd_e1 : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) ep₀ n →
          nP + k + n < 9223372036854775808 := fun n dstep => by
        have := hhd (n + 1) (.down cell₀ (by simp [Value.type]) (by simp [RomBound.cellArgs]) dstep)
        omega
      have hbas₁ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        ev_mb.heap_extends hbas
      have hg_e1 : Good c.toCtx cs_e1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs_e1 : RawRecordCoverage c cs_e1 := hscope.sub (fun x hx => by simp [hc, hx])
      have ihE1 := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
        ext₁ hhd_e1 hg_e1 hs_e1 hE1 hnp.2 hbas₁ ev_e1
      simp only [uReplaceApps, uNestOcc, hnp.1, ihE1, Bool.not_false, Bool.and_self]; rfl
    | bvarLocal cell₀ _ _ | bvarFree cell₀ _ _ _ | sort cell₀ _ | const cell₀ _ _
    | app cell₀ _ _ | lam cell₀ _ _ _ | forallE cell₀ _ _ _ | letE cell₀ _ _ _
    | litNat cell₀ _ _ | litStr cell₀ _ _ =>
      exact (load_cell_ne (ext₁.getElem?_eq cell₀) ld_proj (by decide)).elim
  | other_other v1 m1 cs_mb v_ld ev_mb _ ld_o hnc hna hnl hnf hnlet hnp_o _ _ hc =>
    have ext₁ := ext₀.trans ev_mb.heap_extends
    cases hE with
    | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ | litNat _ _ _ | litStr _ _ _ => rfl
    | const cell₀ _ _ =>
      rw [loadValue_enum_cell (ext₁.getElem?_eq cell₀)] at ld_o
      injection ld_o with hv; exact absurd hv.symm (hnc _ rfl)
    | app cell₀ _ _ =>
      rw [loadValue_enum_cell (ext₁.getElem?_eq cell₀)] at ld_o
      injection ld_o with hv; exact absurd hv.symm (hna _ rfl)
    | lam cell₀ _ _ _ =>
      rw [loadValue_enum_cell (ext₁.getElem?_eq cell₀)] at ld_o
      injection ld_o with hv; exact absurd hv.symm (hnl _ rfl)
    | forallE cell₀ _ _ _ =>
      rw [loadValue_enum_cell (ext₁.getElem?_eq cell₀)] at ld_o
      injection ld_o with hv; exact absurd hv.symm (hnf _ rfl)
    | letE cell₀ _ _ _ =>
      rw [loadValue_enum_cell (ext₁.getElem?_eq cell₀)] at ld_o
      injection ld_o with hv; exact absurd hv.symm (hnlet _ rfl)
    | proj cell₀ _ _ =>
      rw [loadValue_enum_cell (ext₁.getElem?_eq cell₀)] at ld_o
      injection ld_o with hv; exact absurd hv.symm (hnp_o _ rfl)
termination_by cs.length
decreasing_by
  all_goals
    simp only [hc, List.length_cons, List.length_append]
    omega

private theorem check_uniform_ind_occs_list_go {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ : Bytes.Address} {memberNames : List KKey} {lps : List LevelParam} {nP : Nat}
    {memberNIdxs memberNCtors : List Nat} {h₀ : Heap F}
    (hb₀ : ixAddr b₀ = B)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hpeer : BlockPeerReads c B memberNames lps.length nP memberNIdxs memberNCtors)
    (hlf : RawRecordFacts c)
    {k : Nat} {Es : List KExpr} {pes bas r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ext₀ : Heap.Extends h₀ h)
    (hgood : Good c.toCtx cs)
    (hscope : RawRecordCoverage c cs)
    (hEs : RepList kexprListEnum (fun _ X p₀ =>
      TmExact c.κ nP (fun _ => .sort .zero) h₀ k X p₀ ∧
      NoProjIn memberNames X = true ∧
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) p₀ n → nP + k + n < 9223372036854775808))
      h Es pes)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b₀] bas)
    (ev : ObsFn W "KernelModeled::check_uniform_ind_occs_list"
      [pes, bas, .field (lps.length : F), .field (nP : F), .field ((nP + k : Nat) : F)] h r h' cs) :
    ∀ e ∈ Es,
      uNestOcc memberNames 0 0 (uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP e) =
        false := by
  cases Obs.«KernelModeled::check_uniform_ind_occs_list».obs ev with
  | Nil ld _ _ _ =>
    obtain rfl := RepList.nil_of_load hEs ld
    intro _ hx; exact nomatch hx
  | Cons x_hd x_tl _ m1 cs_hd cs_tl ld ev_hd ev_tl hc =>
    obtain ⟨e, es, rfl, ⟨he, hnp_e, hhd_e⟩, hes⟩ := RepList.cons_of_load hEs ld
    have hg_hd : Good c.toCtx cs_hd := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_hd : RawRecordCoverage c cs_hd := hscope.sub (fun x hx => by simp [hc, hx])
    have ih_hd := check_uniform_ind_occs_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
      ext₀ hhd_e hg_hd hs_hd he hnp_e hbas ev_hd
    have ext₁ := ext₀.trans ev_hd.heap_extends
    have hes₁ := repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ h => h) ev_hd.heap_extends hes
    have hbas₁ := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_hd.heap_extends hbas
    have hg_tl : Good c.toCtx cs_tl := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_tl : RawRecordCoverage c cs_tl := hscope.sub (fun x hx => by simp [hc, hx])
    have ih_tl := check_uniform_ind_occs_list_go hb₀ hlps hlps_lt hnP_lt hpeer hlf
      ext₁ hg_tl hs_tl hes₁ hbas₁ ev_tl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ih_hd
    · exact ih_tl x hxtl
termination_by cs.length
decreasing_by
  all_goals
    simp only [hc, List.length_cons, List.length_append]
    omega

end

/-- Gate G2 (`KernelModeled::check_ctor_uniform_occs`): every occurrence of any block member
inside a constructor body (after peeling `nP` parameter binders) is applied uniformly to
`lps.map .param` and the `nP` parameter variables, so `uNestCanonCrest` succeeds and contains
no residual block-member occurrences (`uNestOcc memberNames 0 0 canon = false`). -/
theorem check_ctor_uniform_occs_spec {c : ScopedCtx} [c.TableKeyed] {B : _root_.Address}
    {b₀ : Bytes.Address} {memberNames : List KKey} {lps : List LevelParam} {nP : Nat}
    {memberNIdxs memberNCtors : List Nat} {cty : KExpr}
    {pcty pblk r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hpeer : BlockPeerReads c B memberNames lps.length nP memberNIdxs memberNCtors)
    (hlf : RawRecordFacts c)
    (hgood : Good c.toCtx cs)
    (hscope : RawRecordCoverage c cs)
    (hcty : TmExact c.κ 0 (fun _ => .sort .zero) h 0 cty pcty)
    (hnp : NoProjIn memberNames cty = true)
    (hblk : Bytes.RepAddressRef addrTy h b₀ pblk)
    (ev : ObsFn W "KernelModeled::check_ctor_uniform_occs"
      [pcty, .field (lps.length : F), .field (nP : F), pblk] h r h' cs) :
    ∃ canon : KExpr,
      uNestCanonCrest memberNames (lps.map .param) nP cty = some canon ∧
      uNestOcc memberNames 0 0 canon = false := by
  cases Obs.«KernelModeled::check_ctor_uniform_occs».obs ev with
  | run m_cons m_nil v_body m_peel cs_peel cs_occ hm_cons hm_nil ev_peel ev_occ hc =>
    have ext_nil : Heap.Extends h m_nil := by rw [hm_nil]; exact Heap.Extends.snoc _ _
    have ext_cons : Heap.Extends m_nil m_cons := by rw [hm_cons]; exact Heap.Extends.snoc _ _
    have ext_bas : Heap.Extends h m_cons := ext_nil.trans ext_cons
    have hnil_cell : m_cons[h.length]? = some (.construct addrListEnum "Nil" []) :=
      ext_cons.getElem?_eq (by rw [hm_nil]; simp)
    have hcons_cell :
        m_cons[m_nil.length]? =
          some (.construct addrListEnum "Cons" [pblk, .ptr (.enum addrListEnum) h.length]) := by
      rw [hm_cons]; simp
    have hbas_cons : RepList addrListEnum (Bytes.RepAddressRef addrTy) m_cons [b₀]
        (.ptr (.enum addrListEnum) m_nil.length) :=
      RepLinkedList.cons hcons_cell
        (Bytes.repAddressRef_heapMono₂ addrTy ext_bas hblk)
        (RepLinkedList.nil hnil_cell)
    have hhd_cty : ∀ m, RomBound.HeapDescent m_cons (.enum kexprEnum) pcty m →
        0 + m < 9223372036854775808 := fun m dstep => by
      have hlt := RomBound.bounded_descent_lt hgood.2
        (c := ⟨"KernelCheck::peel_n_foralls", [pcty, .field (nP : F)], m_cons⟩)
        (by simp [hc]) List.mem_cons_self dstep
      omega
    obtain ⟨hm_peel, body, hu, hbody, hnp_body, hhd_body⟩ :=
      peel_n_foralls_uNestPhs_go nP 0 (by omega) (Heap.Extends.refl m_cons)
        hhd_cty (hcty.mono ext_bas) hnp ev_peel
    rw [hm_peel] at ev_occ
    rw [Nat.zero_add] at hbody hhd_body
    have hphs_eq : ((List.range nP).map fun i => Expr.fvar (md := .anon) (0 + i) (.sort .zero)) =
        uNestPhs nP := by
      simp [uNestPhs]
    rw [hphs_eq] at hu
    have hhd_body' : ∀ m, RomBound.HeapDescent m_cons (.enum kexprEnum) v_body m →
        nP + 0 + m < 9223372036854775808 := by simpa [Nat.add_zero] using hhd_body
    have hg_occ : Good c.toCtx cs_occ := hgood.sub (fun x hx => by simp [hc, hx])
    have hs_occ : RawRecordCoverage c cs_occ := hscope.sub (fun x hx => by simp [hc, hx])
    have hocc := check_uniform_ind_occs_go (k := 0) hb₀ hlps hlps_lt hnP_lt hpeer hlf
      (Heap.Extends.refl m_cons) hhd_body' hg_occ hs_occ hbody hnp_body hbas_cons
      (by simpa [Nat.add_zero] using ev_occ)
    exact ⟨uReplaceApps (uNestCanonSub memberNames (lps.map .param) nP) 0 nP body,
      by simp [uNestCanonCrest, hu], hocc⟩

/-! ## Section 5: Pass 1 (`check_modeled_ctor_shapes` and `peers_agree_shapes`) -/

/-- Staged constructor-load witness for member `mIdx` of block `b₀` under typing keying `κ`
(with raw scans under `keyOf t`). -/
def ModeledCtorLoadAt (κ : _root_.Address → KKey) (t : Ix.Kernel.RoleTable)
    (b₀ : Bytes.Address) (nP mIdx : Nat) (cs_root : List (Call F))
    (ctors ctorsA : List (KConstantVal × Nat)) (ctorRawTypes : List KExpr) : Prop :=
  ctorsA.length = ctors.length ∧
  ∀ j < ctors.length, ∃ c cvCa₀,
    ctors[j]? = some c ∧
    ctorsA[j]? = some (cvCa₀, c.2) ∧
    IxVM.Consistency.ValStored cvCa₀ c.1 ∧
    ∀ (bp ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)),
      (∀ x ∈ cs, x ∈ cs_root) →
      Bytes.RepAddressRef addrTy h b₀ bp →
      ObsFn W "Ingress::get_ci_cprj" [bp, .field (mIdx : F), .field (j : F)] h ptr h' cs →
      ∃ (nl cty cblk cnp cnf : SourceValue F) (b_c : Bytes.Address),
        loadValue h' ptr = .ok (.construct kciEnum "Ctor"
          [nl, cty, cblk, .field (mIdx : F), .field (j : F), cnp, cnf, .field 0]) ∧
        Bytes.RepAddressRef addrTy h' b_c cblk ∧
        ixAddr b_c = ixAddr b₀ ∧
        (∀ d Γ, RawTmExact (keyOf t) d Γ h' 0
          (ctorRawTypes.getD j default) (posOf cvCa₀.levelParams cvCa₀.type) cty) ∧
        ValRepExact κ h' nl cty cvCa₀ ∧
        cnp = .field (nP : F) ∧
        cnf = .field (c.2 : F)

theorem CtorLoadAtIndex.toModeledCtorLoadAt {t : Ix.Kernel.RoleTable} {b₀ : Bytes.Address}
    {nP mIdx : Nat} {cs_root : List (Call F)} {ctors ctorsA : List (KConstantVal × Nat)}
    {ctorRawTypes : List KExpr}
    (h : CtorLoadAtIndex t b₀ nP (mIdx : F) cs_root ctors ctorsA ctorRawTypes) :
    ModeledCtorLoadAt (keyOf t) t b₀ nP mIdx cs_root ctors ctorsA ctorRawTypes := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨c, cvCa₀, hc, hcA, hvs, hload⟩ := h.2 j hj
  refine ⟨c, cvCa₀, hc, hcA, hvs, fun bp ptr h₁ h₂ cs hsub hbp ev => ?_⟩
  obtain ⟨nl, cty, cblk, cnp, cnf, b_c, hld, hb_c, hbeq, hraw, hci⟩ :=
    hload bp ptr h₁ h₂ cs hsub hbp ev
  obtain ⟨hv, hnp, hnf⟩ := CIRepExact.ctor_inv hci
  exact ⟨nl, cty, cblk, cnp, cnf, b_c, hld, hb_c, hbeq, hraw, hv, hnp, hnf⟩

/-- Per-member stored & annotated metadata for a modeled inductive block. -/
structure ModeledMemberData where
  cv : KConstantVal
  cvA : KConstantVal
  nIdx : Nat
  ctors : List (KConstantVal × Nat)
  ctorsA : List (KConstantVal × Nat)
  rawType : KExpr
  ctorRawTypes : List KExpr

/-- Staged per-member loader for a `k`-member inductive block at `b₀`, with former typing under
`κ₀`, constructor typing under `κ₁`, and raw scans under `keyOf t`. -/
def ModeledMemberLoadAt (κ₀ κ₁ : _root_.Address → KKey) (t : Ix.Kernel.RoleTable)
    (b₀ : Bytes.Address) (nP : Nat) (cs_root : List (Call F))
    (members : List ModeledMemberData) : Prop :=
  ∀ mIdx < members.length, ∃ M,
    members[mIdx]? = some M ∧
    IxVM.Consistency.ValStored M.cvA M.cv ∧
    ModeledCtorLoadAt κ₁ t b₀ nP mIdx cs_root M.ctors M.ctorsA M.ctorRawTypes ∧
    ∀ (ta_ptr ptr : SourceValue F) (a_m : Bytes.Address) (h h' : Heap F) (cs : List (Call F)),
      (∀ x ∈ cs, x ∈ cs_root) →
      Bytes.RepAddressRef addrTy h a_m ta_ptr →
      ixAddr a_m = iprjAddr (ixAddr b₀) mIdx →
      ObsFn W "Ingress::get_ci" [ta_ptr] h ptr h' cs →
      ∃ (nl ty np ni nctors mblk : SourceValue F) (b_m : Bytes.Address),
        loadValue h' ptr = .ok (.construct kciEnum "Induct"
          [nl, ty, np, ni, nctors, .field 0, mblk, .field (mIdx : F)]) ∧
        Bytes.RepAddressRef addrTy h' b_m mblk ∧
        ixAddr b_m = ixAddr b₀ ∧
        (∀ d Γ, RawTmExact (keyOf t) d Γ h' 0
          M.rawType (posOf M.cvA.levelParams M.cvA.type) ty) ∧
        ValRepExact κ₀ h' nl ty M.cvA ∧
        ValRepExact κ₁ h' nl ty M.cvA ∧
        np = .field (nP : F) ∧
        ni = .field (M.nIdx : F) ∧
        nctors = .field (M.ctors.length : F)

/-- Pass-1 and Gate-G2 output for constructor `cIdx` of member `mIdx` (`T`). -/
structure ModeledCtorShapeOut (env₁ : Env .anon) (t : Ix.Kernel.RoleTable) (B : _root_.Address)
    (memberNames : List KKey) (mIdx cIdx : Nat) (T : KKey) (lps : List LevelParam)
    (nP nIdx : Nat) (resSort : KLevel) (ta : KExpr) (raw_cty : KExpr)
    (c cA : KConstantVal × Nat) (sorts : List KLevel) : Prop where
  valStored : IxVM.Consistency.ValStored cA.1 c.1
  nF_eq : cA.2 = c.2
  cv_check : ConstantValCheckJ rulesJ env₁ c.1 cA.1
  no_role : ∀ ro, t.addressOf? ro ≠ some (cprjAddr B mIdx cIdx)
  doms_shared : StructDomsShared env₁ ta cA.1.type nP
  raw_strip : ∃ rcbs rargs,
    raw_cty.stripPis (nP + c.2) = some (rcbs, Expr.mkAppN (.const T (lps.map .param)) rargs) ∧
    rcbs.length = nP + c.2
  strip_resid : ∃ cbs es,
    cA.1.type.stripPis (nP + c.2) =
      some (cbs, Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt c.2 nP ++ es)) ∧
    cbs.length = nP + c.2 ∧
    es.length = nIdx ∧
    Ix.Kernel.structCtorResidOk T lps nP c.2 nIdx
      (Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt c.2 nP ++ es)) = true ∧
    ∀ a ∈ es, exprMemberFree memberNames a = true
  open_resid : ∃ fvsP crest xFvs idxArgs,
    openPisAtFvars nP cA.1.type 0 = some (fvsP, crest) ∧
    openPisAtFvars c.2 crest nP =
      some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)) ∧
    idxArgs.length = nIdx ∧
    BlockFieldSortsJ rulesJ env₁ (Level.isEquiv resSort .zero == some true) resSort
      nP xFvs idxArgs c.2 sorts false
  canon_g2 : ∃ canon,
    uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
    uNestOcc memberNames 0 0 canon = false

/-- Pass-1 output for member `mIdx` (`T`) of a modeled inductive block. -/
structure ModeledMemberShapeOut (env₀ env₁ : Env .anon) (t : Ix.Kernel.RoleTable)
    (B : _root_.Address) (memberNames : List KKey) (mIdx : Nat) (T : KKey)
    (lps : List LevelParam) (nP : Nat) (ta0 : KExpr) (resSort : KLevel)
    (M : ModeledMemberData)
    (isorts : List KLevel) (sortss : List (List KLevel)) : Prop where
  valStored : IxVM.Consistency.ValStored M.cvA M.cv
  cv_check : ConstantValCheckJ rulesJ env₀ M.cv M.cvA
  former_memberFree : exprMemberFree memberNames M.cvA.type = true
  former_raw_has_params : ∃ rbs rbody, M.rawType.stripPis nP = some (rbs, rbody) ∧ rbs.length = nP
  former_has_params : ∃ bsP bodyP, M.cvA.type.stripPis nP = some (bsP, bodyP) ∧ bsP.length = nP
  former_tele : ∃ bs s,
    M.cvA.type.stripPis (nP + M.nIdx) = some (bs, .sort s) ∧
    bs.length = nP + M.nIdx ∧
    LvEq s resSort
  param_agree : StructDomsShared env₀ ta0 M.cvA.type nP
  index_sorts : ∃ tfvs s,
    openPisAtFvars (nP + M.nIdx) M.cvA.type 0 = some (tfvs, .sort s) ∧
    LvEq s resSort ∧
    BlockFieldSortsJ rulesJ env₁ true resSort nP (tfvs.drop nP) [] M.nIdx isorts false
  sortss_len : sortss.length = M.ctors.length
  ctors_out : ∀ j < M.ctors.length, ∃ c cA sorts,
    M.ctors[j]? = some c ∧
    M.ctorsA[j]? = some cA ∧
    sortss[j]? = some sorts ∧
    ModeledCtorShapeOut env₁ t B memberNames mIdx j T lps nP M.nIdx resSort M.cvA.type
      (M.ctorRawTypes.getD j default) c cA sorts

private theorem fieldSortsJ_prop_congr_sort {env : Env .anon} {s₁ s₂ : KLevel} {nP n : Nat}
    {fvs idxArgs : List KExpr} {sorts : List KLevel}
    (h : FieldSortsJ rulesJ env true false s₁ nP fvs idxArgs n sorts) :
    FieldSortsJ rulesJ env true false s₂ nP fvs idxArgs n sorts := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hu, hinf, hsort, _, _⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hu, hinf, hsort, (fun hf => nomatch hf), (fun _ hf => nomatch hf)⟩

/-- Pass-1 constructor loop (`KernelModeled::check_modeled_ctor_shapes`): checks every constructor
of member `mIdx` (`T`) at constructor stage `cS₁` (any keying, `∀ cl, cS₁.allowed cl`) with raw
scans at table-keyed record context `cR`. -/
theorem check_modeled_ctor_shapes_go {cS₁ cR : ScopedCtx} [cR.TableKeyed]
    (hall₁ : ∀ cl, cS₁.allowed cl)
    (ht_eq : cR.t = cS₁.t) (hE_eq : cR.E = cS₁.E)
    {bAddr : _root_.Address} {B : _root_.Address} {b₀ : Bytes.Address}
    {memberNames : List KKey} {mIdx : Nat} {T : KKey}
    {lps : List LevelParam} {nP nIdx : Nat}
    {memberNIdxs memberNCtors : List Nat}
    {ta : KExpr} {resSort ind_lvl : KLevel}
    {cs_root : List (Call F)} {ctors ctorsA : List (KConstantVal × Nat)}
    {ctorRawTypes : List KExpr}
    (hb₀ : ixAddr b₀ = B)
    (hmIdx_lt : mIdx < memberNames.length)
    (hmT : memberNames[mIdx]? = some T)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : nIdx < 72057594037927936)
    (hnCtors_lt : ctors.length < 72057594037927936)
    (hnF_lt : ∀ c ∈ ctors, c.2 < 72057594037927936)
    (hlveq : LvEq resSort ind_lvl)
    (hcload : ModeledCtorLoadAt cS₁.κ cS₁.t b₀ nP mIdx cs_root ctors ctorsA ctorRawTypes)
    (hlps_ctors : ∀ c ∈ ctors, c.1.levelParams = lps)
    (hlbd_ctors : ∀ c ∈ ctors, c.1.type.looseBVarsBounded 0 = true)
    (hfv_ctors : ∀ c ∈ ctors, c.1.type.hasFvar = false)
    (hfresh_ctors : ∀ c ∈ ctors, cS₁.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ ctors, Ix.Kernel.reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ ctors, c.1.name.isProjFnShape = false)
    (hproj₁ : ∀ sn i entry, cS₁.env.findProj? sn i = some entry → memberNames.contains sn = false)
    (hef₁ : CoreEnvFacts cS₁.toCtx)
    (hlf₁ : ScopedLoadFacts cS₁)
    (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors) :
    ∀ (m j : Nat) {rc adv_rc pta bp pind r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      m + j = ctors.length →
      (∀ x ∈ cs, x ∈ cs_root) →
      Good cS₁.toCtx cs →
      RawRecordCoverage cR cs →
      Claim.RCLimRep cS₁.t bAddr cS₁.lim h rc →
      RCRep cS₁.t cS₁.lim h adv_rc →
      Tm cS₁.κ 0 (fun _ => default) h 0 ta pta →
      Bytes.RepAddressRef addrTy h b₀ bp →
      RepKLevel h ind_lvl pind →
      ObsFn W "KernelModeled::check_modeled_ctor_shapes"
        [rc, adv_rc, bp, .field (mIdx : F), .field (ctors.length : F), .field (j : F),
          .field (lps.length : F), .field (nP : F), .field (nIdx : F), pta, pind] h r h' cs →
      ∃ sortss_suf : List (List KLevel),
        sortss_suf.length = m ∧
        ∀ t_idx < m, ∃ c cA sorts,
          ctors[j + t_idx]? = some c ∧
          ctorsA[j + t_idx]? = some cA ∧
          sortss_suf[t_idx]? = some sorts ∧
          ModeledCtorShapeOut cS₁.env cS₁.t B memberNames mIdx (j + t_idx) T lps nP nIdx resSort ta
            (ctorRawTypes.getD (j + t_idx) default) c cA sorts
  | 0, j, _, _, _, _, _, _, _, _, _, hmj, _, _, _, _, _, _, _, _, ev => by
    match Obs.«KernelModeled::check_modeled_ctor_shapes».obs ev with
    | .n0 .. => exact ⟨[], rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | .other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ op hne .. =>
      have hj_eq : j = ctors.length := by omega
      subst hj_eq
      rw [evalBinOp_sub_nat (Nat.le_refl ctors.length) op, Nat.sub_self] at hne
      exact absurd rfl hne
  | m + 1, j, rc, adv_rc, pta, bp, pind, r, h, h', cs, hmj, hsub, hgood, hscope, hrc, hadv,
      hta, hbp, hpind, ev => by
    match Obs.«KernelModeled::check_modeled_ctor_shapes».obs ev with
    | .n0 op .. =>
      have hsub_op : (.field ((0 : Nat) : F) : SourceValue F) =
          .field (((ctors.length - j : Nat) : F)) := by
        simpa using evalBinOp_sub_nat (by omega : j ≤ ctors.length) op
      have hj_eq := nat_eq_of_field_eq_bounded (by decide) (by omega) hsub_op
      omega
    | .other _ m_cprj p_cprj cs_cprj xcnl xcty xcblk _ _ xcnp xcnf _ _ m_aeq _ _ m_ws _
        _ m_es cs_es m_nil _ m_saf _ v_pa_addr m_pa_addr cs_pa_ctor _ m_ri _
        _ m_pa cs_pa _ m_rt cs_rt _ m_g2 cs_g2 _ m_fu cs_fu cs_rec v_inc
        _ _ ev_cprj ld_ctor ev_aeq _ _ _ heq_nl heq_np _ ev_ws hm_nil ev_es ev_saf
        ev_pa_ctor ev_ri hv_ri ev_pa ev_rt ev_g2 ev_fu op_inc ev_rec hc =>
      obtain ⟨c_j, cvCa₀, hc_j, hcA_j, hvs_j, hload_j⟩ := hcload.2 j (by omega)
      have hc_mem : c_j ∈ ctors := List.mem_of_getElem? hc_j
      have hc_nf_lt : c_j.2 < 72057594037927936 := hnF_lt c_j hc_mem
      have hsub_cprj : ∀ x ∈ cs_cprj, x ∈ cs_root := fun x hx => hsub x (by simp [hc, hx])
      obtain ⟨nl', cty', cblk', cnp', cnf', _, ld_c', _, _, hraw_rep, hv_rep, hnp_f, hnf_f⟩ :=
        hload_j bp p_cprj h m_cprj cs_cprj hsub_cprj hbp ev_cprj
      rw [ld_c'] at ld_ctor
      injection ld_ctor with hval; injection hval with _ _ h1
      injection h1 with hnl_eq h1; injection h1 with hcty_eq h1; injection h1 with hcblk_eq h1
      injection h1 with _ h1; injection h1 with _ h1; injection h1 with hcnp_eq h1
      injection h1 with hcnf_eq _
      rcases hnl_eq.symm with rfl
      rcases hcty_eq.symm with rfl
      rcases hcblk_eq.symm with rfl
      rcases hcnp_eq.symm with rfl
      rcases hcnf_eq.symm with rfl
      subst heq_nl heq_np hv_ri
      have e_cprj := ev_cprj.heap_extends
      have e_aeq := ev_aeq.heap_extends
      have e_ws := ev_ws.heap_extends
      have e_nil : Heap.Extends m_ws m_nil := by rw [hm_nil]; exact Heap.Extends.snoc m_ws _
      have e_es := ev_es.heap_extends
      have e_saf := ev_saf.heap_extends
      have e_pa_ctor := ev_pa_ctor.heap_extends
      have e_ri := ev_ri.heap_extends
      have e_pa := ev_pa.heap_extends
      have e_rt := ev_rt.heap_extends
      have e_g2 := ev_g2.heap_extends
      have e_fu := ev_fu.heap_extends
      have e_to_es := e_cprj.trans (e_aeq.trans (e_ws.trans e_nil))
      have e_to_saf := e_to_es.trans (e_es.trans e_saf)
      have e_to_ri := e_to_saf.trans e_pa_ctor
      have e_to_pa := e_to_ri.trans e_ri
      have e_to_rt := e_to_pa.trans e_pa
      have e_to_g2 := e_to_rt.trans e_rt
      have e_to_fu := e_to_g2.trans e_g2
      have e_to_rec := e_to_fu.trans e_fu
      have hcg_es : CoreGood cS₁ cs_es :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₁ cl)
      have hcg_pa_ctor : CoreGood cS₁ cs_pa_ctor :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₁ cl)
      have hcg_pa : CoreGood cS₁ cs_pa :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₁ cl)
      have hcg_fu : CoreGood cS₁ cs_fu :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₁ cl)
      have hgoodR : Good cR.toCtx cs := ⟨by rw [hE_eq]; exact hgood.1, hgood.2⟩
      have hgR_rt : Good cR.toCtx cs_rt := hgoodR.sub (fun x hx => by simp [hc, hx])
      have hsR_rt : RawRecordCoverage cR cs_rt := hscope.sub (fun x hx => by simp [hc, hx])
      have hgR_g2 : Good cR.toCtx cs_g2 := hgoodR.sub (fun x hx => by simp [hc, hx])
      have hsR_g2 : RawRecordCoverage cR cs_g2 := hscope.sub (fun x hx => by simp [hc, hx])
      -- 1. ConstantValCheckJ via validate_expr_well_scoped + k_ensure_sort
      have hlps_cj : cvCa₀.levelParams = List.range lps.length := by
        rw [hvs_j.2.1, hlps_ctors c_j hc_mem]; exact hlps
      have hpos_lift : PosSortLift cS₁.env cvCa₀ := PosSortLift.of_range hlps_cj
      have hv_aeq : ValRepExact cS₁.κ m_aeq (.field (lps.length : F)) xcty cvCa₀ :=
        ⟨hv_rep.1, hv_rep.2.1, hv_rep.2.2.1, hv_rep.2.2.2.mono e_aeq⟩
      have hty_nil : TypesRep cS₁.κ (fun _ => default) m_nil 0
          (.ptr (.enum kexprListEnum) m_ws.length) := by
        rw [hm_nil]; exact typesRep_alloc_nil cS₁.κ (fun _ => default) m_ws
      obtain ⟨hcvC_chk, sty₀, u₀, _, hinf₀, _, _, _⟩ :=
        constantValCheckJ_of_scoped (c := cS₁) (Γ := fun _ => default) hvs_j hv_aeq
          (hlbd_ctors c_j hc_mem) (hfv_ctors c_j hc_mem)
          (hfresh_ctors c_j hc_mem) (hbasis_ctors c_j hc_mem) (hshape_ctors c_j hc_mem)
          hef₁.store hpos_lift ev_ws (e_ws.trans e_nil)
          (hadv.mono e_to_es) hty_nil hef₁ hlf₁ hcg_es ev_es
      rw [hlps_cj, posOf_range] at hinf₀
      have hfv_ca : cvCa₀.type.hasFvar = false :=
        annotates_hasFvar_false hvs_j.2.2 (hfv_ctors c_j hc_mem)
      have hnp_ca : NoProjIn memberNames cvCa₀.type = true :=
        infer_noProjIn hinf₀ hproj₁ hfv_ca
      -- 2. No role on constructor projection address
      have hno_role : ∀ ro, cS₁.t.addressOf? ro ≠ some (cprjAddr B mIdx j) := by
        obtain ⟨a_c, ha_c, hix_c⟩ :=
          projection_addr_ctor_step cS₁ ev_pa_ctor (mIdx : F) (j : F) bp b₀ rfl hcg_pa_ctor
            (Bytes.repAddressRef_heapMono₂ addrTy e_to_saf hbp)
        have hix_c' : ixAddr a_c = cprjAddr B mIdx j := by
          rw [hix_c, hb₀,
            ZMod.val_natCast_of_lt (Nat.lt_trans (by have := hpeer.len_lt; omega : mIdx < 9223372036854775808) (by decide)),
            ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : j < 9223372036854775808) (by decide))]
        obtain ⟨_, hres⟩ := Claim.role_index_of_lim_spec (hrc.mono e_to_ri) ⟨a_c, ha_c, hix_c'⟩ ev_ri
        rcases hres with ⟨_, hnone⟩ | ⟨ro, heq, _⟩
        · exact hnone
        · exact absurd (Value.field.inj heq).symm (RolesAux.roleNum_add_one_ne_zero ro)
      -- 3. Parameter agreement against member former
      have hcty_exact_cS₁ : TmExact cS₁.κ 0 (fun _ => default) m_cprj 0 cvCa₀.type xcty := by
        have h0 := hv_rep.2.2.2 0 (fun _ => default)
        rwa [hlps_cj, posOf_range] at h0
      have hdoms_sh : StructDomsShared cS₁.env ta cvCa₀.type nP :=
        check_param_agreement_staged_spec (c := cS₁) (by omega) (hadv.mono e_to_pa) hef₁ hlf₁
          hcg_pa (hta.mono e_to_pa)
          (hcty_exact_cS₁.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_es.trans (e_saf.trans (e_pa_ctor.trans e_ri))))))).toTm
          ev_pa
      -- 4. Return type & residual shape (raw scan at cR)
      have hcty_raw_cR :
          RawTmExact cR.κ 0 (fun _ => .sort .zero) m_cprj 0
            (ctorRawTypes.getD j default) cvCa₀.type xcty := by
        rw [ScopedCtx.κ_eq cR, ht_eq]
        have h0 := hraw_rep 0 (fun _ => .sort .zero)
        rwa [hlps_cj, posOf_range] at h0
      rw [hnf_f] at ev_rt
      obtain ⟨hnt_rt, rcbs, rargs, cbs, es, hstR, hrcbs_len, hstrip, hcbs_len, hes_len,
          hresid, hes_mf⟩ :=
        check_ctor_return_type_block_spec hb₀ hmIdx_lt hmT hlps hlps_lt (by omega) (by omega)
          hpeer hraw hgR_rt hsR_rt
          (hcty_raw_cR.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_es.trans (e_saf.trans (e_pa_ctor.trans (e_ri.trans e_pa))))))))
          hnp_ca (Bytes.repAddressRef_heapMono₂ addrTy e_to_rt hbp) ev_rt
      -- 5. Gate G2 uniform occurrences (raw scan at cR)
      obtain ⟨canon, hcanon, hocc⟩ :=
        check_ctor_uniform_occs_spec hb₀ hlps hlps_lt hnP_lt hpeer hraw hgR_g2 hsR_g2
          (hcty_raw_cR.toTmExact.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_es.trans (e_saf.trans (e_pa_ctor.trans (e_ri.trans (e_pa.trans e_rt)))))))))
          hnp_ca (Bytes.repAddressRef_heapMono₂ addrTy e_to_g2 hbp) ev_g2
      -- 6. Constructor field sorts via check_field_universes
      obtain ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidx_len⟩ :=
        ctor_openPis_residual hstrip hes_len
      obtain ⟨sorts_j, hsorts_j⟩ :=
        check_field_universes_staged_spec Levels.levels (c := cS₁) (by omega) hlveq hinf₀
          hopP hopF hopAll (hadv.mono e_to_fu) hef₁ hlf₁ hcg_fu
          (repKLevel_heapMono₂ e_to_fu hpind)
          (hcty_exact_cS₁.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_es.trans (e_saf.trans (e_pa_ctor.trans (e_ri.trans (e_pa.trans (e_rt.trans e_g2)))))))))).toTm
          (hnt_rt.mono e_g2) ev_fu
      -- 7. Recurse on j + 1
      rw [evalBinOp_add_one j op_inc] at ev_rec
      obtain ⟨sortss_rest, hlen_rest, hrest⟩ :=
        check_modeled_ctor_shapes_go hall₁ ht_eq hE_eq hb₀ hmIdx_lt hmT hlps hlps_lt hnP_lt
          hnIdx_lt hnCtors_lt hnF_lt hlveq hcload hlps_ctors hlbd_ctors hfv_ctors hfresh_ctors
          hbasis_ctors hshape_ctors hproj₁ hef₁ hlf₁ hraw hpeer
          m (j + 1) (by omega)
          (fun x hx => hsub x (by simp [hc, hx]))
          (hgood.sub (fun x hx => by simp [hc, hx]))
          (hscope.sub (fun x hx => by simp [hc, hx]))
          (hrc.mono e_to_rec) (hadv.mono e_to_rec) (hta.mono e_to_rec)
          (Bytes.repAddressRef_heapMono₂ addrTy e_to_rec hbp)
          (repKLevel_heapMono₂ e_to_rec hpind) ev_rec
      refine ⟨sorts_j :: sortss_rest, by simp [hlen_rest], fun t_idx ht_idx => ?_⟩
      cases t_idx with
      | zero =>
        rw [Nat.add_zero]
        exact ⟨c_j, (cvCa₀, c_j.2), sorts_j, hc_j, hcA_j, rfl,
          ⟨hvs_j, rfl, hcvC_chk, hno_role, hdoms_sh,
            ⟨rcbs, rargs, hstR, hrcbs_len⟩,
            ⟨cbs, es, hstrip, hcbs_len, hes_len, hresid, hes_mf⟩,
            ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hidx_len,
              BlockFieldSortsJ.of_fieldSortsJ hsorts_j⟩,
            ⟨canon, hcanon, hocc⟩⟩⟩
      | succ t' =>
        obtain ⟨c', cA', s', hc', hcA', hs', hout'⟩ := hrest t' (by omega)
        rw [show j + 1 + t' = j + (t' + 1) by omega] at hc' hcA' hout'
        exact ⟨c', cA', s', hc', hcA', hs', hout'⟩

/-- Pass-1 peer loop (`KernelModeled::peers_agree_shapes`): checks every member former in `cS₀`
and every member's constructors in `cS₁` (with raw scans at table-keyed record context `cR`). -/
theorem peers_agree_shapes_go {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    (hall₀ : ∀ cl, cS₀.allowed cl) (hall₁ : ∀ cl, cS₁.allowed cl)
    (ht₁ : cS₁.t = cS₀.t) (hlim₁ : cS₁.lim = cS₀.lim) (hE₁ : cS₁.E = cS₀.E)
    (htR : cR.t = cS₀.t) (hER : cR.E = cS₀.E)
    (hExt : EnvExt cS₀.env cS₁.env)
    {bAddr : _root_.Address} {B : _root_.Address} {b₀ : Bytes.Address}
    {memberNames : List KKey} {lps : List LevelParam} {nP : Nat}
    {memberNIdxs memberNCtors : List Nat}
    {ta0 : KExpr} {resSort : KLevel}
    {cs_root : List (Call F)} {members : List ModeledMemberData}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ M ∈ members, ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members)
    (hlps_mems : ∀ M ∈ members, M.cv.levelParams = lps)
    (hlbd_mems : ∀ M ∈ members, M.cv.type.looseBVarsBounded 0 = true)
    (hfv_mems : ∀ M ∈ members, M.cv.type.hasFvar = false)
    (hfresh_mems : ∀ M ∈ members, cS₀.env.find? M.cv.name = none)
    (hbasis_mems : ∀ M ∈ members, Ix.Kernel.reservedBasisNames.contains M.cv.name = false)
    (hshape_mems : ∀ M ∈ members, M.cv.name.isProjFnShape = false)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hlbd_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.type.looseBVarsBounded 0 = true)
    (hfv_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.type.hasFvar = false)
    (hfresh_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, cS₁.env.find? c.1.name = none)
    (hbasis_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, Ix.Kernel.reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.name.isProjFnShape = false)
    (hproj₀ : ∀ sn i entry, cS₀.env.findProj? sn i = some entry → memberNames.contains sn = false)
    (hproj₁ : ∀ sn i entry, cS₁.env.findProj? sn i = some entry → memberNames.contains sn = false)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hef₁ : CoreEnvFacts cS₁.toCtx) (hlf₁ : ScopedLoadFacts cS₁)
    (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors) :
    ∀ (as_suf : List Bytes.Address) (mIdx : Nat)
      {rc adv_rc bp tas plvl0 pty0 r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      mIdx + as_suf.length = members.length →
      (∀ t_idx a, as_suf[t_idx]? = some a → ixAddr a = iprjAddr B (mIdx + t_idx)) →
      (∀ x ∈ cs, x ∈ cs_root) →
      Good cS₀.toCtx cs →
      RawRecordCoverage cR cs →
      Claim.RCLimRep cS₀.t bAddr cS₀.lim h rc →
      RCRep cS₀.t cS₀.lim h adv_rc →
      Bytes.RepAddressRef addrTy h b₀ bp →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_suf tas →
      RepKLevel h resSort plvl0 →
      Tm cS₀.κ 0 (fun _ => default) h 0 ta0 pty0 →
      ObsFn W "KernelModeled::peers_agree_shapes"
        [rc, adv_rc, bp, tas, .field (lps.length : F), plvl0, pty0, .field (nP : F)] h r h' cs →
      ∃ (isortss : List (List KLevel)) (sortsss : List (List (List KLevel))),
        isortss.length = as_suf.length ∧
        sortsss.length = as_suf.length ∧
        ∀ t_idx < as_suf.length, ∃ M T isorts sortss,
          members[mIdx + t_idx]? = some M ∧
          memberNames[mIdx + t_idx]? = some T ∧
          isortss[t_idx]? = some isorts ∧
          sortsss[t_idx]? = some sortss ∧
          ModeledMemberShapeOut cS₀.env cS₁.env cS₀.t B memberNames (mIdx + t_idx) T lps nP
            ta0 resSort M isorts sortss := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro mIdx rc adv_rc bp tas plvl0 pty0 r h h' cs _ _ _ _ _ _ _ _ htas _ _ ev
    match Obs.«KernelModeled::peers_agree_shapes».obs ev with
    | .Nil .. => exact ⟨[], [], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ ld .. =>
      obtain ⟨_, _, hne, _, _⟩ := RepList.cons_of_load htas ld
      cases hne
  | cons a_hd as_tl ih =>
    intro mIdx rc adv_rc bp tas plvl0 pty0 r h h' cs
      hlen haddr_suf hsub hgood hscope hrc hadv hbp htas hplvl0 hpty0 ev
    match Obs.«KernelModeled::peers_agree_shapes».obs ev with
    | .Nil ld .. =>
      have hne := RepList.nil_of_load htas ld
      cases hne
    | .Cons xt xrest m_ci p_ci cs_ci xnl xty xnp xni xnc _ xmblk xiidx _
        m_aeq _ _ m_ws _ _ m_mb cs_mb m_cons m_nil _ m_es cs_es
        m_nil2 _ m_saf _ _ m_hnf _ _ m_ft _ v_sum1 _ m_pa cs_pa
        v_lm m_grs cs_grs v_sum2 m_nil3 _ m_leq cs_leq _ m_ctors cs_ctors cs_rec
        ld_tas ev_ci ld_ind _ ev_aeq hv_aeq heq_nl heq_np ev_ws hm_cons hm_nil ev_mb hv_mb
        hm_nil2 ev_es ev_saf ev_hnf hv_hnf op_sum1 ev_ft hv_ft ev_pa op_sum2 hm_nil3
        ev_grs ev_leq hv_leq ev_ctors ev_rec hc =>
      obtain ⟨a', tl', hcons_eq, ha_hd, htl_rep⟩ := RepList.cons_of_load htas ld_tas
      injection hcons_eq with ha_eq htl_eq; subst ha_eq htl_eq
      have hmIdx_lt : mIdx < members.length := by simp at hlen; omega
      have hmIdx_names : mIdx < memberNames.length := by omega
      obtain ⟨M, hM_get, hvs_M, hcload_M, hload_M⟩ := hmload mIdx hmIdx_lt
      have hM_mem : M ∈ members := List.mem_of_getElem? hM_get
      obtain ⟨T, hT_get⟩ : ∃ T, memberNames[mIdx]? = some T :=
        ⟨memberNames[mIdx]'hmIdx_names, List.getElem?_eq_getElem hmIdx_names⟩
      have ha_iprj : ixAddr a_hd = iprjAddr (ixAddr b₀) mIdx := by
        rw [hb₀]
        simpa [Nat.add_zero] using haddr_suf 0 a_hd rfl
      have hsub_ci : ∀ x ∈ cs_ci, x ∈ cs_root := fun x hx => hsub x (by simp [hc, hx])
      obtain ⟨nl', ty', np', ni', nctors', mblk', b_m, ld_ind', hb_m, hbm_eq,
          hraw_M, hv₀_M, hv₁_M, hnp_M, hni_M, hnc_M⟩ :=
        hload_M xt p_ci a_hd h m_ci cs_ci hsub_ci ha_hd ha_iprj ev_ci
      rw [ld_ind'] at ld_ind
      injection ld_ind with hval; injection hval with _ _ h1
      injection h1 with hnl_eq h1; injection h1 with hty_eq h1; injection h1 with hnp_eq h1
      injection h1 with hni_eq h1; injection h1 with hnc_eq h1; injection h1 with _ h1
      injection h1 with hmb_eq h1; injection h1 with hiidx_eq _
      rcases hnl_eq.symm with rfl
      rcases hty_eq.symm with rfl
      rcases hnp_eq.symm with rfl
      rcases hni_eq.symm with rfl
      rcases hnc_eq.symm with rfl
      rcases hmb_eq.symm with rfl
      rcases hiidx_eq.symm with rfl
      subst heq_nl heq_np hv_mb hv_hnf hv_ft hv_leq
      have e_ci := ev_ci.heap_extends
      have e_aeq := ev_aeq.heap_extends
      have e_ws := ev_ws.heap_extends
      have e_nil : Heap.Extends m_ws m_nil := by rw [hm_nil]; exact Heap.Extends.snoc _ _
      have e_cons : Heap.Extends m_nil m_cons := by rw [hm_cons]; exact Heap.Extends.snoc _ _
      have e_mb := ev_mb.heap_extends
      have e_nil2 : Heap.Extends m_mb m_nil2 := by rw [hm_nil2]; exact Heap.Extends.snoc _ _
      have e_es := ev_es.heap_extends
      have e_saf := ev_saf.heap_extends
      have e_hnf := ev_hnf.heap_extends
      have e_ft := ev_ft.heap_extends
      have e_pa := ev_pa.heap_extends
      have e_nil3 : Heap.Extends m_pa m_nil3 := by rw [hm_nil3]; exact Heap.Extends.snoc _ _
      have e_grs := ev_grs.heap_extends
      have e_leq := ev_leq.heap_extends
      have e_ctors := ev_ctors.heap_extends
      have e_to_ws := e_ci.trans e_aeq
      have e_to_cons := e_to_ws.trans (e_ws.trans (e_nil.trans e_cons))
      have e_to_es := e_to_cons.trans (e_mb.trans e_nil2)
      have e_to_hnf := e_to_es.trans (e_es.trans e_saf)
      have e_to_ft := e_to_hnf.trans e_hnf
      have e_to_pa := e_to_ft.trans e_ft
      have e_to_grs := e_to_pa.trans (e_pa.trans e_nil3)
      have e_to_leq := e_to_grs.trans e_grs
      have e_to_ctors := e_to_leq.trans e_leq
      have e_to_rec := e_to_ctors.trans e_ctors
      -- b_m = b₀ from address_eq = 1
      have hbm_b₀ : b_m = b₀ := by
        obtain ⟨hv_eq, _⟩ := Lib.address_eq_spec ev_aeq hb_m
          (Bytes.repAddressRef_heapMono₂ addrTy e_ci hbp)
        rw [hv_aeq] at hv_eq
        by_cases he : b_m = b₀
        · exact he
        · simp [he] at hv_eq
      rcases hbm_b₀.symm with rfl
      -- 1. ConstantValCheckJ on former in cS₀
      have hlps_M : M.cvA.levelParams = List.range lps.length := by
        rw [hvs_M.2.1, hlps_mems M hM_mem]; exact hlps
      have hpos_M : PosSortLift cS₀.env M.cvA := PosSortLift.of_range hlps_M
      have hv₀_aeq : ValRepExact cS₀.κ m_aeq (.field (lps.length : F)) xty M.cvA :=
        ⟨hv₀_M.1, hv₀_M.2.1, hv₀_M.2.2.1, hv₀_M.2.2.2.mono e_aeq⟩
      have hty_nil2 : TypesRep cS₀.κ (fun _ => default) m_nil2 0
          (.ptr (.enum kexprListEnum) m_mb.length) := by
        rw [hm_nil2]; exact typesRep_alloc_nil cS₀.κ (fun _ => default) m_mb
      have hcg₀_es : CoreGood cS₀ cs_es :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₀ cl)
      obtain ⟨hcvM_chk, _, _, _, hinfM, _, _, _⟩ :=
        constantValCheckJ_of_scoped (c := cS₀) (Γ := fun _ => default) hvs_M hv₀_aeq
          (hlbd_mems M hM_mem) (hfv_mems M hM_mem)
          (hfresh_mems M hM_mem) (hbasis_mems M hM_mem) (hshape_mems M hM_mem)
          hef₀.store hpos_M ev_ws (e_ws.trans (e_nil.trans (e_cons.trans (e_mb.trans e_nil2))))
          (hadv.mono e_to_es) hty_nil2 hef₀ hlf₀ hcg₀_es ev_es
      rw [hlps_M, posOf_range] at hinfM
      have hfv_M : M.cvA.type.hasFvar = false :=
        annotates_hasFvar_false hvs_M.2.2 (hfv_mems M hM_mem)
      have hnp_M : NoProjIn memberNames M.cvA.type = true :=
        infer_noProjIn hinfM hproj₀ hfv_M
      -- 2. Former is block-member-free (raw scan at cR)
      have hty_raw_cR : RawTmExact cR.κ 0 (fun _ => default) m_ci 0 M.rawType M.cvA.type xty := by
        rw [ScopedCtx.κ_eq cR, htR]
        have h0 := hraw_M 0 (fun _ => default)
        rwa [hlps_M, posOf_range] at h0
      have hnil_bas : RepList addrListEnum (Bytes.RepAddressRef addrTy) m_cons []
          (.ptr (.enum addrListEnum) m_ws.length) :=
        RepLinkedList.nil (e_cons.getElem?_eq (by rw [hm_nil]; simp))
      have hbas_cons : RepList addrListEnum (Bytes.RepAddressRef addrTy) m_cons [b₀]
          (.ptr (.enum addrListEnum) m_nil.length) :=
        RepLinkedList.cons (by rw [hm_cons]; simp)
          (Bytes.repAddressRef_heapMono₂ addrTy e_to_cons hbp) hnil_bas
      have hgoodR : Good cR.toCtx cs := ⟨by rw [hER]; exact hgood.1, hgood.2⟩
      have hmf_M : exprMemberFree memberNames M.cvA.type = true :=
        expr_mentions_block_zero_block_spec hb₀ hpeer hraw
          (hgoodR.sub (fun x hx => by simp [hc, hx]))
          (hscope.sub (fun x hx => by simp [hc, hx]))
          (hty_raw_cR.toTmExact.mono (e_aeq.trans (e_ws.trans (e_nil.trans e_cons))))
          hnp_M hbas_cons ev_mb
      -- 3. has_n_leading_foralls + former_is_tele
      have hM_nIdx_lt : M.nIdx < 72057594037927936 := hnIdx_lt M hM_mem
      have hM_nc_lt : M.ctors.length < 72057594037927936 := hnCtors_lt M hM_mem
      obtain ⟨_, _, rbsP, rbodyP, bsP, bodyP, hstR_P, hstE_P, hrbsP_len, hbsP_len⟩ :=
        has_n_leading_foralls_one_spec nP hnP_lt
          (hty_raw_cR.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_cons.trans (e_mb.trans (e_nil2.trans (e_es.trans e_saf))))))))
          ev_hnf
      rw [hni_M] at op_sum1 op_sum2
      rw [evalBinOp_add_nat nP M.nIdx op_sum1] at ev_ft
      obtain ⟨_, bsT, sT, hstT, hbsT_len⟩ :=
        former_is_tele_one_bounded_spec (nP + M.nIdx) (by omega)
          (hty_raw_cR.toTmExact.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_cons.trans (e_mb.trans (e_nil2.trans (e_es.trans (e_saf.trans e_hnf)))))))))
          ev_ft
      -- 4. Param agreement against member 0 former in cS₀
      have hty_exact_cS₀ : TmExact cS₀.κ 0 (fun _ => default) m_ci 0 M.cvA.type xty := by
        have h0 := hv₀_M.2.2.2 0 (fun _ => default)
        rwa [hlps_M, posOf_range] at h0
      have hcg₀_pa : CoreGood cS₀ cs_pa :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₀ cl)
      have hpa_M : StructDomsShared cS₀.env ta0 M.cvA.type nP :=
        check_param_agreement_staged_spec (c := cS₀) (by omega) (hadv.mono e_to_pa) hef₀ hlf₀
          hcg₀_pa (hpty0.mono e_to_pa)
          (hty_exact_cS₀.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_cons.trans (e_mb.trans (e_nil2.trans (e_es.trans (e_saf.trans (e_hnf.trans e_ft)))))))))).toTm
          ev_pa
      -- 5. Result sort level agrees with resSort via get_result_sort_level + level_equal
      rw [evalBinOp_add_nat nP M.nIdx op_sum2] at ev_grs
      have hty_nil3 : TypesRep cS₀.κ (fun _ => default) m_nil3 0
          (.ptr (.enum kexprListEnum) m_pa.length) := by
        rw [hm_nil3]; exact typesRep_alloc_nil cS₀.κ (fun _ => default) m_pa
      have hcg₀_grs : CoreGood cS₀ cs_grs :=
        CoreGood.ofRaw (hgood.sub (fun x hx => by simp [hc, hx])) (fun cl _ => hall₀ cl)
      obtain ⟨ℓ_m, hℓ_m, hsort_m⟩ :=
        get_result_sort_level_staged_bounded_spec (c := cS₀) (nP + M.nIdx) (by omega)
          (hadv.mono e_to_grs) hty_nil3 (ghostScoped_zero _) hef₀ hlf₀ hcg₀_grs
          (hty_exact_cS₀.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_cons.trans (e_mb.trans (e_nil2.trans (e_es.trans
              (e_saf.trans (e_hnf.trans (e_ft.trans (e_pa.trans e_nil3)))))))))))).toTm
          ev_grs
      have hbd_leq : IxVM.Consistency.Bounded cs_leq :=
        (hgood.sub (fun x hx => by simp [hc, hx])).2
      have hlv_m_eq : LvEq ℓ_m resSort := by
        obtain ⟨hr_eq, _⟩ := Levels.levelEqual_step ev_leq v_lm plvl0 rfl hbd_leq ℓ_m resSort
          hℓ_m (repKLevel_heapMono₂ e_to_leq hplvl0)
        have ht : IxVM.Refinement.KernelLevels.levelEqual ℓ_m resSort = true := by
          by_contra hf
          simp [hf] at hr_eq
        exact IxVM.Refinement.KernelLevels.levelEqual_eq_true_sound ht
      have hsT_lveq : LvEq sT resSort :=
        fun φ => (hsort_m bsT sT hstT φ).trans (hlv_m_eq φ)
      -- 6. Index binder sorts from former typing weakened to cS₁.env
      obtain ⟨tfvs_M, isorts_M, hop_M, hfs_M⟩ :=
        index_fieldSortsJ_of_former hcvM_chk hstT hExt
      have hbfs_M : BlockFieldSortsJ rulesJ cS₁.env true resSort nP (tfvs_M.drop nP) []
          M.nIdx isorts_M false :=
        BlockFieldSortsJ.of_fieldSortsJ (fieldSortsJ_prop_congr_sort (s₂ := resSort) hfs_M)
      -- 7. Constructors checked in cS₁ via check_modeled_ctor_shapes
      have hty_exact_cS₁ : TmExact cS₁.κ 0 (fun _ => default) m_ci 0 M.cvA.type xty := by
        have h0 := hv₁_M.2.2.2 0 (fun _ => default)
        rwa [hlps_M, posOf_range] at h0
      have hgood₁_ctors : Good cS₁.toCtx cs_ctors :=
        ⟨by rw [hE₁]; exact (hgood.sub (fun x hx => by simp [hc, hx])).1,
          (hgood.sub (fun x hx => by simp [hc, hx])).2⟩
      have hrc₁ : Claim.RCLimRep cS₁.t bAddr cS₁.lim m_leq rc := by
        rw [ht₁, hlim₁]; exact hrc.mono e_to_ctors
      have hadv₁ : RCRep cS₁.t cS₁.lim m_leq adv_rc := by
        rw [ht₁, hlim₁]; exact hadv.mono e_to_ctors
      have hcload_M' : ModeledCtorLoadAt cS₁.κ cS₁.t b₀ nP mIdx cs_root M.ctors M.ctorsA M.ctorRawTypes := by
        rw [ht₁]; exact hcload_M
      rw [hnc_M, hni_M] at ev_ctors
      obtain ⟨sortss_M, hsortss_len, hctors_out⟩ :=
        check_modeled_ctor_shapes_go (cS₁ := cS₁) (cR := cR) hall₁ (htR.trans ht₁.symm)
          (hER.trans hE₁.symm) hb₀ hmIdx_names hT_get hlps hlps_lt hnP_lt hM_nIdx_lt hM_nc_lt
          (hnF_lt M hM_mem) (fun _ => rfl) hcload_M'
          (hlps_ctors M hM_mem) (hlbd_ctors M hM_mem) (hfv_ctors M hM_mem)
          (hfresh_ctors M hM_mem) (hbasis_ctors M hM_mem) (hshape_ctors M hM_mem)
          hproj₁ hef₁ hlf₁ hraw hpeer
          M.ctors.length 0 (Nat.add_zero _)
          (fun x hx => hsub x (by simp [hc, hx]))
          hgood₁_ctors
          (hscope.sub (fun x hx => by simp [hc, hx]))
          hrc₁ hadv₁
          (hty_exact_cS₁.mono (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_cons.trans (e_mb.trans (e_nil2.trans (e_es.trans
              (e_saf.trans (e_hnf.trans (e_ft.trans (e_pa.trans
                (e_nil3.trans (e_grs.trans e_leq)))))))))))))).toTm
          (Bytes.repAddressRef_heapMono₂ addrTy (e_aeq.trans (e_ws.trans (e_nil.trans
            (e_cons.trans (e_mb.trans (e_nil2.trans (e_es.trans
              (e_saf.trans (e_hnf.trans (e_ft.trans (e_pa.trans
                (e_nil3.trans (e_grs.trans e_leq))))))))))))) hb_m)
          (repKLevel_heapMono₂ e_to_ctors hplvl0)
          ev_ctors
      -- 8. Recurse on remaining members
      obtain ⟨isortss_tl, sortsss_tl, hi_len, hs_len, htl_out⟩ :=
        ih (mIdx + 1) (by simp at hlen; omega)
          (fun t_idx a ha => by
            have h0 := haddr_suf (t_idx + 1) a ha
            rwa [show mIdx + (t_idx + 1) = mIdx + 1 + t_idx by omega] at h0)
          (fun x hx => hsub x (by simp [hc, hx]))
          (hgood.sub (fun x hx => by simp [hc, hx]))
          (hscope.sub (fun x hx => by simp [hc, hx]))
          (hrc.mono e_to_rec) (hadv.mono e_to_rec)
          (Bytes.repAddressRef_heapMono₂ addrTy e_to_rec hbp)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_to_rec htl_rep)
          (repKLevel_heapMono₂ e_to_rec hplvl0) (hpty0.mono e_to_rec) ev_rec
      refine ⟨isorts_M :: isortss_tl, sortss_M :: sortsss_tl,
        by simp [hi_len], by simp [hs_len], fun t_idx ht_idx => ?_⟩
      cases t_idx with
      | zero =>
        rw [Nat.add_zero]
        refine ⟨M, T, isorts_M, sortss_M, hM_get, hT_get, rfl, rfl,
          ⟨hvs_M, hcvM_chk, hmf_M, ⟨rbsP, rbodyP, hstR_P, hrbsP_len⟩,
            ⟨bsP, bodyP, hstE_P, hbsP_len⟩, ⟨bsT, sT, hstT, hbsT_len, hsT_lveq⟩,
            hpa_M, ⟨tfvs_M, sT, hop_M, hsT_lveq, hbfs_M⟩, hsortss_len, fun j hj => ?_⟩⟩
        obtain ⟨c, cA, s, hc', hcA', hs', hout'⟩ := hctors_out j hj
        rw [Nat.zero_add] at hc' hcA' hout'
        rw [ht₁] at hout'
        exact ⟨c, cA, s, hc', hcA', hs', hout'⟩
      | succ t' =>
        obtain ⟨M', T', is', ss', hM', hT', his', hss', hout'⟩ := htl_out t' (by simp at ht_idx; omega)
        rw [show mIdx + 1 + t' = mIdx + (t' + 1) by omega] at hM' hT' hout'
        exact ⟨M', T', is', ss', hM', hT', his', hss', hout'⟩

/-! ## Section 6: Projection Eligibility (`modeled_proj_eligible`, `block_has_neg_occ`,
`proj_allowed_at`, `TowerHead`, and `TowerO5`) -/

theorem field_has_neg_ret_bit {xe xm r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::field_has_neg" [xe, xm] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  cases Obs.«KernelModeled::field_has_neg».obs ev with
  | Forall_n1 _ _ _ _ _ _ _ hr _ _ => exact Or.inr hr
  | other _ _ _ _ hr _ _ => exact Or.inl hr
  | Forall_other _ _ _ _ _ _ cs2 _ _ _ ev2 hc =>
    exact field_has_neg_ret_bit ev2
  | Let _ _ _ cs2 _ _ _ _ _ ev2 hc =>
    exact field_has_neg_ret_bit ev2
termination_by cs.length
decreasing_by
  all_goals simp only [hc, List.length_cons, List.length_append]; omega

theorem fields_have_neg_ret_bit {xty xnf xm r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::fields_have_neg" [xty, xnf, xm] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  cases Obs.«KernelModeled::fields_have_neg».obs ev with
  | n0 _ hr _ _ => exact Or.inl hr
  | other_Forall_n1 _ _ _ _ _ _ _ _ hr _ _ => exact Or.inr hr
  | other_other _ _ _ _ _ hr _ _ => exact Or.inl hr
  | other_Forall_other _ _ _ _ _ _ cs2 _ _ _ _ _ _ ev2 hc =>
    exact fields_have_neg_ret_bit ev2
  | other_Let _ _ _ cs2 _ _ _ _ _ _ ev2 hc =>
    exact fields_have_neg_ret_bit ev2
termination_by cs.length
decreasing_by
  all_goals simp only [hc, List.length_cons, List.length_append]; omega

theorem ctors_have_neg_ret_bit {xblk xpos xnc xm xcidx r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::ctors_have_neg" [xblk, xpos, xnc, xm, xcidx] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  cases Obs.«KernelModeled::ctors_have_neg».obs ev with
  | n0 _ hr _ _ => exact Or.inl hr
  | other_n1 =>
    rename_i hr _ _
    exact Or.inr hr
  | other_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev2 hc =>
    exact ctors_have_neg_ret_bit ev2
termination_by cs.length
decreasing_by simp only [hc, List.length_cons, List.length_append]; omega

theorem members_have_neg_ret_bit {xblk xmems xpos xlist r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::members_have_neg" [xblk, xmems, xpos, xlist] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  cases Obs.«KernelModeled::members_have_neg».obs ev with
  | Nil _ hr _ _ => exact Or.inl hr
  | Cons_Indc_n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact Or.inr hr
  | Cons_Indc_other _ _ _ _ _ _ _ _ _ _ _ _ _ cs2 _ _ _ _ _ _ ev2 hc =>
    exact members_have_neg_ret_bit ev2
  | Cons_other _ _ cs2 _ _ _ _ ev2 hc =>
    exact members_have_neg_ret_bit ev2
termination_by cs.length
decreasing_by
  all_goals simp only [hc, List.length_cons, List.length_append]; omega

theorem block_has_neg_occ_ret_bit {xblk r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::block_has_neg_occ" [xblk] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  cases Obs.«KernelModeled::block_has_neg_occ».obs ev with
  | Muts _ _ _ _ _ _ _ _ _ _ _ _ _ ev_m _ => exact members_have_neg_ret_bit ev_m
  | other _ _ _ _ _ _ _ _ _ hr _ _ => exact Or.inl hr

private theorem eval_subst_range_params (nl : Nat) (φ : LevelParam → Nat) :
    ∀ l : KLevel, Level.eval φ (Level.subst (List.range nl) ((List.range nl).map .param) l) =
      Level.eval φ l := by
  intro l
  rw [Level.eval_subst]
  have hfn : Level.substFn φ (List.range nl) ((List.range nl).map .param) = φ := by
    funext p
    rw [← Level.eval_subst_go]
    by_cases hp : p < nl
    · have hget := InferAux.getElem?_eq_subst_go_range (us := (List.range nl).map Level.param)
        (by simpa using hp)
      rw [List.getElem?_map, List.getElem?_range hp] at hget
      simp only [Option.map_some, List.length_map, List.length_range] at hget
      have heq : Level.subst.go (List.range nl) ((List.range nl).map Level.param) p = .param p :=
        Option.some.inj hget.symm
      rw [heq]; rfl
    · have hnotin : p ∉ List.range nl := by simp [List.mem_range, hp]
      have hgo : ∀ (ks : List LevelParam) (vs : List KLevel), p ∉ ks →
          Level.subst.go ks vs p = .param p := by
        intro ks
        induction ks with
        | nil => intro vs _; cases vs <;> rfl
        | cons k ks ih =>
          intro vs hni
          cases vs with
          | nil => rfl
          | cons v vs =>
            have hne : k ≠ p := fun h => hni (h ▸ List.mem_cons_self)
            show (if k = p then v else Level.subst.go ks vs p) = .param p
            rw [ite_eq_right hne]
            exact ih vs (fun hm => hni (List.mem_cons_of_mem _ hm))
      rw [hgo _ _ hnotin]; rfl
  rw [hfn]

/-- Exact semantic equivalence for `Level.isNeverZero`: `l.isNeverZero = true` iff `l` is never
zero under any level-parameter valuation. -/
theorem isNeverZero_iff_eval_ne_zero (l : KLevel) :
    l.isNeverZero = true ↔ ∀ φ : LevelParam → Nat, Level.eval φ l ≠ 0 :=
  ⟨fun h φ => IxVM.Refinement.KernelLevels.isNeverZero_eval_ne_zero h φ,
    fun h => WhnfAux.isNeverZero_of_eval h⟩

/-- Standalone inversion of `KernelWhnf::type_sort_never` returning `1` on a `TmExact` type at
identity parameter levels `(List.range nl).map .param`. -/
theorem type_sort_never_one_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {nl : Nat} :
    ∀ (n : Nat) {k : Nat} {E : KExpr} {pe plvls : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      n < 72057594037927936 →
      IxVM.Consistency.Bounded cs →
      TmExact κ 0 Γ h k E pe →
      RepKLevelList h ((List.range nl).map .param) plvls →
      ObsFn W "KernelWhnf::type_sort_never" [pe, .field (n : F), plvls] h (.field 1) h' cs →
      ∃ bs s, E.stripPis n = some (bs, .sort s) ∧ ∀ φ : LevelParam → Nat, Level.eval φ s ≠ 0
  | 0, k, E, pe, plvls, h, h', cs, _, hbd, hE, hlvls, ev => by
    rcases Obs.«KernelWhnf::type_sort_never».obs ev with
      ⟨_, _, _, _, _, hr, _, _⟩ |
      ⟨_, _, _, _, _, _, hne, _, _, _⟩ |
      ⟨x_l, cs_nz, v_inst, m_inst, cs_inst, ld_srt, _, ev_inst, ev_nz, hc⟩ |
      ⟨_, _, hne, _, _, _⟩ |
      ⟨_, _, _, _, hr, _, _⟩
    · exact absurd (Value.field.inj hr) one_ne_zero
    · exact absurd rfl hne
    · obtain ⟨s, rfl, hs⟩ := hE.sort_of_load ld_srt
      have hbd_inst : IxVM.Consistency.Bounded cs_inst :=
        RomBound.bounded_mono hbd (fun x hx => by simp [hc, hx])
      obtain ⟨_, hrep_sub, _⟩ := Levels.levelInstParams_step ev_inst x_l plvls rfl hbd_inst
        s ((List.range nl).map .param) hs hlvls
      obtain ⟨hr_nz, _⟩ := Levels.levelIsNotZero_step ev_nz v_inst rfl _ hrep_sub
      have hnz : (IxVM.Refinement.KernelLevels.substLevel s ((List.range nl).map .param)).isNeverZero = true :=
        WhnfAux.isNeverZero_of_answer hr_nz
      refine ⟨[], s, rfl, fun φ => ?_⟩
      have hne0 := IxVM.Refinement.KernelLevels.isNeverZero_eval_ne_zero hnz φ
      rw [IxVM.Refinement.KernelLevels.eval_substLevel_eq_subst, List.length_map, List.length_range,
        eval_subst_range_params nl φ s] at hne0
      exact hne0
    · exact absurd rfl hne
    · exact absurd (Value.field.inj hr) one_ne_zero
  | n + 1, k, E, pe, plvls, h, h', cs, hn, hbd, hE, hlvls, ev => by
    rcases Obs.«KernelWhnf::type_sort_never».obs ev with
      ⟨_, _, _, _, _, hr, _, _⟩ |
      ⟨_, x_body, _, cs_rec, v_sub, ld_fa, _, op_sub, ev_rec, hc⟩ |
      ⟨_, _, _, _, _, _, hv0, _, _, _⟩ |
      ⟨_, _, _, hr, _, _⟩ |
      ⟨_, _, _, _, hr, _, _⟩
    · exact absurd (Value.field.inj hr) one_ne_zero
    · obtain ⟨T, B, ℓ, rfl, _, hB, _⟩ := hE.forallE_of_load ld_fa
      rw [evalBinOp_sub_succ n op_sub] at ev_rec
      have hbd_rec : IxVM.Consistency.Bounded cs_rec :=
        RomBound.bounded_mono hbd (fun x hx => by simp [hc, hx])
      obtain ⟨bs, s, hst, hnz⟩ :=
        type_sort_never_one_spec n (by omega) hbd_rec hB hlvls ev_rec
      exact ⟨(T, bmeta ℓ) :: bs, s, by simp [Expr.stripPis, hst], hnz⟩
    · exact absurd hv0 (succ_field_ne_zero_bounded (by omega))
    · exact absurd (Value.field.inj hr) one_ne_zero
    · exact absurd (Value.field.inj hr) one_ne_zero

/-- `KernelModeled::modeled_proj_eligible` returning `1` for member `mIdx` of block `b₀` certifies:
zero indices (`nIdx = 0`), single constructor (`nCtors = 1`), positive field count (`nF > 0`),
matching constructor level/param counts, never-zero inductive result sort (`∀ φ, eval φ s ≠ 0`),
and `block_has_neg_occ = 0`. -/
theorem modeled_proj_eligible_one_spec {κ : _root_.Address → KKey} {b₀ : Bytes.Address}
    {mIdx nl nP nIdx nCtors cnl cnp nF : Nat} {ty : KExpr}
    {x_blk : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnl_lt : nl < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : nIdx < 72057594037927936)
    (hnCtors_lt : nCtors < 72057594037927936)
    (hnF_lt : nF < 72057594037927936)
    (hbd : IxVM.Consistency.Bounded cs)
    (hblk : Bytes.RepAddressRef addrTy h b₀ x_blk)
    (hiprj : ∀ (ptr : SourceValue F) (h₁ : Heap F) (cs₁ : List (Call F)),
      (∀ cl ∈ cs₁, cl ∈ cs) →
      ObsFn W "Ingress::get_ci_iprj" [x_blk, .field (mIdx : F)] h ptr h₁ cs₁ →
      ∃ (xty xu xmb xi : SourceValue F),
        loadValue h₁ ptr = .ok (.construct kciEnum "Induct"
          [.field (nl : F), xty, .field (nP : F), .field (nIdx : F), .field (nCtors : F),
            xu, xmb, xi]) ∧
        TmExact κ 0 (fun _ => default) h₁ 0 ty xty)
    (hcprj : ∀ (ptr : SourceValue F) (h₀ h₁ : Heap F) (cs₁ : List (Call F)),
      Heap.Extends h h₀ →
      (∀ cl ∈ cs₁, cl ∈ cs) →
      ObsFn W "Ingress::get_ci_cprj" [x_blk, .field (mIdx : F), .field 0] h₀ ptr h₁ cs₁ →
      ∃ (xcty xcb xci xcc xu : SourceValue F),
        loadValue h₁ ptr = .ok (.construct kciEnum "Ctor"
          [.field (cnl : F), xcty, xcb, xci, xcc, .field (cnp : F), .field (nF : F), xu]))
    (ev : ObsFn W "KernelModeled::modeled_proj_eligible"
      [x_blk, .field (mIdx : F)] h (.field 1) h' cs) :
    nIdx = 0 ∧ nCtors = 1 ∧ nF > 0 ∧
      (∃ bs s, ty.stripPis nP = some (bs, .sort s) ∧ ∀ φ : LevelParam → Nat, Level.eval φ s ≠ 0) ∧
      ∃ (h_neg : Heap F) (cs_neg : List (Call F)),
        Heap.Extends h h_neg ∧
        (∀ cl ∈ cs_neg, cl ∈ cs) ∧
        ObsFn W "KernelModeled::block_has_neg_occ" [x_blk] h_neg (.field 0) h' cs_neg := by
  cases Obs.«KernelModeled::modeled_proj_eligible».obs ev with
  | Induct_n1_n1_Ctor_other =>
    rename_i hr _ _
    exact absurd (Value.field.inj hr) one_ne_zero
  | Induct_n1_n1_other =>
    rename_i hr _ _
    exact absurd (Value.field.inj hr) one_ne_zero
  | Induct_n1_other =>
    rename_i hr _ _
    exact absurd (Value.field.inj hr) one_ne_zero
  | Induct_other =>
    rename_i hr _ _
    exact absurd (Value.field.inj hr) one_ne_zero
  | other =>
    rename_i hr _ _
    exact absurd (Value.field.inj hr) one_ne_zero
  | Induct_n1_n1_Ctor_n1 m_ip p_ip cs_ip xnl xty xnp xni xnc _ _ _ m_iz2 xiz_ni yiz_nc m_iz1
      _ _ v_sub1 m_tsn cs_tsn v_pl m_pl _ m_cp p_cp cs_cp xcnl _ _ _ _ xcnp xcnf _
      m_izf xkn yfj m_izp xq yeb m_izl _ v_sub2 _ v_sub3 yiz_nf _ y_neg cs_neg
      ev_ip ld_ip ev_iz1 op_sub1 ev_iz2 op_mul1 ev_pl ev_tsn ev_cp ld_cp
      op_sub2 ev_izl op_sub3 ev_izp op_mul2 ev_izf op_sub4 op_mul3 ev_neg op_res hc =>
    obtain ⟨xty', _, _, _, ld_ip', hty_ex⟩ := hiprj p_ip m_ip cs_ip (fun cl hcl => by simp [hc, hcl]) ev_ip
    rw [ld_ip'] at ld_ip
    injection ld_ip with hval; injection hval with _ _ h1
    injection h1 with hnl_eq h1; injection h1 with hty_eq h1; injection h1 with hnp_eq h1
    injection h1 with hni_eq h1; injection h1 with hnc_eq _
    subst hnl_eq hty_eq hnp_eq hni_eq hnc_eq
    -- nIdx = 0 and nCtors = 1 from is_zero(nIdx) * is_zero(nCtors - 1) = 1
    obtain ⟨hxiz, hm_iz1⟩ := Lib.is_zero_spec ev_iz1
    rcases hm_iz1 with rfl
    simp only [evalBinOp, Except.ok.injEq] at op_sub1
    subst op_sub1
    obtain ⟨hyiz, hm_iz2⟩ := Lib.is_zero_spec ev_iz2
    rcases hm_iz2 with rfl
    rw [hxiz, hyiz] at op_mul1
    simp only [evalBinOp, Except.ok.injEq, Value.field.injEq] at op_mul1
    have hni_f : ((nIdx : F)) = 0 := by
      by_cases h1 : ((nIdx : F)) = 0
      · exact h1
      · simp [h1] at op_mul1
    have hnIdx_zero : nIdx = 0 := (Ingress.natCast_eq_zero_56 hnIdx_lt).mp hni_f
    have hnc_f : ((nCtors : F)) - 1 = 0 := by
      by_cases h2 : ((nCtors : F)) - 1 = 0
      · exact h2
      · simp [h2] at op_mul1
    have hnCtors_one : nCtors = 1 := by
      have heq : (.field (nCtors : F) : SourceValue F) = .field (1 : F) :=
        congrArg Value.field (sub_eq_zero.mp hnc_f)
      exact nat_eq_of_field_eq_bounded (by omega) (by decide) heq
    -- type_sort_never = 1
    have hpl_rep : RepKLevelList m_pl ((List.range nl).map .param) v_pl := by
      have hnl_val : ZMod.val (nl : F) = nl :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : nl < 9223372036854775808) (by decide))
      simpa [hnl_val] using build_param_lvls_range_spec (nl := (nl : F)) (by omega) ev_pl
    have htsn := type_sort_never_one_spec nP hnP_lt
      (RomBound.bounded_mono hbd (fun cl hcl => by simp [hc, hcl]))
      (hty_ex.mono ev_pl.heap_extends) hpl_rep ev_tsn
    -- Ctor 0 has nF > 0
    have e_to_cp : Heap.Extends h m_tsn :=
      ev_ip.heap_extends.trans (ev_pl.heap_extends.trans ev_tsn.heap_extends)
    obtain ⟨_, _, _, _, _, ld_cp'⟩ :=
      hcprj p_cp m_tsn m_cp cs_cp e_to_cp (fun cl hcl => by simp [hc, hcl]) ev_cp
    rw [ld_cp'] at ld_cp
    injection ld_cp with hval2; injection hval2 with _ _ h2
    injection h2 with hcnl_eq h2; injection h2 with _ h2; injection h2 with _ h2
    injection h2 with _ h2; injection h2 with _ h2; injection h2 with hcnp_eq h2
    injection h2 with hcnf_eq _
    subst hcnl_eq hcnp_eq hcnf_eq
    simp only [evalBinOp, Except.ok.injEq] at op_sub2 op_sub3
    subst op_sub2 op_sub3
    obtain ⟨hxq, hm_izl⟩ := Lib.is_zero_spec ev_izl
    rcases hm_izl.symm with rfl
    obtain ⟨hyeb, hm_izp⟩ := Lib.is_zero_spec ev_izp
    rcases hm_izp.symm with rfl
    obtain ⟨hyizf, hm_izf⟩ := Lib.is_zero_spec ev_izf
    rcases hm_izf.symm with rfl
    have hnf_ne0 : ((nF : F)) ≠ 0 := by
      intro hzero
      rw [hzero] at hyizf
      simp only [ite_true] at hyizf
      rw [hyizf] at op_sub4
      simp only [evalBinOp, sub_self, Except.ok.injEq] at op_sub4
      rcases op_sub4.symm with rfl
      rw [hxq, hyeb] at op_mul2
      simp only [evalBinOp, Except.ok.injEq] at op_mul2
      rcases op_mul2.symm with rfl
      simp only [evalBinOp, mul_zero, Except.ok.injEq, Value.field.injEq] at op_mul3
      exact zero_ne_one op_mul3
    have hnF_pos : nF > 0 := by
      by_contra hle
      have h0 : nF = 0 := by omega
      subst h0; exact hnf_ne0 rfl
    -- block_has_neg_occ = 0 from 1 - y_neg = 1
    have hy_neg0 : y_neg = .field 0 := by
      rcases block_has_neg_occ_ret_bit ev_neg with hy0 | hy1
      · exact hy0
      · rw [hy1] at op_res
        simp only [evalBinOp, sub_self, Except.ok.injEq] at op_res
        exact absurd (Value.field.inj op_res) zero_ne_one
    subst hy_neg0
    exact ⟨hnIdx_zero, hnCtors_one, hnF_pos, htsn,
      m_cp, cs_neg, e_to_cp.trans ev_cp.heap_extends,
      (fun cl hcl => by simp [hc, hcl]), ev_neg⟩

/-- `KernelModeled::proj_allowed_at` returning `1` on a modeled block (`block_is_modeled ≠ 0`)
extracts `KernelModeled::modeled_proj_eligible = 1`. -/
theorem proj_allowed_at_modeled_one_spec {x_blk x_idx : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hmod : ∀ (r0 : SourceValue F) (m0 : Heap F) (cs0 : List (Call F)),
      (∀ cl ∈ cs0, cl ∈ cs) →
      ObsFn W "KernelModeled::block_is_modeled" [x_blk] h r0 m0 cs0 → r0 ≠ .field 0)
    (ev : ObsFn W "KernelModeled::proj_allowed_at" [x_blk, x_idx] h (.field 1) h' cs) :
    ∃ (m_mod : Heap F) (cs_elig : List (Call F)),
      Heap.Extends h m_mod ∧
      (∀ cl ∈ cs_elig, cl ∈ cs) ∧
      ObsFn W "KernelModeled::modeled_proj_eligible" [x_blk, x_idx] m_mod (.field 1) h' cs_elig := by
  cases Obs.«KernelModeled::proj_allowed_at».obs ev with
  | n0 m_mod cs_mod ev_mod _ _ hc =>
    exact absurd rfl (hmod (.field 0) m_mod cs_mod (fun cl hcl => by simp [hc, hcl]) ev_mod)
  | other _ m_mod _ cs_elig ev_mod _ ev_elig hc =>
    exact ⟨m_mod, cs_elig, ev_mod.heap_extends, (fun cl hcl => by simp [hc, hcl]), ev_elig⟩

private theorem foldl_max_eval_zero_mb (cty : KExpr) (nP : Nat) (sorts : List KLevel)
    (ψ : LevelParam → Nat) (hsorts : ∀ j, Level.eval ψ (sorts.getD j .zero) = 0) :
    ∀ (js : List Nat) (acc : KLevel),
      Level.eval ψ acc = 0 →
      Level.eval ψ
        (js.foldl (fun a j => if Ix.Kernel.structUsedLater cty nP j then .max a (sorts.getD j .zero) else a) acc)
        = 0
  | [], acc, hacc => hacc
  | j :: js, acc, hacc => by
    simp only [List.foldl_cons]
    split
    · exact foldl_max_eval_zero_mb cty nP sorts ψ hsorts js _
        (by rw [Level.eval, hacc, hsorts j]; rfl)
    · exact foldl_max_eval_zero_mb cty nP sorts ψ hsorts js acc hacc

/-- `TowerO5` for `structProjGuards` from `BlockFieldSortsJ` (works for any `resSort`). -/
theorem structProjGuards_o5_of_blockFieldSortsJ {cty : KExpr} {nP nF : Nat} {resSort : KLevel}
    {sorts : List KLevel} {isProp sub : Bool} {J : Judgements .anon} {env : Env .anon}
    {xFvs idxArgs : List KExpr}
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfs : BlockFieldSortsJ J env isProp resSort nP xFvs idxArgs nF sorts sub)
    (i : Nat) (hi : i < nF) :
    (Level.isEquiv resSort .zero == some true) = false →
    ∀ ψ : LevelParam → Nat, Level.eval ψ resSort = 0 →
      Level.eval ψ ((Ix.Kernel.structProjGuards cty nP nF sorts).getD i .zero) = 0 := by
  intro hne ψ h0
  have hfp : isProp = false := hisProp.trans hne
  have hlenS : sorts.length = nF := hfs.1
  have hsorts0 : ∀ j, Level.eval ψ (sorts.getD j .zero) = 0 := by
    intro j
    by_cases hj : j < nF
    · obtain ⟨_, _, u, _, hu, _, _, hle, _⟩ := hfs.2 j hj
      have hget : sorts.getD j .zero = u := by
        rw [List.getD_eq_getElem?_getD, hu]; rfl
      rw [hget]
      have := hle hfp ψ
      omega
    · have hget : sorts.getD j .zero = .zero := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget]; rfl
  unfold Ix.Kernel.structProjGuards
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  dsimp only [Option.map_some, Option.getD_some]
  exact foldl_max_eval_zero_mb cty nP sorts ψ hsorts0 (List.range i) _ (hsorts0 i)

/-- Direct `TowerO5` witness when `entry.structSort` is never zero (as certified by
`modeled_proj_eligible = 1`). -/
theorem towerO5_of_never_zero {entry : ProjEntry .anon}
    (hnever : ∀ φ : LevelParam → Nat, Level.eval φ entry.structSort ≠ 0) :
    TowerO5 entry :=
  fun _ ψ h0 => absurd h0 (hnever ψ)

/-- For any eligible single-constructor index-free modeled member (`nIdx = 0`, `nCtors = 1`,
`nF > 0`, `∀ φ, eval φ resSort ≠ 0`), `checkStructProjTable` succeeds (`structProjBodies`
succeeds with well-formed bodies), and the resulting `ProjTable` at `off = 1` satisfies
`Ix.Kernel.TowerHead` and `TowerO5` on every field `i < nF`. -/
theorem modeled_proj_table_ok {env : Env .anon} {T C : KKey}
    {lps : List LevelParam} {nP nF : Nat} {sT resSort : KLevel}
    {sorts : List KLevel} {cvT cvC : KConstantVal} {caps : IndCaps .anon}
    {bsT cbs : List (KExpr × BinderMeta)}
    (hresT : Ix.Kernel.reservedBasisNames.contains T = false)
    (hresC : Ix.Kernel.reservedBasisNames.contains C = false)
    (hfindT : env.find? T = some (.indInfo cvT caps))
    (hlpsT : cvT.levelParams = lps)
    (hstripT : cvT.type.stripPis nP = some (bsT, .sort sT))
    (hsT_eq : ∀ φ : LevelParam → Nat, Level.eval φ sT = Level.eval φ resSort)
    (hnever : ∀ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0)
    (hfindC : env.find? C = some (.ctorInfo cvC nP nF))
    (hlpsC : cvC.levelParams = lps)
    (hstripC : cvC.type.stripPis (nP + nF) =
      some (cbs, Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt nF nP)))
    (hfv : cvC.type.hasFvar = false)
    (hlpd : cvC.type.allLevelParamsDefined lps = true)
    (hcr : cvC.type.constsResolve env = true)
    (hlbd : cvC.type.looseBVarsBounded 0 = true)
    (hfn_fresh : ∀ j < nF, env.find? (Ix.Kernel.projFnName T j) = none)
    (htbl_fresh : env.find? (Ix.Kernel.projTableName T) = none) :
    ∃ (bodies : Array KExpr) (tbl : ProjTable .anon) (env₂ : Env .anon),
      Ix.Kernel.structProjBodies T nP nF cvC.type = some bodies ∧
      tbl = ⟨T, lps, nP, C, nF, resSort, bodies,
        Ix.Kernel.structProjGuards cvC.type nP nF sorts, 1⟩ ∧
      Ix.Kernel.checkStructProjTable (m := Ix.Kernel.CheckM .anon)
        T C lps nP nF resSort (Ix.Kernel.structProjGuards cvC.type nP nF sorts) 1 cvC env =
        .ok env₂ ∧
      env₂ = ⟨.projInfo tbl :: env.consts⟩ ∧
      (∀ i < nF, Ix.Kernel.TowerHead env (tbl.entry i) ∧ TowerO5 (tbl.entry i)) := by
  have hT_some : (env.find? T).isSome = true := by rw [hfindT]; rfl
  have hstrip_some : (cvC.type.stripPis (nP + nF)).isSome = true := by rw [hstripC]; rfl
  obtain ⟨env₂, hchk⟩ := checkStructProjTable_ok (guards := Ix.Kernel.structProjGuards cvC.type nP nF sorts)
    (off := 1) hT_some hstrip_some hfv hlpd hcr hlbd hfn_fresh htbl_fresh
  obtain ⟨bodies, hbodies, _, _, _, htb_eq⟩ :=
    Ix.Kernel.checkStructProjTable_inv hchk
  let tbl : ProjTable .anon :=
    ⟨T, lps, nP, C, nF, resSort, bodies, Ix.Kernel.structProjGuards cvC.type nP nF sorts, 1⟩
  refine ⟨bodies, tbl, env₂, hbodies, rfl, hchk, htb_eq, fun i hi => ⟨?_, ?_⟩⟩
  · refine ⟨hresT, hresC, hi,
      ⟨cvT, caps, hfindT, hlpsT, bsT, sT, hstripT, hsT_eq⟩,
      ⟨cvC, hfindC, hlpsC, cbs, by simpa [Ix.Kernel.structPsAt, Nat.add_comm] using hstripC⟩,
      Or.inl (Nat.le_refl 1)⟩
  · exact towerO5_of_never_zero hnever

/-! ## Section 7: Headline Inversion of `KernelModeled::check_modeled_block_info` -/

private theorem membersRep_of_repMutConst_mb {h : Heap F} {xs : List Ixon.MutConst}
    {p : SourceValue F} (rep : RepList Ingress.mutConstListEnum Ingress.RepMutConst h xs p) :
    Core.Specs.Callees.MembersRep h xs p := by
  induction rep with
  | nil cell => exact .nil cell
  | cons cell hd _ ih => exact .cons cell hd.toMutShape ih

/-- Combined output of `KernelModeled::check_modeled_block_info`: all Pass-1 member & constructor
facts (including Gate G2 `uNestCanonCrest`/`uNestOcc = false`), shared `ptypes` opening for
`nP` parameters, exact `univ_offset` (`= 1 ↔ ∀ φ, Level.eval φ resSort ≠ 0`), and the Pass-2 /
Pass-3 / Pass-4 raw sub-observations (`build_flat_originals`, `nested_walk`, `build_root_holes`,
`peers_check_pos`, `check_aux_members`). -/
structure ModeledBlockInfoOut (env₀ env₁ : Env .anon) (t : Ix.Kernel.RoleTable)
    (B : _root_.Address) (memberNames : List KKey) (lps : List LevelParam) (nP : Nat)
    (members : List ModeledMemberData)
    (κ₀ : _root_.Address → KKey) (lim : Option Nat)
    (xrc xb : SourceValue F) (h h' : Heap F) (cs : List (Call F))
    (cb : Ixon.Constant) (msB : Array Ixon.MutConst) (ind₀ : Ixon.Inductive)
    (as_t : List Bytes.Address) (resSort : KLevel) (off : Nat)
    (isortss : List (List KLevel)) (sortsss : List (List (List KLevel))) : Prop where
  all_indc_safe : ∀ m ∈ msB.toList, ∃ ind, m = .indc ind ∧ ind.isUnsafe = false ∧ ind.params.toNat = nP
  ms_nonempty : msB[0]? = some (.indc ind₀)
  ms_size : msB.size = members.length
  as_t_len : as_t.length = msB.size
  as_t_iprj : ∀ i a, as_t[i]? = some a → ixAddr a = iprjAddr B i
  members_no_role : ∀ i < msB.size, ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (iprjAddr B i)
  off_le : off ≤ 1
  off_iff : off = 1 ↔ ∀ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0
  isortss_len : isortss.length = members.length
  sortsss_len : sortsss.length = members.length
  members_out : ∀ mIdx < members.length, ∃ M₀ M T isorts sortss,
    members[0]? = some M₀ ∧
    members[mIdx]? = some M ∧
    memberNames[mIdx]? = some T ∧
    isortss[mIdx]? = some isorts ∧
    sortsss[mIdx]? = some sortss ∧
    ModeledMemberShapeOut env₀ env₁ t B memberNames mIdx T lps nP M₀.cvA.type resSort M isorts sortss
  -- Shared parameter types (`ptypes`) and Pass 2 / Pass 3 / Pass 4 sub-observations
  sub_obs : ∃ (x_ta x_lvl0 x_ptypes x_orig x_derived x_param_lvls
        x_types_root x_root_ars x_root_vals : SourceValue F)
      (m_pt m_pa m_bo m_nw m_pl m_n1 m_n2 m_brh m_pc : Heap F)
      (cs_bo cs_nw cs_brh cs_pc cs_au : List (Call F))
      (fvsP : List KExpr) (rest₀ : KExpr) (ΓP : Nat → KExpr) (M₀ : ModeledMemberData)
      (r_pc r_au : SourceValue F),
    members[0]? = some M₀ ∧
    Heap.Extends h m_pt ∧
    Heap.Extends m_pt m_pa ∧
    Heap.Extends m_pa m_bo ∧
    Heap.Extends m_bo m_nw ∧
    Heap.Extends m_nw m_pl ∧
    Heap.Extends m_pl m_n1 ∧
    Heap.Extends m_n1 m_n2 ∧
    Heap.Extends m_n2 m_brh ∧
    Heap.Extends m_brh m_pc ∧
    Heap.Extends m_pc h' ∧
    (∀ cl ∈ cs_bo, cl ∈ cs) ∧
    (∀ cl ∈ cs_nw, cl ∈ cs) ∧
    (∀ cl ∈ cs_brh, cl ∈ cs) ∧
    (∀ cl ∈ cs_pc, cl ∈ cs) ∧
    (∀ cl ∈ cs_au, cl ∈ cs) ∧
    RCRep t lim m_nw xrc ∧
    (∃ b, ixAddr b = B ∧ Bytes.RepAddressRef addrTy m_pa b xb) ∧
    RepList addrListEnum (Bytes.RepAddressRef addrTy) m_nw as_t x_ta ∧
    RepKLevel m_nw resSort x_lvl0 ∧
    RepKLevelList m_pl (lps.map .param) x_param_lvls ∧
    m_n1 = m_pl ++ [.construct Obs.Names.«Lists::Node<Field>» "Nil" []] ∧
    m_n2 = m_n1 ++ [.construct Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []] ∧
    openPisAtFvars nP M₀.cvA.type 0 = some (fvsP, rest₀) ∧
    (∀ j < nP, ∃ fv, fvsP[j]? = some fv ∧ ΓP j = fv.fvarTypeD) ∧
    TypesRep κ₀ ΓP m_nw nP x_ptypes ∧
    GhostScoped ΓP nP ∧
    ObsFn W "KernelCheck::build_flat_originals" [xb, .field 0] m_pa x_orig m_bo cs_bo ∧
    ObsFn W "KernelModeled::nested_walk" [xb, x_orig, .field 0] m_bo x_derived m_nw cs_nw ∧
    ObsFn W "KernelModeled::build_root_holes"
      [x_ta, .field (nP : F), x_param_lvls, .field 0, x_ptypes,
        .ptr (.enum Obs.Names.«Lists::Node<Field>») m_pl.length,
        .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m_n1.length]
      m_n2 (.tuple [x_types_root, x_root_ars, x_root_vals]) m_brh cs_brh ∧
    ObsFn W "KernelModeled::peers_check_pos"
      [xrc, xb, x_ta, .field (nP : F), .field (members.length : F), x_param_lvls,
        x_derived, x_lvl0, x_types_root, x_root_ars, x_root_vals] m_brh r_pc m_pc cs_pc ∧
    ObsFn W "KernelModeled::check_aux_members"
      [xrc, xb, x_derived, .field (nP : F), .field (members.length : F), x_param_lvls,
        x_derived, x_lvl0, x_types_root, x_root_ars, x_root_vals] m_pc r_au h' cs_au

/-- Headline Pass-1 + Gate-G2 inversion of `KernelModeled::check_modeled_block_info` from
`Typing.ModeledBlockCallAtLim`. Named `modeled_block_info_obs` to avoid colliding with
`ModeledRecsObs.check_modeled_block_info_obs`. -/
theorem modeled_block_info_obs {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    (hall₀ : ∀ cl, cS₀.allowed cl) (hall₁ : ∀ cl, cS₁.allowed cl)
    (ht₁ : cS₁.t = cS₀.t) (hlim₁ : cS₁.lim = cS₀.lim) (hE₁ : cS₁.E = cS₀.E)
    (htR : cR.t = cS₀.t) (hER : cR.E = cS₀.E)
    (hExt : EnvExt cS₀.env cS₁.env)
    {calls : List (Call F)} {bAddr : _root_.Address} {B : _root_.Address} {b₀ : Bytes.Address}
    {memberNames : List KKey} {lps : List LevelParam} {nP : Nat}
    {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData} {cs : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ M ∈ members, ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP calls members)
    (hlps_mems : ∀ M ∈ members, M.cv.levelParams = lps)
    (hlbd_mems : ∀ M ∈ members, M.cv.type.looseBVarsBounded 0 = true)
    (hfv_mems : ∀ M ∈ members, M.cv.type.hasFvar = false)
    (hfresh_mems : ∀ M ∈ members, cS₀.env.find? M.cv.name = none)
    (hbasis_mems : ∀ M ∈ members, Ix.Kernel.reservedBasisNames.contains M.cv.name = false)
    (hshape_mems : ∀ M ∈ members, M.cv.name.isProjFnShape = false)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hlbd_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.type.looseBVarsBounded 0 = true)
    (hfv_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.type.hasFvar = false)
    (hfresh_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, cS₁.env.find? c.1.name = none)
    (hbasis_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, Ix.Kernel.reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.name.isProjFnShape = false)
    (hproj₀ : ∀ sn i entry, cS₀.env.findProj? sn i = some entry → memberNames.contains sn = false)
    (hproj₁ : ∀ sn i entry, cS₁.env.findProj? sn i = some entry → memberNames.contains sn = false)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hlf₀ : ScopedLoadFacts cS₀)
    (hef₁ : CoreEnvFacts cS₁.toCtx) (hlf₁ : ScopedLoadFacts cS₁)
    (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood_calls : Good cS₀.toCtx calls)
    (hscope_calls : RawRecordCoverage cR calls)
    (hcall : Typing.ModeledBlockCallAtLim calls bAddr cS₀.t B cS₀.lim cs)
    (hblock_len : ∀ bytes cb ms,
      Hashed cs bytes → IxVM.V05.blake3 bytes = B →
      IxVM.V05.Ixon.deConstantExact bytes = .ok cb → cb.info = .muts ms → ms.size = members.length) :
    ∃ (h h' : Heap F) (xrc xb : SourceValue F)
        (cb : Ixon.Constant) (msB : Array Ixon.MutConst) (ind₀ : Ixon.Inductive)
        (as_t : List Bytes.Address) (resSort : KLevel) (off : Nat)
        (isortss : List (List KLevel)) (sortsss : List (List (List KLevel))),
      ModeledBlockInfoOut cS₀.env cS₁.env cS₀.t B memberNames lps nP members
        cS₀.κ cS₀.lim xrc xb h h' cs
        cb msB ind₀ as_t resSort off isortss sortsss := by
  obtain ⟨h, h', xrc, xb, x_ta, x_np, x_bnl, x_uo, hrc, ⟨bB, hbB, hixB⟩, ev, _, hsub⟩ := hcall
  have hb_eq : bB = b₀ := Claim.ixAddr_injective (hixB.trans hb₀.symm)
  rcases hb_eq.symm with rfl
  have hgood : Good cS₀.toCtx cs := hgood_calls.sub hsub
  have hscope : RawRecordCoverage cR cs := hscope_calls.sub hsub
  cases Obs.«KernelModeled::check_modeled_block_info».obs ev with
  | run v_adv m_rc cs_rc m_ld cs_ld _ _ _ _ x_members v_nt m_nt cs_nt v_ic m_ic cs_ic
      v_sf m_sf cs_sf v_np m_np cs_np v_ta m_ta cs_ta _ m_nr cs_nr x_t0 _
      m_ci p_ci cs_ci x_nl0 x_ty0 x_np0 x_ni0 _ _ _ _ v_lvl0 m_lvl0 cs_lvl0
      v_sum m_op v_uo m_uo cs_uo m_pt cs_pt m_ms _ x_ptypes _ m_pa cs_pa
      v_derived m_nw cs_nw v_orig m_bo cs_bo v_pl m_pl cs_pl m_brh cs_brh m_n1 m_n2
      x_types_root x_root_ars x_root_vals v_nmems m_lenta cs_lenta v_pc m_pc cs_pc
      v_au m_au cs_au
      ev_rc ev_ld ev_len ev_ic heq_ic ev_sf hv_sf ev_np ev_bra ev_nr ld_ta
      ev_ci ld_ci heq_np0 op_sum hm_op ev_gsl ev_lnz hm_ms ev_pt ev_pa
      ev_bo ev_nw ev_pl hm_n1 hm_n2 ev_brh ev_lenta ev_pc ev_au hr hh' hc =>
    subst hh'
    injection hr with hlist
    injection hlist with hta_eq hlist; injection hlist with hnp_eq hlist
    injection hlist with hbnl_eq hlist; injection hlist with huo_eq _
    subst hta_eq hnp_eq hbnl_eq huo_eq hv_sf
    -- 1. role_ctx_without_axioms
    obtain ⟨hv_adv, hm_rc, _, hrc_adv, hadv⟩ := role_ctx_without_axioms_lim_spec hrc ev_rc
    rcases hv_adv with rfl
    rcases hm_rc.symm with rfl
    -- 2. load_verified_constant -> Muts msB
    obtain ⟨_, bytes, cb, _, hh_ld, haddr_ld, hex_ld, _, _, _, _, _, _, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded hbB ev_ld
    obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, _, _, _, _⟩ := cRep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _, _, _, _⟩
    subst infoVal
    obtain ⟨msB, hcb_muts, hms_rep⟩ := Ingress.repConstantInfo_muts_inv hinfo
    have hms_size_eq : msB.size = members.length :=
      hblock_len ⟨bytes.toArray⟩ cb msB (Core.hashed_mono (fun cl hcl => by simp [hc, hcl]) hh_ld)
        (by rw [haddr_ld]; exact hb₀) hex_ld hcb_muts
    -- 3. length + muts_indc_count + muts_all_safe + block_nparams
    have evlen' : ObsFn W (Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [x_members] m_ld v_nt m_nt cs_nt := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]; exact ev_len
    have hrep' : RepList (Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst m_ld msB.toList x_members := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]; exact hms_rep
    obtain ⟨hnt_v, hm_nt⟩ := Lib.Lists.length_spec evlen' hrep'
    rcases hm_nt.symm with rfl
    have hmem_rep : Core.Specs.Callees.MembersRep m_ld msB.toList x_members :=
      membersRep_of_repMutConst_mb hms_rep
    obtain ⟨hic_v, hm_ic⟩ := Core.ModeledAux.muts_indc_count_spec hmem_rep ev_ic
    rcases hm_ic.symm with rfl
    obtain ⟨hm_sf, hall_safe⟩ := muts_all_safe_one_spec hms_rep ev_sf
    rcases hm_sf.symm with rfl
    obtain ⟨hm_np, np_blk, hnp_blk_lt, hv_np, hms_ne, hall_np⟩ := block_nparams_spec hms_rep ev_np
    rcases hm_np.symm with rfl
    have hall_indc_safe : ∀ m ∈ msB.toList,
        ∃ ind, m = .indc ind ∧ ind.isUnsafe = false ∧ ind.params.toNat = np_blk := by
      intro m hm
      obtain ⟨ind, rfl, hsaf⟩ := hall_safe m hm
      obtain ⟨ind', hind', hpeq⟩ := hall_np (.indc ind) hm
      injection hind' with hind_eq; subst hind_eq
      exact ⟨ind, rfl, hsaf, hpeq⟩
    have hms0_ex : ∃ ind₀, msB[0]? = some (.indc ind₀) := by
      have hpos : 0 < msB.size := by simpa using hms_ne
      obtain ⟨ind₀, hind₀, _, _⟩ := hall_indc_safe (msB[0]'hpos)
        (Array.mem_toList_iff.mpr (Array.getElem_mem hpos))
      exact ⟨ind₀, by rw [Array.getElem?_eq_getElem hpos, hind₀]⟩
    obtain ⟨ind₀, hms0⟩ := hms0_ex
    -- 4. build_recur_addrs + assert_no_type_role
    have e_ld := ev_ld.heap_extends
    have hbB_ld := Bytes.repAddressRef_heapMono₂ addrTy e_ld hbB
    obtain ⟨e_bra, as_t, has_t, hmap⟩ := Ingress.build_recur_addrs_spec hmem_rep hbB_ld ev_bra
    have hlen_t : as_t.length = msB.size := by
      have := congrArg List.length hmap; simpa using this
    have has_t_iprj : ∀ i a, as_t[i]? = some a → ixAddr a = iprjAddr B i := by
      intro i a hi
      have hi_lt : i < msB.size := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      obtain ⟨ind, hind, _, _⟩ := hall_indc_safe (msB[i]'hi_lt)
        (Array.mem_toList_iff.mpr (Array.getElem_mem hi_lt))
      have hm_i := congrArg (fun l => l[i]?) hmap
      simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_mapIdx] at hm_i
      have htl : msB.toList[i]? = some (.indc ind) := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hi_lt, hind]
      rw [htl] at hm_i
      simp only [Option.map_some, Option.some.injEq] at hm_i
      rw [hm_i, hb₀]; rfl
    obtain ⟨hm_nr, hno_roles⟩ := assert_no_type_role_spec (hrc.mono (e_ld.trans e_bra)) has_t ev_nr
    rcases hm_nr.symm with rfl
    have hmembers_no_role : ∀ i < msB.size, ∀ ro : Ix.Kernel.Role,
        cS₀.t.addressOf? ro ≠ some (iprjAddr B i) := by
      intro i hi ro
      have hi_t : i < as_t.length := by omega
      have hget : as_t[i]? = some (as_t[i]'hi_t) := List.getElem?_eq_getElem hi_t
      rw [← has_t_iprj i _ hget]
      exact hno_roles _ (List.getElem_mem hi_t) ro
    -- 5. Member 0 get_ci + get_result_sort_level + level_is_not_zero
    obtain ⟨t0, trest, ht0_cons, rt0, _⟩ := RepList.cons_of_load has_t ld_ta
    have h0_lt : 0 < members.length := by
      have := congrArg List.length ht0_cons; simp at this; omega
    obtain ⟨M₀, hM₀_get, hvs_M₀, _, hload_M₀⟩ := hmload 0 h0_lt
    have hM₀_mem : M₀ ∈ members := List.mem_of_getElem? hM₀_get
    have ht0_iprj : ixAddr t0 = iprjAddr (ixAddr b₀) 0 := by
      rw [hb₀]; exact has_t_iprj 0 t0 (by rw [ht0_cons]; rfl)
    obtain ⟨nl0', ty0', np0', ni0', nctors0', mblk0', b0', ld_ci', _, _, hraw_M₀,
        hv₀_M₀, _, hnp0_M₀, hni0_M₀, _⟩ :=
      hload_M₀ x_t0 p_ci t0 m_ta m_ci cs_ci (fun cl hcl => hsub cl (by simp [hc, hcl]))
        rt0 ht0_iprj ev_ci
    rw [ld_ci'] at ld_ci
    injection ld_ci with hval; injection hval with _ _ h1
    injection h1 with hnl0_eq h1; injection h1 with hty0_eq h1
    injection h1 with hnp0_eq h1; injection h1 with hni0_eq _
    rcases hnl0_eq.symm with rfl
    rcases hty0_eq.symm with rfl
    rcases hnp0_eq.symm with rfl
    rcases hni0_eq.symm with rfl
    have hnp_blk_eq : np_blk = nP := by
      have hfeq : (.field (np_blk : F) : SourceValue F) = .field (nP : F) := by
        rw [← hv_np, ← heq_np0, hnp0_M₀]
      exact nat_eq_of_field_eq_bounded (by omega) (by omega) hfeq
    rcases hnp_blk_eq.symm with rfl
    subst hv_np
    have hlps_M₀ : M₀.cvA.levelParams = List.range lps.length := by
      rw [hvs_M₀.2.1, hlps_mems M₀ hM₀_mem]; exact hlps
    have hnl0_val : x_bnl = .field (lps.length : F) := by
      rw [hv₀_M₀.1, hlps_M₀, List.length_range]
    subst hnl0_val
    have e_ci := ev_ci.heap_extends
    have e_op : Heap.Extends m_ci m_op := by rw [hm_op]; exact Heap.Extends.snoc _ _
    have e_gsl := ev_gsl.heap_extends
    have e_lnz := ev_lnz.heap_extends
    have e_ms : Heap.Extends m_uo m_ms := by rw [hm_ms]; exact Heap.Extends.snoc _ _
    have e_pt := ev_pt.heap_extends
    have e_pa := ev_pa.heap_extends
    have e_bo := ev_bo.heap_extends
    have e_nw := ev_nw.heap_extends
    have e_pl := ev_pl.heap_extends
    have e_n1 : Heap.Extends m_pl m_n1 := by rw [hm_n1]; exact Heap.Extends.snoc _ _
    have e_n2 : Heap.Extends m_n1 m_n2 := by rw [hm_n2]; exact Heap.Extends.snoc _ _
    have e_brh := ev_brh.heap_extends
    have e_pc := ev_pc.heap_extends
    have e_au := ev_au.heap_extends
    have e_to_op := e_ld.trans (e_bra.trans (e_ci.trans e_op))
    have e_to_lvl0 := e_to_op.trans e_gsl
    have e_to_ms := e_to_lvl0.trans (e_lnz.trans e_ms)
    have e_to_pt := e_to_ms.trans e_pt
    have e_to_pa := e_to_pt.trans e_pa
    have e_to_bo := e_to_pa.trans e_bo
    have e_to_nw := e_to_bo.trans e_nw
    have hpl_rep : RepKLevelList m_pl (lps.map .param) v_pl := by
      have hnl_val : ZMod.val (lps.length : F) = lps.length :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : lps.length < 9223372036854775808) (by decide))
      have h0 := build_param_lvls_range_spec (nl := (lps.length : F)) (by omega) ev_pl
      rw [hnl_val] at h0
      have hlps_map : (List.range lps.length).map Level.param = lps.map Level.param := by rw [← hlps]
      rwa [hlps_map] at h0
    have evlen_ta' : ObsFn W (Instance.mk "Lists::length" [.ptr (.array .field 32)]).symbol
        [x_ta] m_brh v_nmems m_lenta cs_lenta := by
      rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact ev_lenta
    have hta_brh : RepList (Instance.mk "Lists::Node" [.ptr (.array .field 32)]).symbol
        (Bytes.RepAddressRef addrTy) m_brh as_t x_ta := by
      rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]
      exact repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (e_ci.trans (e_op.trans (e_gsl.trans (e_lnz.trans (e_ms.trans
          (e_pt.trans (e_pa.trans (e_bo.trans (e_nw.trans
            (e_pl.trans (e_n1.trans (e_n2.trans e_brh)))))))))))) has_t
    obtain ⟨hv_nmems, hm_lenta⟩ := Lib.Lists.length_spec evlen_ta' hta_brh
    subst hv_nmems hm_lenta
    rw [hlen_t, hms_size_eq] at ev_pc ev_au
    have hM₀_nIdx_lt : M₀.nIdx < 72057594037927936 := hnIdx_lt M₀ hM₀_mem
    rw [hnp0_M₀, hni0_M₀] at op_sum
    rw [evalBinOp_add_nat nP M₀.nIdx op_sum] at ev_gsl
    have hty_nil_op : TypesRep cS₀.κ (fun _ => default) m_op 0
        (.ptr (.enum kexprListEnum) m_ci.length) := by
      rw [hm_op]; exact typesRep_alloc_nil cS₀.κ (fun _ => default) m_ci
    have hty0_exact_cS₀ : TmExact cS₀.κ 0 (fun _ => default) m_ci 0 M₀.cvA.type x_ty0 := by
      have h0 := hv₀_M₀.2.2.2 0 (fun _ => default)
      rwa [hlps_M₀, posOf_range] at h0
    have hcg₀_gsl : CoreGood cS₀ cs_lvl0 :=
      CoreGood.ofRaw (hgood.sub (fun cl hcl => by simp [hc, hcl])) (fun cl _ => hall₀ cl)
    obtain ⟨resSort, hres_rep, _⟩ :=
      get_result_sort_level_staged_bounded_spec (c := cS₀) (nP + M₀.nIdx) (by omega)
        (hadv.mono e_to_op) hty_nil_op (ghostScoped_zero _) hef₀ hlf₀ hcg₀_gsl
        (hty0_exact_cS₀.mono e_op).toTm ev_gsl
    obtain ⟨hr_lnz, hm_uo⟩ := Levels.levelIsNotZero_step ev_lnz v_lvl0 rfl resSort hres_rep
    subst hm_uo
    let off : Nat := if resSort.isNeverZero then 1 else 0
    have hoff_le : off ≤ 1 := by dsimp only [off]; split <;> omega
    have hoff_iff : off = 1 ↔ ∀ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0 := by
      dsimp only [off]
      rw [← isNeverZero_iff_eval_ne_zero resSort]
      cases resSort.isNeverZero <;> simp
    -- 6. peers_agree_shapes -> ModeledMemberShapeOut for every member
    obtain ⟨isortss, sortsss, hi_len, hs_len, hp_out⟩ :=
      peers_agree_shapes_go hall₀ hall₁ ht₁ hlim₁ hE₁ htR hER hExt hb₀ hmem_len hlps hlps_lt
        hnP_lt hnIdx_lt hnCtors_lt hnF_lt hmload hlps_mems hlbd_mems hfv_mems hfresh_mems
        hbasis_mems hshape_mems hlps_ctors hlbd_ctors hfv_ctors hfresh_ctors hbasis_ctors
        hshape_ctors hproj₀ hproj₁ hef₀ hlf₀ hef₁ hlf₁ hraw hpeer
        as_t 0 (by omega)
        (fun t_idx a ha => by simpa [Nat.zero_add] using has_t_iprj t_idx a ha)
        (fun cl hcl => hsub cl (by simp [hc, hcl]))
        (hgood.sub (fun cl hcl => by simp [hc, hcl]))
        (hscope.sub (fun cl hcl => by simp [hc, hcl]))
        (hrc.mono e_to_pt) (hadv.mono e_to_pt)
        (Bytes.repAddressRef_heapMono₂ addrTy e_to_pt hbB)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          (e_ci.trans (e_op.trans (e_gsl.trans (e_lnz.trans (e_ms.trans e_pt))))) has_t)
        (repKLevel_heapMono₂ (e_lnz.trans (e_ms.trans e_pt)) hres_rep)
        (hty0_exact_cS₀.mono (e_op.trans (e_gsl.trans (e_lnz.trans (e_ms.trans e_pt))))).toTm
        ev_pa
    -- 7. peel_n_foralls_with_types on x_ty0 using HasLeadingForallCells from member 0's Pass 1
    obtain ⟨M₀', _, _, _, hM₀'_get, _, _, _, hM₀_out⟩ := hp_out 0 (by omega)
    rw [Nat.zero_add, hM₀_get] at hM₀'_get
    injection hM₀'_get with hM₀_eq; subst hM₀_eq
    obtain ⟨rbs₀, rbody₀, hstR₀, _⟩ := hM₀_out.former_raw_has_params
    have hraw_M₀_ci : RawTmExact (keyOf cS₀.t) 0 (fun _ => default) m_ci 0 M₀.rawType M₀.cvA.type x_ty0 := by
      have h0 := hraw_M₀ 0 (fun _ => default)
      rwa [hlps_M₀, posOf_range] at h0
    have hhlf₀ : HasLeadingForallCells nP m_ms x_ty0 :=
      (HasLeadingForallCells.of_rawTmExact_stripPis nP hraw_M₀_ci hstR₀).mono
        (e_op.trans (e_gsl.trans (e_lnz.trans e_ms)))
    have hty_nil_ms : TypesRep cS₀.κ (fun _ => default) m_ms 0
        (.ptr (.enum kexprListEnum) m_uo.length) := by
      rw [hm_ms]; exact typesRep_alloc_nil cS₀.κ (fun _ => default) m_uo
    obtain ⟨fvsP, rest₀, ΓP, pbody₀, ptypes₀, htup_pt, hopP₀, _, hΓP, _, hptypes_rep, hscP⟩ :=
      peel_n_foralls_with_types_spec (κ := cS₀.κ) nP hnP_lt hhlf₀
        (hty0_exact_cS₀.mono (e_op.trans (e_gsl.trans (e_lnz.trans e_ms)))).toTm
        hty_nil_ms (ghostScoped_zero _) ev_pt
    injection htup_pt with hl_pt
    injection hl_pt with _ hl_pt; injection hl_pt with hpt_eq _; rcases hpt_eq with rfl
    rw [Nat.zero_add] at hptypes_rep hscP
    -- Assemble ModeledBlockInfoOut
    refine ⟨h, h', v_adv, xb, cb, msB, ind₀, as_t, resSort, off, isortss, sortsss,
      ⟨hall_indc_safe, hms0, hms_size_eq, hlen_t, has_t_iprj, hmembers_no_role,
        hoff_le, hoff_iff, by omega, by omega, fun mIdx hmIdx => ?_, ?_⟩⟩
    · obtain ⟨M', T', is', ss', hM', hT', his', hss', hout'⟩ := hp_out mIdx (by omega)
      rw [Nat.zero_add] at hM' hT' hout'
      exact ⟨M₀, M', T', is', ss', hM₀_get, hM', hT', his', hss', hout'⟩
    · refine ⟨x_ta, v_lvl0, x_ptypes, v_orig, v_derived, v_pl, x_types_root, x_root_ars, x_root_vals,
        m_pt, m_pa, m_bo, m_nw, m_pl, m_n1, m_n2, m_lenta, m_pc,
        cs_bo, cs_nw, cs_brh, cs_pc, cs_au, fvsP, rest₀, ΓP, M₀, v_pc, v_au,
        hM₀_get, e_to_pt, e_pa, e_bo, e_nw, e_pl, e_n1, e_n2, e_brh, e_pc, e_au,
        (fun cl hcl => by simp [hc, hcl]),
        (fun cl hcl => by simp [hc, hcl]),
        (fun cl hcl => by simp [hc, hcl]),
        (fun cl hcl => by simp [hc, hcl]),
        (fun cl hcl => by simp [hc, hcl]),
        hadv.mono e_to_nw,
        ⟨b₀, hb₀, Bytes.repAddressRef_heapMono₂ addrTy e_to_pa hbB⟩,
        repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          (e_ci.trans (e_op.trans (e_gsl.trans (e_lnz.trans (e_ms.trans
            (e_pt.trans (e_pa.trans (e_bo.trans e_nw)))))))) has_t,
        repKLevel_heapMono₂ (e_lnz.trans (e_ms.trans (e_pt.trans (e_pa.trans (e_bo.trans e_nw))))) hres_rep,
        hpl_rep, hm_n1, hm_n2,
        hopP₀,
        (fun j hj => by simpa [Nat.zero_add] using hΓP j hj),
        hptypes_rep.mono (e_pa.trans (e_bo.trans e_nw)),
        hscP, ev_bo, ev_nw, ev_brh, ev_pc, ev_au⟩

end IxVM.Refinement.Decl
