module

public import IxCK.Kernel.Verify.Cached.KnotCongr
public import IxCK.Kernel.Verify.Cached.OpsC
public import IxCK.Kernel.Verify.Cached.GuardsC
import IxCK.Kernel.Verify.InstList
import IxCK.Kernel.Verify.AbstractRange

public section

/-!
# Closed-extension invariance of `coreKnotI`: definitions and foundation

Defines the closed-extension relation `ClosedExt fe₁ fe₂` between indexed
environments `fe₁` and `fe₂`, the cache closure invariant `StateClosed fe s`,
and the per-fuel induction hypothesis `KnotExtAt mode fe₁ fe₂ F` for
closed-extension invariance of `Ix.Kernel.Cached.coreKnotI`.

Also provides:
* `constsResolveFP` structural, monotonicity, spine, substitution, abstraction,
  level-instantiation, literal-constructor, and projection-table preservation
  lemmas;
* `ClosedExt` agreement lemmas for all `FEnv` / `StateC` / `PropRead` / `CoreC`
  environment guards;
* `StateClosed` preservation and invariance lemmas for every cache-updating
  helper in `IxCK/Kernel/Cached/StateC.lean` and the memo wrappers in
  `IxCK/Kernel/Cached/CoreC.lean`;
* `KnotExtAt.zero` (fuel 0 base case) and `ensureSortI_ext`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## `constsResolveFP` structural, monotonicity, and `ExprOpsC` lemmas -/

section ConstsResolveFP

variable {fe fe₁ fe₂ : FEnv md}

@[simp] theorem constsResolveFP_bvar (i : Nat) :
    constsResolveFP fe (.bvar i) = true := rfl

@[simp] theorem constsResolveFP_sort (u : Level) :
    constsResolveFP fe (.sort u) = true := rfl

@[simp] theorem constsResolveFP_const (n : Key md) (us : List Level) :
    constsResolveFP fe (.const n us) = (fe.find? n).isSome := rfl

@[simp] theorem constsResolveFP_fvar (idx : Nat) (ty : Expr md) :
    constsResolveFP fe (.fvar idx ty) = constsResolveFP fe ty := rfl

@[simp] theorem constsResolveFP_app (f a : Expr md) :
    constsResolveFP fe (.app f a) = (constsResolveFP fe f && constsResolveFP fe a) := rfl

@[simp] theorem constsResolveFP_lam (ty body : Expr md) (m : BinderMeta) :
    constsResolveFP fe (.lam ty body m) = (constsResolveFP fe ty && constsResolveFP fe body) := rfl

@[simp] theorem constsResolveFP_forallE (ty body : Expr md) (m : BinderMeta) :
    constsResolveFP fe (.forallE ty body m) =
      (constsResolveFP fe ty && constsResolveFP fe body) := rfl

@[simp] theorem constsResolveFP_letE (ty val body : Expr md) (l : LetMeta) :
    constsResolveFP fe (.letE ty val body l) =
      (constsResolveFP fe ty && constsResolveFP fe val && constsResolveFP fe body) := rfl

@[simp] theorem constsResolveFP_proj (sn : Key md) (i : Nat) (sub : Expr md) :
    constsResolveFP fe (.proj sn i sub) =
      ((fe.find? sn).isSome && constsResolveFP fe sub) := rfl

theorem constsResolveFP_mkApp {f a : Expr md}
    (hf : constsResolveFP fe f = true) (ha : constsResolveFP fe a = true) :
    constsResolveFP fe (Expr.mkApp f a) = true := by
  simp [Expr.mkApp_eq, hf, ha]

theorem constsResolveFP_mkLam {ty body : Expr md} {m : BinderMeta}
    (ht : constsResolveFP fe ty = true) (hb : constsResolveFP fe body = true) :
    constsResolveFP fe (Expr.mkLam ty body m) = true := by
  simp [Expr.mkLam_eq, ht, hb]

theorem constsResolveFP_mkForallE {ty body : Expr md} {m : BinderMeta}
    (ht : constsResolveFP fe ty = true) (hb : constsResolveFP fe body = true) :
    constsResolveFP fe (Expr.mkForallE ty body m) = true := by
  simp [Expr.mkForallE_eq, ht, hb]

theorem constsResolveFP_mkLetE {ty val body : Expr md} {l : LetMeta}
    (ht : constsResolveFP fe ty = true) (hv : constsResolveFP fe val = true)
    (hb : constsResolveFP fe body = true) :
    constsResolveFP fe (Expr.mkLetE ty val body l) = true := by
  simp [Expr.mkLetE_eq, ht, hv, hb]

theorem constsResolveFP_mkProj {sn : Key md} {i : Nat} {sub : Expr md}
    (hsn : (fe.find? sn).isSome = true) (hs : constsResolveFP fe sub = true) :
    constsResolveFP fe (Expr.mkProj sn i sub) = true := by
  simp [Expr.mkProj_eq, hsn, hs]

private theorem isSome_mono
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {k : Key md} (h : (fe₁.find? k).isSome = true) :
    (fe₂.find? k).isSome = true := by
  cases hf : fe₁.find? k with
  | none => rw [hf] at h; exact nomatch h
  | some ci => rw [hExt k ci hf]; rfl

theorem constsResolveFP_mono
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci) :
    ∀ {e : Expr md}, constsResolveFP fe₁ e = true → constsResolveFP fe₂ e = true := by
  intro e
  induction e with
  | bvar _ | sort _ => intro _; rfl
  | lit l =>
    cases l with
    | natVal _ =>
      intro h
      simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
      exact ⟨⟨isSome_mono hExt h.1.1, isSome_mono hExt h.1.2⟩, isSome_mono hExt h.2⟩
    | strVal _ =>
      intro h
      simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨isSome_mono hExt h.1.1.1.1.1.1.1.1.1,
        isSome_mono hExt h.1.1.1.1.1.1.1.1.2⟩,
        isSome_mono hExt h.1.1.1.1.1.1.1.2⟩,
        isSome_mono hExt h.1.1.1.1.1.1.2⟩,
        isSome_mono hExt h.1.1.1.1.1.2⟩,
        isSome_mono hExt h.1.1.1.1.2⟩,
        isSome_mono hExt h.1.1.1.2⟩,
        isSome_mono hExt h.1.1.2⟩,
        isSome_mono hExt h.1.2⟩,
        isSome_mono hExt h.2⟩
  | const nm _ => intro h; exact isSome_mono hExt h
  | fvar _ ty ih => intro h; exact ih h
  | app f a ihf iha =>
    intro h
    simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty body _ iht ihb =>
    intro h
    simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty body _ iht ihb =>
    intro h
    simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro h
    simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj sn _ sub ih =>
    intro h
    simp only [constsResolveFP, Bool.and_eq_true] at h ⊢
    exact ⟨isSome_mono hExt h.1, ih h.2⟩

theorem constsResolveFP_getAppFn {e : Expr md}
    (h : constsResolveFP fe e = true) :
    constsResolveFP fe (Expr.getAppFn e) = true := by
  induction e with
  | app f a ihf _ =>
    simp only [constsResolveFP_app, Bool.and_eq_true] at h
    exact ihf h.1
  | _ => exact h

theorem constsResolveFP_getAppArgs {e : Expr md}
    (h : constsResolveFP fe e = true) :
    ∀ a ∈ Expr.getAppArgs e, constsResolveFP fe a = true := by
  induction e with
  | app f a ihf _ =>
    simp only [constsResolveFP_app, Bool.and_eq_true] at h
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxf | rfl
    · exact ihf h.1 x hxf
    · exact h.2
  | _ => intro _ hx; exact nomatch hx

theorem constsResolveFP_getAppArgsC {e : Expr md}
    (h : constsResolveFP fe e = true) :
    ∀ a ∈ Expr.getAppArgsC e, constsResolveFP fe a = true := by
  rw [Expr.getAppArgsC_spec]
  exact constsResolveFP_getAppArgs h

theorem constsResolveFP_getAppArgsArr_mem {e : Expr md}
    (h : constsResolveFP fe e = true) :
    ∀ a ∈ (Expr.getAppArgsArr e).toList, constsResolveFP fe a = true := by
  rw [Expr.getAppArgsArr_toList]
  exact constsResolveFP_getAppArgs h

theorem constsResolveFP_getAppArgsArr {e : Expr md}
    (h : constsResolveFP fe e = true) (i : Nat) (hi : i < (Expr.getAppArgsArr e).size) :
    constsResolveFP fe (Expr.getAppArgsArr e)[i] = true :=
  constsResolveFP_getAppArgsArr_mem h _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

theorem constsResolveFP_mkAppN {f : Expr md} {args : List (Expr md)}
    (hf : constsResolveFP fe f = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe a = true) :
    constsResolveFP fe (Expr.mkAppN f args) = true := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih
      (by simp only [constsResolveFP_app, Bool.and_eq_true]; exact ⟨hf, hargs a List.mem_cons_self⟩)
      (fun x hx => hargs x (List.mem_cons_of_mem a hx))

theorem constsResolveFP_extract {args : Array (Expr md)}
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe a = true) (i j : Nat) :
    ∀ a ∈ (args.extract i j).toList, constsResolveFP fe a = true := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  simp only [Array.getElem_toList, Array.getElem_extract]
  exact hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))

theorem constsResolveFP_mkAppRange {f : Expr md} {args : Array (Expr md)} {i j : Nat}
    (hf : constsResolveFP fe f = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe a = true) :
    constsResolveFP fe (Expr.mkAppRange f args i j) = true := by
  rw [Expr.mkAppRange_eq]
  exact constsResolveFP_mkAppN hf (constsResolveFP_extract hargs i j)

theorem constsResolveFP_reApplySpine {v e : Expr md}
    (hv : constsResolveFP fe v = true) (he : constsResolveFP fe e = true) :
    constsResolveFP fe (Expr.reApplySpine v e) = true := by
  rw [Expr.reApplySpine_eq]
  exact constsResolveFP_mkAppN hv (constsResolveFP_getAppArgs he)

theorem constsResolveFP_piResult {e : Expr md} (h : constsResolveFP fe e = true) :
    constsResolveFP fe e.piResult = true := by
  induction e with
  | forallE _ body _ _ ihb =>
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    exact ihb h.2
  | _ => exact h

theorem constsResolveFP_natPred? {e x : Expr md}
    (he : constsResolveFP fe e = true) (hp : e.natPred? = some x) :
    constsResolveFP fe x = true := by
  cases e with
  | lit l =>
    cases l with
    | natVal n =>
      cases n with
      | zero => exact nomatch hp
      | succ k =>
        obtain rfl := Option.some.inj hp
        exact he
    | strVal _ => exact nomatch hp
  | app f a =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold Expr.natPred? at hp
        dsimp only at hp
        split at hp
        · obtain rfl := Option.some.inj hp
          exact (Bool.and_eq_true _ _ |>.mp he).2
        · exact nomatch hp
      | cons _ _ => exact nomatch hp
    | _ => exact nomatch hp
  | _ => exact nomatch hp

theorem constsResolveFP_liftLooseBVars (amount : Nat) :
    ∀ (c : Nat) {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (Expr.liftLooseBVars amount c e) = true := by
  intro c e
  induction e generalizing c with
  | bvar i =>
    intro _
    unfold Expr.liftLooseBVars
    split <;> rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro h; exact h
  | app f a ihf iha =>
    intro h
    simp only [constsResolveFP_app, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨ihf c h.1, iha c h.2⟩
  | lam ty body _ iht ihb =>
    intro h
    simp only [constsResolveFP_lam, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht c h.1, ihb (c + 1) h.2⟩
  | forallE ty body _ iht ihb =>
    intro h
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht c h.1, ihb (c + 1) h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro h
    simp only [constsResolveFP_letE, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht c h.1.1, ihv c h.1.2⟩, ihb (c + 1) h.2⟩
  | proj sn i sub ih =>
    intro h
    simp only [constsResolveFP_proj, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨h.1, ih c h.2⟩

theorem constsResolveFP_instantiate1 {v : Expr md} (hv : constsResolveFP fe v = true) :
    ∀ {e : Expr md} (d : Nat), constsResolveFP fe e = true →
      constsResolveFP fe (Expr.instantiate1 e v d) = true := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | app f a ihf iha =>
    intro d h
    simp only [constsResolveFP_app, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨ihf d h.1, iha d h.2⟩
  | lam ty body _ iht ihb =>
    intro d h
    simp only [constsResolveFP_lam, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | forallE ty body _ iht ihb =>
    intro d h
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro d h
    simp only [constsResolveFP_letE, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht d h.1.1, ihv d h.1.2⟩, ihb (d + 1) h.2⟩
  | proj sn i sub ih =>
    intro d h
    simp only [constsResolveFP_proj, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨h.1, ih d h.2⟩

theorem constsResolveFP_instantiate1C {e v : Expr md} {d : Nat}
    (he : constsResolveFP fe e = true) (hv : constsResolveFP fe v = true) :
    constsResolveFP fe (Expr.instantiate1C e v d) = true := by
  rw [Expr.instantiate1C_spec]
  exact constsResolveFP_instantiate1 hv d he

theorem constsResolveFP_instantiate1Lift {v : Expr md} (hv : constsResolveFP fe v = true) :
    ∀ {e : Expr md} (d : Nat), constsResolveFP fe e = true →
      constsResolveFP fe (Expr.instantiate1Lift e v d) = true := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    unfold Expr.instantiate1Lift
    split
    · exact constsResolveFP_liftLooseBVars d 0 hv
    · split <;> rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | app f a ihf iha =>
    intro d h
    simp only [constsResolveFP_app, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨ihf d h.1, iha d h.2⟩
  | lam ty body _ iht ihb =>
    intro d h
    simp only [constsResolveFP_lam, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | forallE ty body _ iht ihb =>
    intro d h
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro d h
    simp only [constsResolveFP_letE, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht d h.1.1, ihv d h.1.2⟩, ihb (d + 1) h.2⟩
  | proj sn i sub ih =>
    intro d h
    simp only [constsResolveFP_proj, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨h.1, ih d h.2⟩

theorem constsResolveFP_instantiate1LiftC {e v : Expr md} {d : Nat}
    (he : constsResolveFP fe e = true) (hv : constsResolveFP fe v = true) :
    constsResolveFP fe (Expr.instantiate1LiftC e v d) = true := by
  rw [Expr.instantiate1LiftC_spec]
  exact constsResolveFP_instantiate1Lift hv d he

theorem constsResolveFP_instantiateList {vs : List (Expr md)} {e : Expr md} {d : Nat}
    (he : constsResolveFP fe e = true)
    (hvs : ∀ v ∈ vs, constsResolveFP fe v = true) :
    constsResolveFP fe (Expr.instantiateList e vs d) = true := by
  induction vs generalizing d with
  | nil => rw [Expr.instantiateList_nil]; exact he
  | cons v vs ih =>
    rw [Expr.instantiateList_cons]
    exact constsResolveFP_instantiate1 (hvs v List.mem_cons_self) d
      (ih fun x hx => hvs x (List.mem_cons_of_mem v hx))

theorem constsResolveFP_instantiateListC {e : Expr md} {vs : List (Expr md)} {d : Nat}
    (he : constsResolveFP fe e = true) (hvs : ∀ v ∈ vs, constsResolveFP fe v = true) :
    constsResolveFP fe (Expr.instantiateListC e vs d) = true := by
  rw [Expr.instantiateListC_spec]
  exact constsResolveFP_instantiateList he hvs

theorem constsResolveFP_instantiateRevRange {e : Expr md} {vs : Array (Expr md)} {s n d : Nat}
    (he : constsResolveFP fe e = true)
    (hvs : ∀ v ∈ vs.toList, constsResolveFP fe v = true) :
    constsResolveFP fe (Expr.instantiateRevRange e vs s n d) = true := by
  rw [Expr.instantiateRevRange_spec]
  refine constsResolveFP_instantiateList he fun v hv => ?_
  exact constsResolveFP_extract hvs s n v (List.mem_reverse.mp hv)

theorem constsResolveFP_instantiateRev {e : Expr md} {vs : Array (Expr md)} {d : Nat}
    (he : constsResolveFP fe e = true)
    (hvs : ∀ v ∈ vs.toList, constsResolveFP fe v = true) :
    constsResolveFP fe (Expr.instantiateRev e vs d) = true := by
  rw [Expr.instantiateRev_spec]
  exact constsResolveFP_instantiateList he fun v hv => hvs v (List.mem_reverse.mp hv)

theorem constsResolveFP_abstract1 (d : Nat) :
    ∀ {e : Expr md} (k : Nat), constsResolveFP fe e = true →
      constsResolveFP fe (Expr.abstract1 e d k) = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | fvar idx ty _ =>
    intro k h
    unfold Expr.abstract1
    split
    · rfl
    · exact h
  | app f a ihf iha =>
    intro k h
    simp only [constsResolveFP_app, Bool.and_eq_true] at h
    simp only [Expr.abstract1, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam ty body _ iht ihb =>
    intro k h
    simp only [constsResolveFP_lam, Bool.and_eq_true] at h
    simp only [Expr.abstract1, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE ty body _ iht ihb =>
    intro k h
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    simp only [Expr.abstract1, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro k h
    simp only [constsResolveFP_letE, Bool.and_eq_true] at h
    simp only [Expr.abstract1, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj sn i sub ih =>
    intro k h
    simp only [constsResolveFP_proj, Bool.and_eq_true] at h
    simp only [Expr.abstract1, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨h.1, ih k h.2⟩

theorem constsResolveFP_abstract1C {e : Expr md} {d k : Nat}
    (he : constsResolveFP fe e = true) :
    constsResolveFP fe (Expr.abstract1C e d k) = true := by
  rw [Expr.abstract1C_spec]
  exact constsResolveFP_abstract1 d k he

theorem constsResolveFP_abstractRange (d : Nat) :
    ∀ (k : Nat) {e : Expr md} (c : Nat), constsResolveFP fe e = true →
      constsResolveFP fe (Expr.abstractRange e d k c) = true
  | 0, e, c, he => by rw [abstractRange_zero]; exact he
  | k + 1, e, c, he => by
    rw [abstractRange_succ]
    exact constsResolveFP_abstractRange d k (c + 1) (constsResolveFP_abstract1 (d + k) c he)

theorem constsResolveFP_abstractRangeC {e : Expr md} {d k c : Nat}
    (he : constsResolveFP fe e = true) :
    constsResolveFP fe (Expr.abstractRangeC e d k c) = true := by
  rw [Expr.abstractRangeC_spec]
  exact constsResolveFP_abstractRange d k c he

theorem constsResolveFP_instantiateLevelParams (ks : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), constsResolveFP fe (e.instantiateLevelParams ks us) = constsResolveFP fe e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ iht => simp only [Expr.instantiateLevelParams, constsResolveFP_fvar, iht]
  | app _ _ ihf iha => simp only [Expr.instantiateLevelParams, constsResolveFP_app, ihf, iha]
  | lam _ _ _ iht ihb => simp only [Expr.instantiateLevelParams, constsResolveFP_lam, iht, ihb]
  | forallE _ _ _ iht ihb =>
    simp only [Expr.instantiateLevelParams, constsResolveFP_forallE, iht, ihb]
  | letE _ _ _ _ iht ihv ihb =>
    simp only [Expr.instantiateLevelParams, constsResolveFP_letE, iht, ihv, ihb]
  | proj _ _ _ ih => simp only [Expr.instantiateLevelParams, constsResolveFP_proj, ih]

theorem constsResolveFP_instLevelParams (ks : List LevelParam) (us : List Level) (e : Expr md) :
    constsResolveFP fe (Expr.instLevelParams ks us e) = constsResolveFP fe e := by
  rw [Expr.instLevelParams_spec]
  exact constsResolveFP_instantiateLevelParams ks us e

theorem constsResolveFP_piResidual_pure {args : List (Expr md)} {e r : Expr md}
    (he : constsResolveFP fe e = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe a = true)
    (hr : Ix.Kernel.piResidual e args = some r) :
    constsResolveFP fe r = true := by
  induction args generalizing e with
  | nil => obtain rfl := Option.some.inj hr; exact he
  | cons a rest ih =>
    cases e with
    | forallE _ body _ =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
      exact ih
        (constsResolveFP_instantiate1 (hargs a List.mem_cons_self) 0 he.2)
        (fun x hx => hargs x (List.mem_cons_of_mem a hx)) hr
    | _ => exact nomatch hr

theorem constsResolveFP_piResidual {e r : Expr md} {args : List (Expr md)}
    (he : constsResolveFP fe e = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe a = true)
    (hr : Expr.piResidual e args = some r) :
    constsResolveFP fe r = true := by
  have hspec := Expr.piResidual_spec (e := e) (args := args)
  rw [hr] at hspec
  cases hp : Ix.Kernel.piResidual e args with
  | none => rw [hp] at hspec; exact hspec.elim
  | some r' =>
    rw [hp] at hspec
    obtain rfl : r = r' := hspec
    exact constsResolveFP_piResidual_pure he hargs hp

theorem constsResolveFP_instSpine {args : List (Expr md)} {t : Nat} {e : Expr md}
    (he : constsResolveFP fe e = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe a = true) :
    constsResolveFP fe (Expr.instSpine args t e) = true := by
  induction args generalizing t e with
  | nil => exact he
  | cons a rest ih =>
    exact ih
      (constsResolveFP_instantiate1 (hargs a List.mem_cons_self) t he)
      (fun x hx => hargs x (List.mem_cons_of_mem a hx))

theorem constsResolveFP_instSpineC {args : List (Expr md)} {t : Nat} {e : Expr md}
    (he : constsResolveFP fe e = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe a = true) :
    constsResolveFP fe (Expr.instSpineC args t e) = true := by
  rw [Expr.instSpineC_spec]
  exact constsResolveFP_instSpine he hargs

/-! ### Literals and projection tables -/

theorem natLitSupportedF_isSome (h : natLitSupportedF fe = true) :
    (fe.find? natName).isSome = true ∧
    (fe.find? natZeroName).isSome = true ∧
    (fe.find? natSuccName).isSome = true := by
  unfold natLitSupportedF at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases hf : fe.find? natName with
    | none => rw [hf] at h1; exact nomatch h1
    | some _ => rfl
  · cases hf : fe.find? natZeroName with
    | none => rw [hf] at h2; exact nomatch h2
    | some _ => rfl
  · cases hf : fe.find? natSuccName with
    | none => rw [hf] at h3; exact nomatch h3
    | some _ => rfl

theorem constsResolveFP_natLit (h : natLitSupportedF fe = true) (n : Nat) :
    constsResolveFP fe (.lit (.natVal n)) = true := by
  obtain ⟨hn, hnz, hns⟩ := natLitSupportedF_isSome h
  simp only [constsResolveFP, Bool.and_eq_true]
  exact ⟨⟨hn, hnz⟩, hns⟩

theorem constsResolveFP_natLitToConstructor (h : natLitSupportedF fe = true) :
    ∀ n : Nat, constsResolveFP fe (natLitToConstructor (md := md) n) = true
  | 0 => (natLitSupportedF_isSome h).2.1
  | k + 1 => by
    obtain ⟨hn, hnz, hns⟩ := natLitSupportedF_isSome h
    simp only [natLitToConstructor, constsResolveFP, Bool.and_eq_true]
    exact ⟨hns, ⟨hn, hnz⟩, hns⟩

theorem strLitSupportedF_isSome (h : strLitSupportedF fe = true) :
    natLitSupportedF fe = true ∧
    (fe.find? stringName).isSome = true ∧
    (fe.find? stringOfListName).isSome = true ∧
    (fe.find? listName).isSome = true ∧
    (fe.find? listNilName).isSome = true ∧
    (fe.find? listConsName).isSome = true ∧
    (fe.find? charName).isSome = true ∧
    (fe.find? charOfNatName).isSome = true := by
  unfold strLitSupportedF at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hf : fe.find? stringName with
    | none => rw [hf] at h2; exact nomatch h2 | some _ => rfl
  · cases hf : fe.find? stringOfListName with
    | none => rw [hf] at h3; exact nomatch h3 | some _ => rfl
  · cases hf : fe.find? listName with
    | none => rw [hf] at h4; exact nomatch h4 | some _ => rfl
  · cases hf : fe.find? listNilName with
    | none => rw [hf] at h5; exact nomatch h5 | some _ => rfl
  · cases hf : fe.find? listConsName with
    | none => rw [hf] at h6; exact nomatch h6 | some _ => rfl
  · cases hf : fe.find? charName with
    | none => rw [hf] at h7; exact nomatch h7 | some _ => rfl
  · cases hf : fe.find? charOfNatName with
    | none => rw [hf] at h8; exact nomatch h8 | some _ => rfl

theorem constsResolveFP_strLit (h : strLitSupportedF fe = true) (s : String) :
    constsResolveFP fe (.lit (.strVal s)) = true := by
  obtain ⟨hnat, hstr, hsol, hlist, hnil, hcons, hchar, hcharOf⟩ := strLitSupportedF_isSome h
  obtain ⟨hn, hnz, hns⟩ := natLitSupportedF_isSome hnat
  simp only [constsResolveFP, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hnz⟩, hns⟩, hstr⟩, hsol⟩, hlist⟩, hnil⟩, hcons⟩, hchar⟩, hcharOf⟩

theorem constsResolveFP_strLitToConstructor (h : strLitSupportedF fe = true) (s : String) :
    constsResolveFP fe (strLitToConstructor (md := md) s) = true := by
  obtain ⟨hnat, _, hsol, _, hnil, hcons, hchar, hcharOf⟩ := strLitSupportedF_isSome h
  obtain ⟨hn, hnz, hns⟩ := natLitSupportedF_isSome hnat
  unfold strLitToConstructor
  simp only [constsResolveFP_app, constsResolveFP_const, Bool.and_eq_true]
  refine ⟨hsol, ?_⟩
  induction s.toList with
  | nil => simp only [List.foldr, constsResolveFP, Bool.and_eq_true]; exact ⟨hnil, hchar⟩
  | cons c cs ih =>
    simp only [List.foldr, constsResolveFP, Bool.and_eq_true]
    exact ⟨⟨⟨hcons, hchar⟩, ⟨hcharOf, ⟨hn, hnz⟩, hns⟩⟩, ih⟩

theorem constsResolveFP_projEntry_typeAtI {entry : ProjEntry md}
    (hbody : constsResolveFP fe entry.body = true)
    {us : List Level} {targs : List (Expr md)} {pe : Expr md}
    (htargs : ∀ a ∈ targs, constsResolveFP fe a = true)
    (hpe : constsResolveFP fe pe = true) :
    constsResolveFP fe (entry.typeAtI us targs pe) = true := by
  rw [ProjEntry.typeAtI_eq]
  unfold ProjEntry.typeAt
  refine constsResolveFP_instantiateList
    (by rw [constsResolveFP_instantiateLevelParams]; exact hbody) ?_
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hrev
  · exact hpe
  · exact htargs v (List.mem_reverse.mp hrev)

theorem NatBinOp.ofKey?_key {c : Key md} {op : NatBinOp}
    (h : NatBinOp.ofKey? c = some op) : c = op.key := by
  cases c with
  | role r =>
    cases r <;> simp [NatBinOp.ofKey?] at h <;> (subst h; rfl)
  | id _ | aux _ _ => exact nomatch h

end ConstsResolveFP

/-! ## Environment closure and closed extensions -/

/-- Every expression and referenced constant/constructor/pin name stored in `ci`
resolves in `fe`.

Note: `.thmInfo` values are intentionally unconstrained because theorems are
opaque to reduction and never read by `coreKnotI` (and Phase A installs
theorems by statement with raw, deferred bodies). -/
def ConstClosed (fe : FEnv md) : ConstantInfo md → Prop
  | .axiomInfo cv => constsResolveFP fe cv.type = true
  | .defnInfo cv val _ => constsResolveFP fe cv.type = true ∧ constsResolveFP fe val = true
  | .thmInfo cv _ => constsResolveFP fe cv.type = true
  | .indInfo cv _ => constsResolveFP fe cv.type = true
  | .ctorInfo cv _ _ => constsResolveFP fe cv.type = true
  | .recInfo cv _ _ rules =>
    constsResolveFP fe cv.type = true ∧
    ∀ rl ∈ rules,
      constsResolveFP fe rl.rhs = true ∧
      (fe.find? rl.ctor).isSome = true ∧
      (∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, constsResolveFP fe p = true)
  | .projInfo tbl =>
    (fe.find? tbl.ctor).isSome = true ∧
    ∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b → constsResolveFP fe b = true

theorem ConstClosed.type {fe : FEnv md} {ci : ConstantInfo md} (h : ConstClosed fe ci) :
    constsResolveFP fe ci.toConstantVal.type = true := by
  cases ci with
  | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ => exact h
  | defnInfo _ _ _ => exact h.1
  | recInfo _ _ _ _ => exact h.1
  | projInfo _ => rfl

theorem ConstClosed.proj_body {fe : FEnv md} {tbl : ProjTable md}
    (h : ConstClosed fe (.projInfo tbl)) (i : Nat) :
    constsResolveFP fe (tbl.entry i).body = true := by
  simp only [ProjTable.entry, Array.getD]
  split
  · next hi =>
    exact h.2 i tbl.bodies[i] (by simp [hi])
  · rfl

/-- An indexed environment `fe` is closed:
* `consts`: every stored constant satisfies `ConstClosed fe ci`;
* `natOps`: every stored accelerated binary `Nat` operation has
  `natLitSupportedF fe = true`, and `.beq`/`.ble` additionally have
  `boolTrueName` and `boolFalseName` resolved;
* `etaSlots`: every singleton η-flagged recursor rule's inductive has its
  projection slots (`towerSlotsAllF` or `recSlotsAllF`) stored in `fe`, so
  `majorToCtorI`'s fabricated `projAppsI` terms resolve in `fe`. -/
structure EnvClosed (fe : FEnv md) : Prop where
  consts : ∀ k ci, fe.find? k = some ci → ConstClosed fe ci
  natOps : ∀ op : NatBinOp, natOpStoredF fe op.key = true →
    natLitSupportedF fe = true ∧
    (op = .beq ∨ op = .ble →
      (fe.find? boolTrueName).isSome = true ∧ (fe.find? boolFalseName).isSome = true)
  etaSlots : ∀ k cv mI rP rl,
    fe.find? k = some (.recInfo cv mI rP [rl]) →
    rl.eta = true →
    ∀ cvj cnP cnF T us cvT caps,
      fe.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T us →
      fe.find? T = some (.indInfo cvT caps) →
      fe.towerSlotsAllF T caps.etaFields = true ∨ fe.recSlotsAllF T caps.etaFields = true

theorem EnvClosed.find?_type {fe : FEnv md} (h : EnvClosed fe) {k : Key md}
    {ci : ConstantInfo md} (hf : fe.find? k = some ci) :
    constsResolveFP fe ci.toConstantVal.type = true :=
  (h.consts k ci hf).type

theorem EnvClosed.findProj?_body {fe : FEnv md} (h : EnvClosed fe) {T : Key md} {i : Nat}
    {entry : ProjEntry md} (hp : fe.findProj? T i = some entry) :
    constsResolveFP fe entry.body = true := by
  unfold FEnv.findProj? at hp
  cases hf : fe.find? (projTableName T) with
  | none => rw [hf] at hp; exact nomatch hp
  | some ci =>
    rw [hf] at hp
    cases ci with
    | projInfo tbl =>
      dsimp only at hp
      split at hp
      · obtain rfl := Option.some.inj hp
        exact (h.consts _ _ hf).proj_body i
      · exact nomatch hp
    | _ => exact nomatch hp

theorem EnvClosed.natBinOp_resultExec {fe : FEnv md} (h : EnvClosed fe) {op : NatBinOp}
    (hst : natOpStoredF fe op.key = true) {a b : Nat} {r : Expr md}
    (hr : op.resultExec a b = some r) :
    constsResolveFP fe r = true := by
  obtain ⟨hnat, hbool⟩ := h.natOps op hst
  cases op with
  | add | sub | mul | div | mod | gcd | land | lor | xor | shiftRight =>
    obtain rfl := Option.some.inj hr
    exact constsResolveFP_natLit hnat _
  | pow | shiftLeft =>
    unfold NatBinOp.resultExec at hr
    dsimp only at hr
    split at hr
    · exact nomatch hr
    · obtain rfl := Option.some.inj hr
      exact constsResolveFP_natLit hnat _
  | beq =>
    obtain rfl := Option.some.inj hr
    obtain ⟨hT, hF⟩ := hbool (Or.inl rfl)
    split <;> simp [hT, hF]
  | ble =>
    obtain rfl := Option.some.inj hr
    obtain ⟨hT, hF⟩ := hbool (Or.inr rfl)
    split <;> simp [hT, hF]

/-- `fe₂` is a closed extension of `fe₁`: every lookup in `fe₁` is preserved in
`fe₂`, `fe₁` is closed (`EnvClosed fe₁`), and none of the derived/capability
lookups reachable from `constsResolveFP fe₁`-closed inputs can flip from `none`
to `some` in `fe₂`. -/
structure ClosedExt (fe₁ fe₂ : FEnv md) : Prop where
  ext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci
  closed₁ : EnvClosed fe₁
  natLit : natLitSupportedF fe₂ = natLitSupportedF fe₁
  strLit : strLitSupportedF fe₂ = strLitSupportedF fe₁
  punitRec : (fe₁.find? punitName).isSome = true →
    fe₂.find? punitRecName = fe₁.find? punitRecName
  projTable : ∀ T, (fe₁.find? T).isSome = true →
    fe₂.find? (projTableName T) = fe₁.find? (projTableName T)
  projFn : ∀ T j, (fe₁.find? T).isSome = true →
    fe₂.find? (projFnName T j) = fe₁.find? (projFnName T j)

section ClosedExtHelpers

variable {fe₁ fe₂ : FEnv md}

theorem ClosedExt.refl {fe : FEnv md} (h : EnvClosed fe) : ClosedExt fe fe where
  ext _ _ hf := hf
  closed₁ := h
  natLit := rfl
  strLit := rfl
  punitRec _ := rfl
  projTable _ _ := rfl
  projFn _ _ _ := rfl

theorem ClosedExt.find?_eq_of_isSome (h : ClosedExt fe₁ fe₂) {k : Key md}
    (hk : (fe₁.find? k).isSome = true) :
    fe₂.find? k = fe₁.find? k := by
  cases hf : fe₁.find? k with
  | none => rw [hf] at hk; exact nomatch hk
  | some ci => exact h.ext k ci hf

theorem ClosedExt.constsResolveFP_mono (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    constsResolveFP fe₂ e = true :=
  Ix.Kernel.Cached.constsResolveFP_mono h.ext he

theorem ClosedExt.constsResolveFP_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    constsResolveFP fe₂ e = constsResolveFP fe₁ e := by
  rw [he, h.constsResolveFP_mono he]

theorem ClosedExt.findProj?_eq (h : ClosedExt fe₁ fe₂) {T : Key md}
    (hT : (fe₁.find? T).isSome = true) (i : Nat) :
    fe₂.findProj? T i = fe₁.findProj? T i := by
  unfold FEnv.findProj?
  rw [h.projTable T hT]

theorem ClosedExt.towerSlotsAllF_eq (h : ClosedExt fe₁ fe₂) {T : Key md}
    (hT : (fe₁.find? T).isSome = true) (nF : Nat) :
    fe₂.towerSlotsAllF T nF = fe₁.towerSlotsAllF T nF := by
  unfold FEnv.towerSlotsAllF
  congr 1
  funext j
  rw [h.findProj?_eq hT j]

theorem ClosedExt.recSlotsAllF_eq (h : ClosedExt fe₁ fe₂) {T : Key md}
    (hT : (fe₁.find? T).isSome = true) (nF : Nat) :
    fe₂.recSlotsAllF T nF = fe₁.recSlotsAllF T nF := by
  unfold FEnv.recSlotsAllF
  congr 1
  funext j
  rw [h.projFn T j hT]

theorem ClosedExt.andRescueSlotsF_eq (h : ClosedExt fe₁ fe₂)
    (hA : (fe₁.find? andName).isSome = true) (ctor : Key md) (nP : Nat) (ust : List Level) :
    fe₂.andRescueSlotsF ctor nP ust = fe₁.andRescueSlotsF ctor nP ust := by
  unfold FEnv.andRescueSlotsF andRescueSlotsOf
  congr 1
  funext j
  rw [h.findProj?_eq hA j]

theorem ClosedExt.natOpStoredF_eq (h : ClosedExt fe₁ fe₂) {c : Key md}
    (hc : (fe₁.find? c).isSome = true) :
    natOpStoredF fe₂ c = natOpStoredF fe₁ c := by
  unfold natOpStoredF
  rw [h.find?_eq_of_isSome hc]

theorem ClosedExt.isUnitLikeTyC_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    isUnitLikeTyC fe₂ e = isUnitLikeTyC fe₁ e := by
  cases e with
  | const cn _ =>
    unfold isUnitLikeTyC
    by_cases hp : (cn == punitName) = true
    · have hcn : cn = punitName := eq_of_beq hp
      subst hcn
      have hpu : (fe₁.find? punitName).isSome = true := he
      simp only [hp, Bool.true_and, h.find?_eq_of_isSome hpu, h.punitRec hpu]
    · simp [hp]
  | _ => rfl

theorem ClosedExt.isCtorAppC_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    isCtorAppC fe₂ e = isCtorAppC fe₁ e := by
  unfold isCtorAppC
  have hfn := constsResolveFP_getAppFn he
  cases hfne : Expr.getAppFn e with
  | const cn _ =>
    rw [hfne] at hfn
    dsimp only
    rw [h.find?_eq_of_isSome hfn]
  | _ => rfl

theorem ClosedExt.headHintC_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    headHintC fe₂ e = headHintC fe₁ e := by
  unfold headHintC
  have hfn := constsResolveFP_getAppFn he
  cases hfne : Expr.getAppFn e with
  | const nm _ =>
    rw [hfne] at hfn
    dsimp only
    rw [h.find?_eq_of_isSome hfn]
  | _ => rfl

theorem ClosedExt.unfoldableHeadC_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    unfoldableHeadC fe₂ e = unfoldableHeadC fe₁ e := by
  unfold unfoldableHeadC
  have hfn := constsResolveFP_getAppFn he
  cases hfne : Expr.getAppFn e with
  | const nm _ =>
    rw [hfne] at hfn
    dsimp only
    rw [h.find?_eq_of_isSome hfn]
  | _ => rfl

theorem ClosedExt.etaCtorShapeC_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    etaCtorShapeC fe₂ e = etaCtorShapeC fe₁ e := by
  unfold etaCtorShapeC
  have hfn := constsResolveFP_getAppFn he
  cases hfne : Expr.getAppFn e with
  | const c _ =>
    rw [hfne] at hfn
    dsimp only
    rw [h.find?_eq_of_isSome hfn]
  | _ => rfl

theorem ClosedExt.unfoldInfoC_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    unfoldInfoC fe₂ e = unfoldInfoC fe₁ e := by
  unfold unfoldInfoC
  have hfn := constsResolveFP_getAppFn he
  cases hfne : Expr.getAppFn e with
  | const n _ =>
    rw [hfne] at hfn
    dsimp only
    rw [h.find?_eq_of_isSome hfn]
  | _ => rfl

theorem ClosedExt.iotaArityOk_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    iotaArityOk fe₂ e = iotaArityOk fe₁ e := by
  unfold iotaArityOk
  have hfn := constsResolveFP_getAppFn he
  cases hfne : Expr.getAppFn e with
  | const c _ =>
    rw [hfne] at hfn
    dsimp only
    rw [h.find?_eq_of_isSome hfn]
  | _ => rfl

theorem ClosedExt.isWhnfCoreStuck_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    isWhnfCoreStuck fe₂ e = isWhnfCoreStuck fe₁ e := by
  cases e with
  | app f a =>
    unfold isWhnfCoreStuck
    dsimp only
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    have hfn := constsResolveFP_getAppFn he.1
    cases hfne : Expr.getAppFn f with
    | const c _ =>
      rw [hfne] at hfn
      dsimp only
      rw [h.find?_eq_of_isSome hfn]
    | _ => rfl
  | _ => rfl

theorem ClosedExt.isWhnfStuck_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    isWhnfStuck fe₂ e = isWhnfStuck fe₁ e := by
  cases e with
  | const c us =>
    unfold isWhnfStuck
    rw [h.find?_eq_of_isSome he]
  | app f a =>
    unfold isWhnfStuck
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    have hfn := constsResolveFP_getAppFn he.1
    cases hfne : Expr.getAppFn f with
    | const c _ =>
      rw [hfne] at hfn
      dsimp only
      rw [h.find?_eq_of_isSome hfn]
    | _ => rfl
  | _ => rfl

theorem ClosedExt.headTypePW_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) (n : Nat) :
    headTypePW fe₂.find? e n = headTypePW fe₁.find? e n := by
  cases e with
  | const I us =>
    unfold headTypePW
    dsimp only
    rw [h.find?_eq_of_isSome he]
  | _ => rfl

theorem ClosedExt.typeSortPW_eq (h : ClosedExt fe₁ fe₂) {T : Expr md}
    (hT : constsResolveFP fe₁ T = true) :
    typeSortPW fe₂.find? T = typeSortPW fe₁.find? T := by
  cases T with
  | forallE _ _ _ | sort _ => rfl
  | _ =>
    unfold typeSortPW
    exact h.headTypePW_eq (constsResolveFP_getAppFn hT) _

theorem ClosedExt.headProofPW_eq (h : ClosedExt fe₁ fe₂) {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    headProofPW fe₂.find? e = headProofPW fe₁.find? e := by
  cases e with
  | const c us =>
    unfold headProofPW
    dsimp only
    rw [h.find?_eq_of_isSome he]
    cases hf : fe₁.find? c with
    | none => rfl
    | some ci =>
      dsimp only
      have hty := h.closed₁.find?_type hf
      rw [h.typeSortPW_eq hty]
  | fvar _ ty =>
    unfold headProofPW
    exact h.typeSortPW_eq he
  | _ => rfl

theorem ClosedExt.proofPW_eq (h : ClosedExt fe₁ fe₂) {a : Expr md}
    (ha : constsResolveFP fe₁ a = true) :
    proofPW fe₂.find? a = proofPW fe₁.find? a := by
  cases a with
  | lam _ _ _ => rfl
  | _ =>
    unfold proofPW
    exact h.headProofPW_eq (constsResolveFP_getAppFn ha)

theorem ClosedExt.notProofFast_eq (h : ClosedExt fe₁ fe₂) {a : Expr md}
    (ha : constsResolveFP fe₁ a = true) :
    notProofFast fe₂.find? a = notProofFast fe₁.find? a := by
  unfold notProofFast
  rw [h.proofPW_eq ha]

theorem ClosedExt.isProofFast_eq (h : ClosedExt fe₁ fe₂) {a : Expr md}
    (ha : constsResolveFP fe₁ a = true) :
    isProofFast fe₂.find? a = isProofFast fe₁.find? a := by
  unfold isProofFast
  rw [h.proofPW_eq ha]

theorem ClosedExt.litToCtorIfNatI_eq (h : ClosedExt fe₁ fe₂) (e : Expr md) (s : CState md) :
    litToCtorIfNatI fe₁ e s = litToCtorIfNatI fe₂ e s := by
  cases e with
  | lit l =>
    cases l with
    | natVal n => simp only [litToCtorIfNatI, h.natLit]
    | strVal _ => rfl
  | _ => rfl

theorem litToCtorIfNatI_closed {fe : FEnv md} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe e = true) {r : Expr md} {s' : CState md}
    (hrun : litToCtorIfNatI fe e s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ s' = s := by
  cases e with
  | lit l =>
    cases l with
    | natVal n =>
      simp only [litToCtorIfNatI] at hrun
      by_cases hnat : natLitSupportedF fe = true
      · rw [if_pos hnat] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨constsResolveFP_natLitToConstructor hnat n, rfl⟩
      · rw [if_neg hnat] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨he, rfl⟩
    | strVal _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨he, rfl⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨he, rfl⟩

end ClosedExtHelpers

/-! ## `StateClosed`: cache closure invariant and `StateC` preservation lemmas -/

/-- Every expression value stored in any of the ten expression-valued caches of
`s` satisfies `constsResolveFP fe r = true`. -/
structure StateClosed (fe : FEnv md) (s : CState md) : Prop where
  constTyAt : ∀ (k : Key md × List Level) (r : Expr md),
    s.constTyAt[k]? = some r → constsResolveFP fe r = true
  constValAt : ∀ (k : Key md × List Level) (r : Expr md),
    s.constValAt[k]? = some r → constsResolveFP fe r = true
  ruleRhsAt : ∀ (k : Key md × Key md × List Level) (r : Expr md),
    s.ruleRhsAt[k]? = some r → constsResolveFP fe r = true
  ruleBodyAt : ∀ (k : Key md × Key md × List Level) (r : Expr md),
    s.ruleBodyAt[k]? = some r → constsResolveFP fe r = true
  whnfCoreC : ∀ (k : Expr md) (r : Expr md),
    s.whnfCoreC.Mem k r → constsResolveFP fe r = true
  whnfCoreCheapC : ∀ (k : Expr md) (r : Expr md),
    s.whnfCoreCheapC.Mem k r → constsResolveFP fe r = true
  whnfC : ∀ (k : Expr md) (r : Expr md),
    s.whnfC.Mem k r → constsResolveFP fe r = true
  inferC : ∀ (k : Expr md) (r : Expr md),
    s.inferC.Mem k r → constsResolveFP fe r = true
  inferIOC : ∀ (k : Expr md) (r : Expr md),
    s.inferIOC.Mem k r → constsResolveFP fe r = true
  annotC : ∀ (k : Expr md) (r : Expr md),
    s.annotC.Mem k r → constsResolveFP fe r = true
  instC : ∀ (k : Expr md × List (Expr md) × Nat) (r : Expr md),
    s.instC[k]? = some r → constsResolveFP fe r = true

section StateClosedLemmas

variable {fe fe₁ fe₂ : FEnv md}

private theorem hashMap_insert_closed {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α]
    {mp : Std.HashMap α (Expr md)}
    (hmp : ∀ (k : α) (r : Expr md), mp[k]? = some r → constsResolveFP fe r = true)
    (k₀ : α) {r₀ : Expr md} (hr₀ : constsResolveFP fe r₀ = true) :
    ∀ (k : α) (r : Expr md), (mp.insert k₀ r₀)[k]? = some r → constsResolveFP fe r = true := by
  intro k r hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · cases hk; exact hr₀
  · exact hmp k r hk

private theorem hashMap_empty_closed {α : Type} [BEq α] [Hashable α] :
    ∀ (k : α) (r : Expr md), (({} : Std.HashMap α (Expr md))[k]? = some r) →
      constsResolveFP fe r = true := by
  intro k r hk
  simp at hk

private theorem flatExprMap_insert_closed
    {mp : FlatExprMap md}
    (hmp : ∀ (k : Expr md) (r : Expr md), mp.Mem k r → constsResolveFP fe r = true)
    (k₀ : Expr md) {r₀ : Expr md} (hr₀ : constsResolveFP fe r₀ = true) :
    ∀ (k : Expr md) (r : Expr md), (mp.insert k₀ r₀).Mem k r → constsResolveFP fe r = true := by
  intro k r hk
  rcases FlatExprMap.mem_insert hk with ⟨_, rfl⟩ | h'
  · exact hr₀
  · exact hmp k r h'

private theorem flatExprMap_empty_closed :
    ∀ (k : Expr md) (r : Expr md), ({} : FlatExprMap md).Mem k r →
      constsResolveFP fe r = true := by
  intro k r hk
  exact absurd hk FlatExprMap.not_mem_empty

theorem StateClosed.empty (fe : FEnv md) : StateClosed fe {} where
  constTyAt := hashMap_empty_closed
  constValAt := hashMap_empty_closed
  ruleRhsAt := hashMap_empty_closed
  ruleBodyAt := hashMap_empty_closed
  whnfCoreC := flatExprMap_empty_closed
  whnfCoreCheapC := flatExprMap_empty_closed
  whnfC := flatExprMap_empty_closed
  inferC := flatExprMap_empty_closed
  inferIOC := flatExprMap_empty_closed
  annotC := flatExprMap_empty_closed
  instC := hashMap_empty_closed

theorem StateClosed.empty_core (fe : FEnv md) (core : CoreConfig) :
    StateClosed fe { core := core } where
  constTyAt := hashMap_empty_closed
  constValAt := hashMap_empty_closed
  ruleRhsAt := hashMap_empty_closed
  ruleBodyAt := hashMap_empty_closed
  whnfCoreC := flatExprMap_empty_closed
  whnfCoreCheapC := flatExprMap_empty_closed
  whnfC := flatExprMap_empty_closed
  inferC := flatExprMap_empty_closed
  inferIOC := flatExprMap_empty_closed
  annotC := flatExprMap_empty_closed
  instC := hashMap_empty_closed

theorem StateClosed.flushed {s : CState md} (_hs : StateClosed fe s) :
    StateClosed fe s.flushed where
  constTyAt := hashMap_empty_closed
  constValAt := hashMap_empty_closed
  ruleRhsAt := hashMap_empty_closed
  ruleBodyAt := hashMap_empty_closed
  whnfCoreC := flatExprMap_empty_closed
  whnfCoreCheapC := flatExprMap_empty_closed
  whnfC := flatExprMap_empty_closed
  inferC := flatExprMap_empty_closed
  inferIOC := flatExprMap_empty_closed
  annotC := flatExprMap_empty_closed
  instC := hashMap_empty_closed

theorem StateClosed.reset {s : CState md} (_hs : StateClosed fe s) :
    StateClosed fe s.reset :=
  StateClosed.empty_core fe s.core

theorem StateClosed.with_defeqC {s : CState md} (hs : StateClosed fe s)
    (mp : FlatDefeqMap md) :
    StateClosed fe { s with defeqC := mp } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.with_lsimpC {s : CState md} (hs : StateClosed fe s)
    (mp : Std.HashMap Level Level) :
    StateClosed fe { s with lsimpC := mp } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.with_lsimpC_eqvC {s : CState md} (hs : StateClosed fe s)
    (mp : Std.HashMap Level Level) (ec : Std.HashMap (Level × Level) Bool) :
    StateClosed fe { s with lsimpC := mp, eqvC := ec } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.with_lvlIntern {s : CState md} (hs : StateClosed fe s)
    (mp : Std.HashMap Level Level) :
    StateClosed fe { s with lvlIntern := mp } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_constTyAt {s : CState md} (hs : StateClosed fe s)
    (k : Key md × List Level) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with constTyAt := s.constTyAt.insert k r } :=
  ⟨hashMap_insert_closed hs.constTyAt k hr, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt,
    hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_constValAt {s : CState md} (hs : StateClosed fe s)
    (k : Key md × List Level) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with constValAt := s.constValAt.insert k r } :=
  ⟨hs.constTyAt, hashMap_insert_closed hs.constValAt k hr, hs.ruleRhsAt, hs.ruleBodyAt,
    hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_ruleRhsAt {s : CState md} (hs : StateClosed fe s)
    (k : Key md × Key md × List Level) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with ruleRhsAt := s.ruleRhsAt.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hashMap_insert_closed hs.ruleRhsAt k hr, hs.ruleBodyAt,
    hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_ruleBodyAt {s : CState md} (hs : StateClosed fe s)
    (k : Key md × Key md × List Level) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with ruleBodyAt := s.ruleBodyAt.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hashMap_insert_closed hs.ruleBodyAt k hr,
    hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_whnfCoreC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with whnfCoreC := s.whnfCoreC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, flatExprMap_insert_closed hs.whnfCoreC k hr,
    hs.whnfCoreCheapC, hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_whnfCoreCheapC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with whnfCoreCheapC := s.whnfCoreCheapC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC,
    flatExprMap_insert_closed hs.whnfCoreCheapC k hr, hs.whnfC, hs.inferC, hs.inferIOC,
    hs.annotC, hs.instC⟩

theorem StateClosed.insert_whnfC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with whnfC := s.whnfC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    flatExprMap_insert_closed hs.whnfC k hr, hs.inferC, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_inferC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with inferC := s.inferC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, flatExprMap_insert_closed hs.inferC k hr, hs.inferIOC, hs.annotC, hs.instC⟩

theorem StateClosed.insert_inferIOC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with inferIOC := s.inferIOC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, flatExprMap_insert_closed hs.inferIOC k hr, hs.annotC, hs.instC⟩

theorem StateClosed.insert_annotC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with annotC := s.annotC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, flatExprMap_insert_closed hs.annotC k hr, hs.instC⟩

theorem StateClosed.insert_instC {s : CState md} (hs : StateClosed fe s)
    (k : Expr md × List (Expr md) × Nat) {r : Expr md} (hr : constsResolveFP fe r = true) :
    StateClosed fe { s with instC := s.instC.insert k r } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hashMap_insert_closed hs.instC k hr⟩

theorem StateClosed.with_instC {s : CState md} (hs : StateClosed fe s)
    {mp : Std.HashMap (Expr md × List (Expr md) × Nat) (Expr md)}
    (hmp : ∀ (k : Expr md × List (Expr md) × Nat) (r : Expr md),
      mp[k]? = some r → constsResolveFP fe r = true) :
    StateClosed fe { s with instC := mp } :=
  ⟨hs.constTyAt, hs.constValAt, hs.ruleRhsAt, hs.ruleBodyAt, hs.whnfCoreC, hs.whnfCoreCheapC,
    hs.whnfC, hs.inferC, hs.inferIOC, hs.annotC, hmp⟩

/-! ### Monadic helpers in `StateC.lean` -/

theorem instListM_closed {e : Expr md} {vs : List (Expr md)} {d : Nat}
    {s s' : CState md} {r : Expr md}
    (hs : StateClosed fe s) (he : constsResolveFP fe e = true)
    (hvs : ∀ v ∈ vs, constsResolveFP fe v = true)
    (hrun : instListM e vs d s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ StateClosed fe s' := by
  unfold instListM at hrun
  dsimp only [modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure] at hrun
  split at hrun
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨he, hs⟩
  · cases hhit : s.instC[(e, vs, d)]? with
    | some v =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hs.instC _ _ hhit, hs⟩
    | none =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      have hr : constsResolveFP fe (Expr.instantiateListC e vs d) = true :=
        constsResolveFP_instantiateListC he hvs
      refine ⟨hr, hs.with_instC ?_⟩
      split
      · exact hashMap_insert_closed hs.instC (e, vs, d) hr
      · exact hashMap_insert_closed hashMap_empty_closed (e, vs, d) hr

theorem isEquivLM_stateClosed {l r : Level} {s s' : CState md} {o : Option Bool}
    (hs : StateClosed fe s) (hrun : isEquivLM l r s = .ok (o, s')) :
    StateClosed fe s' := by
  unfold isEquivLM at hrun
  by_cases heq : (l == r) = true
  · rw [if_pos heq] at hrun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact hs
  · rw [if_neg heq] at hrun
    dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      MonadStateOf.set, StateT.set, pure, StateT.pure, Except.bind, Except.pure,
      throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, StateT.lift, liftM,
      monadLift, MonadLift.monadLift] at hrun
    rw [getEqvC_eq] at hrun
    cases hhit : s.eqvC[(l, r)]? with
    | some b =>
      rw [hhit] at hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact hs
    | none =>
      rw [hhit] at hrun
      dsimp only at hrun
      by_cases hls : ((simplifyMemoC s.lsimpC l).1 ==
          (simplifyMemoC (simplifyMemoC s.lsimpC l).2 r).1) = true
      · rw [if_pos hls] at hrun
        dsimp only [bind, StateT.bind, StateT.set, StateT.pure, Except.bind, Except.pure] at hrun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact hs.with_lsimpC_eqvC _ _
      · rw [if_neg hls] at hrun
        cases hc1 : Level.leqCoreB s.core.levelBudget Level.defaultFuel
            (simplifyMemoC s.lsimpC l).1
            (simplifyMemoC (simplifyMemoC s.lsimpC l).2 r).1 0 with
        | none =>
          rw [hc1] at hrun
          exact nomatch hrun
        | some o1 =>
          rw [hc1] at hrun
          cases o1 with
          | none =>
            dsimp only [bind, StateT.bind, StateT.set, StateT.pure, Except.bind, Except.pure] at hrun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
            exact hs.with_lsimpC_eqvC _ _
          | some b1 =>
            cases b1 with
            | false =>
              dsimp only [bind, StateT.bind, StateT.set, StateT.pure, Except.bind, Except.pure] at hrun
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
              exact hs.with_lsimpC_eqvC _ _
            | true =>
              cases hc2 : Level.leqCoreB s.core.levelBudget Level.defaultFuel
                  (simplifyMemoC (simplifyMemoC s.lsimpC l).2 r).1
                  (simplifyMemoC s.lsimpC l).1 0 with
              | none =>
                rw [hc2] at hrun
                exact nomatch hrun
              | some o2 =>
                rw [hc2] at hrun
                cases o2 with
                | none =>
                  dsimp only [bind, StateT.bind, StateT.set, StateT.pure, Except.bind, Except.pure] at hrun
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
                  exact hs.with_lsimpC_eqvC _ _
                | some b2 =>
                  dsimp only [bind, StateT.bind, StateT.set, StateT.pure, Except.bind, Except.pure] at hrun
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
                  exact hs.with_lsimpC_eqvC _ _

theorem isLeqLM_stateClosed {l r : Level} {s s' : CState md} {b : Bool}
    (hs : StateClosed fe s) (hrun : isLeqLM l r s = .ok (b, s')) :
    StateClosed fe s' := by
  unfold isLeqLM at hrun
  dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, StateT.set, pure, StateT.pure, Except.bind, Except.pure,
    throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, StateT.lift, liftM,
    monadLift, MonadLift.monadLift] at hrun
  cases hc : Level.leqCoreB s.core.levelBudget Level.defaultFuel
      (simplifyMemoC s.lsimpC l).1
      (simplifyMemoC (simplifyMemoC s.lsimpC l).2 r).1 0 with
  | none =>
    rw [hc] at hrun
    exact nomatch hrun
  | some o =>
    rw [hc] at hrun
    cases o with
    | none =>
      dsimp only [bind, StateT.bind, StateT.set, Except.bind, Except.pure] at hrun
      exact nomatch hrun
    | some b' =>
      dsimp only [bind, StateT.bind, StateT.set, StateT.pure, Except.bind, Except.pure] at hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact hs.with_lsimpC _

theorem isEquivListLM_stateClosed :
    ∀ {ls rs : List Level} {s s' : CState md} {o : Option Bool},
      StateClosed fe s → isEquivListLM ls rs s = .ok (o, s') → StateClosed fe s'
  | [], [], s, s', _, hs, hrun => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun); exact hs
  | l :: ls, r :: rs, s, s', o, hs, hrun => by
    unfold isEquivListLM at hrun
    simp only [bind, StateT.bind, Except.bind] at hrun
    cases h1 : isEquivLM l r s with
    | error e => rw [h1] at hrun; exact nomatch hrun
    | ok p =>
      obtain ⟨o₁, s₁⟩ := p
      rw [h1] at hrun
      have hs₁ := isEquivLM_stateClosed hs h1
      cases o₁ with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun); exact hs₁
      | some b =>
        cases b with
        | false =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun); exact hs₁
        | true => exact isEquivListLM_stateClosed hs₁ hrun
  | [], _ :: _, s, s', _, hs, hrun => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun); exact hs
  | _ :: _, [], s, s', _, hs, hrun => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun); exact hs

theorem internLM_stateClosed {l : Level} {s s' : CState md} {r : Level}
    (hs : StateClosed fe s) (hrun : internLM l s = .ok (r, s')) :
    StateClosed fe s' := by
  unfold internLM at hrun
  dsimp only [modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure] at hrun
  cases hhit : s.lvlIntern[l]? with
  | some l' =>
    rw [hhit] at hrun
    dsimp only at hrun
    by_cases h : (l' == l) = true
    · rw [if_pos h] at hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact hs
    · rw [if_neg h] at hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact hs
  | none =>
    rw [hhit] at hrun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact hs.with_lvlIntern _

theorem constTyAtWithM_closed {n : Key md} {cv : ConstantVal md} {us : List Level}
    {s s' : CState md} {r : Expr md}
    (hs : StateClosed fe s) (hty : constsResolveFP fe cv.type = true)
    (hrun : constTyAtWithM n cv us s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ StateClosed fe s' := by
  unfold constTyAtWithM at hrun
  by_cases hskip : (isIdLevelSubstS cv.levelParams us || !cv.type.hasLP) = true
  · simp only [hskip, ↓reduceIte, pure, StateT.pure] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hty, hs⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrun
    dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure,
      instLevelParamsM] at hrun
    rw [getPairExprC_eq] at hrun
    cases hhit : s.constTyAt[(n, us)]? with
    | some i =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hs.constTyAt _ _ hhit, hs⟩
    | none =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      have hr : constsResolveFP fe (Expr.instLevelParams cv.levelParams us cv.type) = true := by
        rw [constsResolveFP_instLevelParams]; exact hty
      exact ⟨hr, hs.insert_constTyAt (n, us) hr⟩

theorem constValAtWithM_closed {n : Key md} {cv : ConstantVal md} {v : Expr md} {us : List Level}
    {s s' : CState md} {r : Expr md}
    (hs : StateClosed fe s) (hv : constsResolveFP fe v = true)
    (hrun : constValAtWithM n cv v us s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ StateClosed fe s' := by
  unfold constValAtWithM at hrun
  by_cases hskip : (isIdLevelSubstS cv.levelParams us || !v.hasLP) = true
  · simp only [hskip, ↓reduceIte, pure, StateT.pure] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hv, hs⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrun
    dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure,
      instLevelParamsM] at hrun
    rw [getPairExprC_eq] at hrun
    cases hhit : s.constValAt[(n, us)]? with
    | some i =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hs.constValAt _ _ hhit, hs⟩
    | none =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      have hr : constsResolveFP fe (Expr.instLevelParams cv.levelParams us v) = true := by
        rw [constsResolveFP_instLevelParams]; exact hv
      exact ⟨hr, hs.insert_constValAt (n, us) hr⟩

theorem ruleRhsAtWithM_closed {c j : Key md} {cv : ConstantVal md} {rl : RecRule md}
    {us : List Level} {s s' : CState md} {r : Expr md}
    (hs : StateClosed fe s) (hrhs : constsResolveFP fe rl.rhs = true)
    (hrun : ruleRhsAtWithM c j cv rl us s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ StateClosed fe s' := by
  unfold ruleRhsAtWithM at hrun
  by_cases hskip : (isIdLevelSubstS cv.levelParams us || !rl.rhs.hasLP) = true
  · simp only [hskip, ↓reduceIte, pure, StateT.pure] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hrhs, hs⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrun
    dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure,
      instLevelParamsM] at hrun
    rw [getTripleExprC_eq] at hrun
    cases hhit : s.ruleRhsAt[(c, j, us)]? with
    | some i =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hs.ruleRhsAt _ _ hhit, hs⟩
    | none =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      have hr : constsResolveFP fe (Expr.instLevelParams cv.levelParams us rl.rhs) = true := by
        rw [constsResolveFP_instLevelParams]; exact hrhs
      exact ⟨hr, hs.insert_ruleRhsAt (c, j, us) hr⟩

theorem constsResolveFP_lamBodyN {fe : FEnv md} :
    ∀ (k : Nat) {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (lamBodyN k e) = true
  | 0, _, he => he
  | k + 1, .lam _ body _, he => by
    simp only [constsResolveFP_lam, Bool.and_eq_true] at he
    exact constsResolveFP_lamBodyN k he.2
  | _ + 1, .bvar _, he | _ + 1, .fvar _ _, he | _ + 1, .sort _, he
  | _ + 1, .const _ _, he | _ + 1, .app _ _, he | _ + 1, .forallE _ _ _, he
  | _ + 1, .letE _ _ _ _, he | _ + 1, .lit _, he | _ + 1, .proj _ _ _, he => he

theorem constsResolveFP_dropArgsC {fe : FEnv md} :
    ∀ (k : Nat) {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (dropArgsC k e) = true
  | 0, _, he => he
  | k + 1, .app f _, he => by
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    exact constsResolveFP_dropArgsC k he.1
  | _ + 1, .bvar _, he | _ + 1, .fvar _ _, he | _ + 1, .sort _, he
  | _ + 1, .const _ _, he | _ + 1, .lam _ _ _, he | _ + 1, .forallE _ _ _, he
  | _ + 1, .letE _ _ _ _, he | _ + 1, .lit _, he | _ + 1, .proj _ _ _, he => he

theorem constsResolveFP_foldPrefixP {fe : FEnv md} {r : Key md} {us : List Level} {rP : Nat} :
    ∀ (e : Expr md) (k : Nat), constsResolveFP fe e = true →
      constsResolveFP fe (foldPrefixP r us rP e k) = true
  | e, k, he => by
    induction e generalizing k with
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
      rw [foldPrefixP.eq_def]; split <;> exact he
    | app f a ihf iha =>
      rw [foldPrefixP.eq_def]
      split
      · exact he
      · dsimp only
        split
        · rw [Expr.mkBvar_eq]; rfl
        · simp only [constsResolveFP_app, Bool.and_eq_true] at he
          simp only [Expr.mkApp, constsResolveFP_app, Bool.and_eq_true]
          exact ⟨ihf k he.1, iha k he.2⟩
    | lam ty body m iht ihb =>
      rw [foldPrefixP.eq_def]
      split
      · exact he
      · simp only [constsResolveFP_lam, Bool.and_eq_true] at he
        simp only [Expr.mkLam, constsResolveFP_lam, Bool.and_eq_true]
        exact ⟨iht k he.1, ihb (k + 1) he.2⟩
    | forallE ty body m iht ihb =>
      rw [foldPrefixP.eq_def]
      split
      · exact he
      · simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
        simp only [Expr.mkForallE, constsResolveFP_forallE, Bool.and_eq_true]
        exact ⟨iht k he.1, ihb (k + 1) he.2⟩
    | letE ty val body l iht ihv ihb =>
      rw [foldPrefixP.eq_def]
      split
      · exact he
      · simp only [constsResolveFP_letE, Bool.and_eq_true] at he
        simp only [Expr.mkLetE, constsResolveFP_letE, Bool.and_eq_true]
        exact ⟨⟨iht k he.1.1, ihv k he.1.2⟩, ihb (k + 1) he.2⟩
    | proj sn i sub ih =>
      rw [foldPrefixP.eq_def]
      split
      · exact he
      · simp only [constsResolveFP_proj, Bool.and_eq_true] at he
        simp only [Expr.mkProj, constsResolveFP_proj, Bool.and_eq_true]
        exact ⟨he.1, ih k he.2⟩

theorem ruleBodyAtWithM_closed {c j : Key md} {cv : ConstantVal md} {rl : RecRule md}
    {rP : Nat} {us : List Level} {s s' : CState md} {r : Expr md}
    (hs : StateClosed fe s) (hrhs : constsResolveFP fe rl.rhs = true)
    (hrun : ruleBodyAtWithM c j cv rl rP us s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ StateClosed fe s' := by
  unfold ruleBodyAtWithM at hrun
  dsimp only at hrun
  have hraw : constsResolveFP fe (lamBodyN (rP + rl.nfields) rl.rhs) = true :=
    constsResolveFP_lamBodyN _ hrhs
  by_cases hfast : (decide ((lamBodyN (rP + rl.nfields) rl.rhs).bvarB ≤ rl.nfields) &&
      (isIdLevelSubstS cv.levelParams us || !(lamBodyN (rP + rl.nfields) rl.rhs).hasLP)) = true
  · simp only [hfast, ↓reduceIte, pure, StateT.pure] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hraw, hs⟩
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hrun
    dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure] at hrun
    rw [getTripleExprC_eq] at hrun
    cases hhit : s.ruleBodyAt[(c, j, us)]? with
    | some i =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hs.ruleBodyAt _ _ hhit, hs⟩
    | none =>
      rw [hhit] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      let b := if (isIdLevelSubstS cv.levelParams us || !(lamBodyN (rP + rl.nfields) rl.rhs).hasLP) = true
               then lamBodyN (rP + rl.nfields) rl.rhs
               else Expr.instLevelParams cv.levelParams us (lamBodyN (rP + rl.nfields) rl.rhs)
      have hb : constsResolveFP fe b = true := by
        dsimp only [b]
        split
        · exact hraw
        · rw [constsResolveFP_instLevelParams]; exact hraw
      have hr : constsResolveFP fe (foldPrefixC c us rP b rl.nfields) = true := by
        rw [foldPrefixC_eqP]
        exact constsResolveFP_foldPrefixP b rl.nfields hb
      exact ⟨hr, hs.insert_ruleBodyAt (c, j, us) hr⟩

theorem constTyAtM_ext (h : ClosedExt fe₁ fe₂) (nI : Key md) {n : Key md}
    (hn : (fe₁.find? n).isSome = true) (us : List Level) {s : CState md}
    (hs : StateClosed fe₁ s) :
    constTyAtM fe₁ nI n us s = constTyAtM fe₂ nI n us s ∧
    (∀ r s', constTyAtM fe₁ nI n us s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  have hfind := h.find?_eq_of_isSome hn
  refine ⟨?_, ?_⟩
  · unfold constTyAtM
    cases us with
    | nil => rw [hfind]
    | cons u us' => simp only [hfind]
  · intro r s' hrun
    unfold constTyAtM at hrun
    cases us with
    | nil =>
      cases hf : fe₁.find? n with
      | none => rw [hf] at hrun; exact nomatch hrun
      | some ci =>
        rw [hf] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨by rw [constsResolveFP_instLevelParams]; exact h.closed₁.find?_type hf, hs⟩
    | cons u us' =>
      dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure,
        instLevelParamsM] at hrun
      cases hhit : s.constTyAt[(n, u :: us')]? with
      | some i =>
        rw [hhit] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨hs.constTyAt _ _ hhit, hs⟩
      | none =>
        rw [hhit] at hrun
        cases hf : fe₁.find? n with
        | none => rw [hf] at hrun; exact nomatch hrun
        | some ci =>
          rw [hf] at hrun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
          have hr : constsResolveFP fe₁
              (Expr.instLevelParams ci.toConstantVal.levelParams (u :: us')
                ci.toConstantVal.type) = true := by
            rw [constsResolveFP_instLevelParams]; exact h.closed₁.find?_type hf
          exact ⟨hr, hs.insert_constTyAt (n, u :: us') hr⟩

theorem constValAtM_ext (h : ClosedExt fe₁ fe₂) (nI : Key md) {n : Key md}
    (hn : (fe₁.find? n).isSome = true) (us : List Level) {s : CState md}
    (hs : StateClosed fe₁ s) :
    constValAtM fe₁ nI n us s = constValAtM fe₂ nI n us s ∧
    (∀ r s', constValAtM fe₁ nI n us s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  have hfind := h.find?_eq_of_isSome hn
  refine ⟨?_, ?_⟩
  · unfold constValAtM
    cases us with
    | nil => rw [hfind]
    | cons u us' => simp only [hfind]
  · intro r s' hrun
    unfold constValAtM at hrun
    cases us with
    | nil =>
      cases hf : fe₁.find? n with
      | none => rw [hf] at hrun; exact nomatch hrun
      | some ci =>
        rw [hf] at hrun
        cases ci with
        | defnInfo cv v hint =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
          have hv := (h.closed₁.consts n _ hf).2
          exact ⟨by rw [constsResolveFP_instLevelParams]; exact hv, hs⟩
        | _ => exact nomatch hrun
    | cons u us' =>
      dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure,
        instLevelParamsM] at hrun
      cases hhit : s.constValAt[(n, u :: us')]? with
      | some i =>
        rw [hhit] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨hs.constValAt _ _ hhit, hs⟩
      | none =>
        rw [hhit] at hrun
        cases hf : fe₁.find? n with
        | none => rw [hf] at hrun; exact nomatch hrun
        | some ci =>
          rw [hf] at hrun
          cases ci with
          | defnInfo cv v hint =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
            have hv := (h.closed₁.consts n _ hf).2
            have hr : constsResolveFP fe₁ (Expr.instLevelParams cv.levelParams (u :: us') v) = true := by
              rw [constsResolveFP_instLevelParams]; exact hv
            exact ⟨hr, hs.insert_constValAt (n, u :: us') hr⟩
          | _ => exact nomatch hrun

theorem ruleRhsAtM_ext (h : ClosedExt fe₁ fe₂) (cI jI : Key md) {c : Key md}
    (hc : (fe₁.find? c).isSome = true) (j : Key md) (us : List Level) {s : CState md}
    (hs : StateClosed fe₁ s) :
    ruleRhsAtM fe₁ cI jI c j us s = ruleRhsAtM fe₂ cI jI c j us s ∧
    (∀ r s', ruleRhsAtM fe₁ cI jI c j us s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  have hfind := h.find?_eq_of_isSome hc
  refine ⟨?_, ?_⟩
  · unfold ruleRhsAtM
    cases us with
    | nil => rw [hfind]
    | cons u us' => simp only [hfind]
  · intro r s' hrun
    unfold ruleRhsAtM at hrun
    cases us with
    | nil =>
      dsimp only at hrun
      cases hf : fe₁.find? c with
      | none => rw [hf] at hrun; exact nomatch hrun
      | some ci =>
        rw [hf] at hrun
        cases ci with
        | recInfo cv mI rP rules =>
          dsimp only at hrun
          cases hrl : rules.find? (fun r' => r'.ctor == j) with
          | none => rw [hrl] at hrun; exact nomatch hrun
          | some rl =>
            rw [hrl] at hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
            have hrhs := ((h.closed₁.consts c _ hf).2 rl (List.mem_of_find?_eq_some hrl)).1
            exact ⟨by rw [constsResolveFP_instLevelParams]; exact hrhs, hs⟩
        | _ => exact nomatch hrun
    | cons u us' =>
      dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure,
        instLevelParamsM] at hrun
      cases hhit : s.ruleRhsAt[(c, j, u :: us')]? with
      | some i =>
        rw [hhit] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨hs.ruleRhsAt _ _ hhit, hs⟩
      | none =>
        rw [hhit] at hrun
        dsimp only at hrun
        cases hf : fe₁.find? c with
        | none => rw [hf] at hrun; exact nomatch hrun
        | some ci =>
          rw [hf] at hrun
          cases ci with
          | recInfo cv mI rP rules =>
            dsimp only at hrun
            cases hrl : rules.find? (fun r' => r'.ctor == j) with
            | none => rw [hrl] at hrun; exact nomatch hrun
            | some rl =>
              rw [hrl] at hrun
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
              have hrhs := ((h.closed₁.consts c _ hf).2 rl (List.mem_of_find?_eq_some hrl)).1
              have hr : constsResolveFP fe₁
                  (Expr.instLevelParams cv.levelParams (u :: us') rl.rhs) = true := by
                rw [constsResolveFP_instLevelParams]; exact hrhs
              exact ⟨hr, hs.insert_ruleRhsAt (c, j, u :: us') hr⟩
          | _ => exact nomatch hrun

theorem unfoldWithInfoI_closed {n : Key md} {us : List Level} {cv : ConstantVal md}
    {v e r : Expr md} {s s' : CState md}
    (hs : StateClosed fe s) (hv : constsResolveFP fe v = true)
    (he : constsResolveFP fe e = true)
    (hrun : unfoldWithInfoI n us cv v e s = .ok (r, s')) :
    constsResolveFP fe r = true ∧ StateClosed fe s' := by
  unfold unfoldWithInfoI at hrun
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hval : constValAtWithM n cv v us s with
  | error err => rw [hval] at hrun; exact nomatch hrun
  | ok p =>
    obtain ⟨v', s₁⟩ := p
    rw [hval] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    obtain ⟨hv', hs₁⟩ := constValAtWithM_closed hs hv hval
    exact ⟨constsResolveFP_reApplySpine hv' he, hs₁⟩

theorem unfoldDefinitionI_ext (h : ClosedExt fe₁ fe₂) {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    unfoldDefinitionI fe₁ e s = unfoldDefinitionI fe₂ e s ∧
    (∀ o s', unfoldDefinitionI fe₁ e s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true) := by
  unfold unfoldDefinitionI
  rw [h.unfoldInfoC_eq he]
  cases hu : unfoldInfoC fe₁ e with
  | none =>
    refine ⟨rfl, fun o s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hs, fun _ hm => nomatch hm⟩
  | some info =>
    obtain ⟨n, us, cv, v, hint⟩ := info
    refine ⟨rfl, fun o s' hrun => ?_⟩
    have hv : constsResolveFP fe₁ v = true := by
      unfold unfoldInfoC at hu
      cases hfn : Expr.getAppFn e with
      | const n' us' =>
        rw [hfn] at hu
        dsimp only at hu
        cases hf : fe₁.find? n' with
        | none => rw [hf] at hu; exact nomatch hu
        | some ci =>
          rw [hf] at hu
          cases ci with
          | defnInfo cv' v' hint' =>
            dsimp only at hu
            split at hu
            · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
              exact (h.closed₁.consts n' _ hf).2
            · exact nomatch hu
          | _ => exact nomatch hu
      | _ => rw [hfn] at hu; exact nomatch hu
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hrun
    cases hwi : unfoldWithInfoI n us cv v e s with
    | error err => rw [hwi] at hrun; exact nomatch hrun
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [hwi] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      obtain ⟨hr, hs₁⟩ := unfoldWithInfoI_closed hs hv he hwi
      exact ⟨hs₁, fun _ hm => by obtain rfl := Option.some.inj hm; exact hr⟩

theorem projNodesI_closed {T : Key md} {b : Expr md}
    (hT : (fe.find? T).isSome = true) (hb : constsResolveFP fe b = true) :
    ∀ (is : List Nat) (s : CState md),
      ∃ ps, projNodesI T b is s = .ok (ps, s) ∧
        ∀ p ∈ ps, constsResolveFP fe p = true
  | [], s => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | i :: rest, s => by
    obtain ⟨ps, hps, hres⟩ := projNodesI_closed hT hb rest s
    refine ⟨Expr.proj T i b :: ps, ?_, ?_⟩
    · unfold projNodesI
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      rw [hps]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp only [constsResolveFP_proj, Bool.and_eq_true]; exact ⟨hT, hb⟩
      · exact hres p hmem

theorem projAppsFnI_closed {T : Key md} {us' : List Level} {targs : List (Expr md)}
    {b : Expr md} (htargs : ∀ a ∈ targs, constsResolveFP fe a = true)
    (hb : constsResolveFP fe b = true) :
    ∀ (is : List Nat) (s : CState md),
      (∀ i ∈ is, (fe.find? (projFnName T i)).isSome = true) →
      ∃ ps, projAppsFnI T us' targs b is s = .ok (ps, s) ∧
        ∀ p ∈ ps, constsResolveFP fe p = true
  | [], s, _ => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | i :: rest, s, hfn => by
    obtain ⟨ps, hps, hres⟩ := projAppsFnI_closed htargs hb rest s
      (fun j hj => hfn j (List.mem_cons_of_mem i hj))
    refine ⟨Expr.mkAppN (.const (projFnName T i) us') (targs ++ [b]) :: ps, ?_, ?_⟩
    · unfold projAppsFnI
      dsimp only [mkAppNM, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      rw [hps]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine constsResolveFP_mkAppN (hfn i List.mem_cons_self) ?_
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact htargs x h1
        · rw [List.mem_singleton.mp h2]; exact hb
      · exact hres p hmem

theorem projAppsI_ext (h : ClosedExt fe₁ fe₂) {T : Key md}
    (hT : (fe₁.find? T).isSome = true) (us' : List Level) (targs : List (Expr md))
    (b : Expr md) (nF : Nat) (s : CState md)
    (htargs : ∀ a ∈ targs, constsResolveFP fe₁ a = true)
    (hb : constsResolveFP fe₁ b = true)
    (hslots : fe₁.towerSlotsAllF T nF = true ∨ fe₁.recSlotsAllF T nF = true) :
    projAppsI fe₁ T T us' targs b nF s = projAppsI fe₂ T T us' targs b nF s ∧
    ∃ ps, projAppsI fe₁ T T us' targs b nF s = .ok (ps, s) ∧
      ∀ p ∈ ps, constsResolveFP fe₁ p = true := by
  unfold projAppsI
  rw [h.towerSlotsAllF_eq hT nF]
  by_cases ht : fe₁.towerSlotsAllF T nF = true
  · rw [if_pos ht]
    exact ⟨rfl, projNodesI_closed hT hb (List.range nF) s⟩
  · rw [if_neg ht]
    have hrec : fe₁.recSlotsAllF T nF = true :=
      hslots.elim (fun h1 => absurd h1 ht) id
    refine ⟨rfl, projAppsFnI_closed htargs hb (List.range nF) s fun i hi => ?_⟩
    unfold FEnv.recSlotsAllF at hrec
    have hi' := List.all_eq_true.mp hrec i hi
    cases hf : fe₁.find? (projFnName T i) with
    | none => rw [hf] at hi'; exact nomatch hi'
    | some _ => rfl

theorem pinArgsI_closed {lps : List LevelParam} {us : List Level} {args : List (Expr md)}
    {t : Nat} (hargs : ∀ a ∈ args, constsResolveFP fe a = true) :
    ∀ (pins : List (Expr md)) (s : CState md),
      (∀ p ∈ pins, constsResolveFP fe p = true) →
      ∃ rs, pinArgsI lps us args t pins s = .ok (rs, s) ∧
        ∀ r ∈ rs, constsResolveFP fe r = true
  | [], s, _ => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | p :: ps, s, hpins => by
    obtain ⟨rs, hrs, hres⟩ := pinArgsI_closed hargs ps s
      (fun q hq => hpins q (List.mem_cons_of_mem p hq))
    refine ⟨Expr.instSpineC args t (Expr.instLevelParams lps us p) :: rs, ?_, ?_⟩
    · unfold pinArgsI
      dsimp only [instLevelParamsM, instSpineM, bind, StateT.bind, pure, StateT.pure,
        Except.bind, Except.pure]
      rw [hrs]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact constsResolveFP_instSpineC
          (by rw [constsResolveFP_instLevelParams]; exact hpins p List.mem_cons_self) hargs
      · exact hres r hmem

/-! ### Memo wrapper combinators -/

theorem memoEI_ext
    {get' : CState md → FlatExprMap md}
    {set' : CState md → FlatExprMap md → CState md}
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    (hget : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → (get' s).Mem k r → constsResolveFP fe₁ r = true)
    (hset : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → constsResolveFP fe₁ r = true →
      StateClosed fe₁ (set' (set' s ∅) ((get' s).insert k r)))
    {d : Nat} {e : Expr md} {s : CState md}
    (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoEI get' set' f₁ d e s = memoEI get' set' f₂ d e s ∧
    (∀ r s', memoEI get' set' f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoEI
  dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
    Except.bind, Except.pure]
  cases hhit : (get' s)[e]? with
  | some r =>
    dsimp only [StateT.pure, Except.pure]
    refine ⟨rfl, fun r' s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hget s e r hs (FlatExprMap.mem_of_get? hhit), hs⟩
  | none =>
    dsimp only [bind, StateT.bind, StateT.modifyGet, StateT.pure, Except.bind, Except.pure]
    rw [hf.1]
    refine ⟨rfl, fun r' s' hrun => ?_⟩
    cases hrun2 : f₂ d e s with
    | error err => rw [hrun2] at hrun; exact nomatch hrun
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [hrun2] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      obtain ⟨hr, hs₁⟩ := hf.2 r s₁ (hf.1.trans hrun2)
      exact ⟨hr, hset s₁ e r hs₁ hr⟩

theorem memoRedEI_ext
    {get' : CState md → FlatExprMap md}
    {set' : CState md → FlatExprMap md → CState md}
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    (hget : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → (get' s).Mem k r → constsResolveFP fe₁ r = true)
    (hset : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → constsResolveFP fe₁ r = true →
      StateClosed fe₁ (set' (set' s ∅) ((get' s).insert k r)))
    {d : Nat} {e : Expr md} {s : CState md}
    (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoRedEI get' set' f₁ d e s = memoRedEI get' set' f₂ d e s ∧
    (∀ r s', memoRedEI get' set' f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoRedEI
  dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
    Except.bind, Except.pure]
  cases hhit : (get' s)[e]? with
  | some r =>
    dsimp only [StateT.pure, Except.pure]
    refine ⟨rfl, fun r' s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hget s e r hs (FlatExprMap.mem_of_get? hhit), hs⟩
  | none =>
    dsimp only [bind, StateT.bind, StateT.modifyGet, StateT.pure, Except.bind, Except.pure]
    rw [hf.1]
    refine ⟨rfl, fun r' s' hrun => ?_⟩
    cases hrun2 : f₂ d e s with
    | error err => rw [hrun2] at hrun; exact nomatch hrun
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [hrun2] at hrun
      dsimp only at hrun
      obtain ⟨hr, hs₁⟩ := hf.2 r s₁ (hf.1.trans hrun2)
      by_cases hre : (r == e) = true
      · rw [if_pos hre] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨hr, hs₁⟩
      · rw [if_neg hre] at hrun
        dsimp only [bind, StateT.bind, StateT.modifyGet, StateT.pure, Except.bind, Except.pure] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨hr, hset s₁ e r hs₁ hr⟩

theorem memoBI_ext
    {f₁ f₂ : Nat → Expr md → Expr md → (CheckCM md) Bool}
    {d : Nat} {a b : Expr md} {s : CState md}
    (hs : StateClosed fe₁ s)
    (hf : f₁ d a b s = f₂ d a b s ∧
      ∀ r s', f₁ d a b s = .ok (r, s') → StateClosed fe₁ s') :
    memoBI f₁ d a b s = memoBI f₂ d a b s ∧
    (∀ r s', memoBI f₁ d a b s = .ok (r, s') → StateClosed fe₁ s') := by
  unfold memoBI
  dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
    Except.bind, Except.pure]
  cases hhit : s.defeqC[(a, b)]? with
  | some r =>
    dsimp only [StateT.pure, Except.pure]
    refine ⟨rfl, fun r' s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact hs
  | none =>
    dsimp only [bind, StateT.bind, StateT.modifyGet, StateT.pure, Except.bind, Except.pure]
    rw [hf.1]
    refine ⟨rfl, fun r' s' hrun => ?_⟩
    cases hrun2 : f₂ d a b s with
    | error err => rw [hrun2] at hrun; exact nomatch hrun
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [hrun2] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact (hf.2 r s₁ (hf.1.trans hrun2)).with_defeqC _

end StateClosedLemmas

/-! ## `KnotExtAt`: the per-fuel knot induction hypothesis -/

/-- Closed-extension invariance and closure preservation for all six entry points
of `coreKnotI mode fe F` at fuel `F`. -/
structure KnotExtAt (mode : CheckMode) (fe₁ fe₂ : FEnv md) (F : Nat) : Prop where
  whnfCore : ∀ (cheap : Bool) (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    (coreKnotI mode fe₁ F).whnfCore cheap d e s =
      (coreKnotI mode fe₂ F).whnfCore cheap d e s ∧
    (∀ r s', (coreKnotI mode fe₁ F).whnfCore cheap d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  whnf : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    (coreKnotI mode fe₁ F).whnf d e s =
      (coreKnotI mode fe₂ F).whnf d e s ∧
    (∀ r s', (coreKnotI mode fe₁ F).whnf d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  infer : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    (coreKnotI mode fe₁ F).infer d e s =
      (coreKnotI mode fe₂ F).infer d e s ∧
    (∀ r s', (coreKnotI mode fe₁ F).infer d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  inferIO : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    (coreKnotI mode fe₁ F).inferIO d e s =
      (coreKnotI mode fe₂ F).inferIO d e s ∧
    (∀ r s', (coreKnotI mode fe₁ F).inferIO d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  annotate : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    (coreKnotI mode fe₁ F).annotate d e s =
      (coreKnotI mode fe₂ F).annotate d e s ∧
    (∀ r s', (coreKnotI mode fe₁ F).annotate d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  defeq : ∀ (d : Nat) (a b : Expr md) (s : CState md),
    constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
    (coreKnotI mode fe₁ F).defeq d a b s =
      (coreKnotI mode fe₂ F).defeq d a b s ∧
    (∀ b' s', (coreKnotI mode fe₁ F).defeq d a b s = .ok (b', s') →
      StateClosed fe₁ s')

/-- Base case: at fuel `0`, every entry point immediately throws `"fuel exhausted"`. -/
theorem KnotExtAt.zero (mode : CheckMode) (fe₁ fe₂ : FEnv md) :
    KnotExtAt mode fe₁ fe₂ 0 where
  whnfCore _ _ _ _ _ _ := ⟨rfl, fun _ _ h => nomatch h⟩
  whnf _ _ _ _ _ := ⟨rfl, fun _ _ h => nomatch h⟩
  infer _ _ _ _ _ := ⟨rfl, fun _ _ h => nomatch h⟩
  inferIO _ _ _ _ _ := ⟨rfl, fun _ _ h => nomatch h⟩
  annotate _ _ _ _ _ := ⟨rfl, fun _ _ h => nomatch h⟩
  defeq _ _ _ _ _ _ _ := ⟨rfl, fun _ _ h => nomatch h⟩

/-- `ensureSortI` agrees on `fe₁` vs `fe₂` and preserves `StateClosed fe₁`
under `KnotExtAt`. -/
theorem ensureSortI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    ensureSortI (coreKnotI mode fe₁ F) d e s =
      ensureSortI (coreKnotI mode fe₂ F) d e s ∧
    (∀ u s', ensureSortI (coreKnotI mode fe₁ F) d e s = .ok (u, s') →
      StateClosed fe₁ s') := by
  unfold ensureSortI
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  obtain ⟨hwEq, hwCl⟩ := ih.whnf d e s he hs
  rw [hwEq]
  refine ⟨rfl, fun u s' hrun => ?_⟩
  cases hw : (coreKnotI mode fe₂ F).whnf d e s with
  | error err => rw [hw] at hrun; exact nomatch hrun
  | ok p =>
    obtain ⟨w, s₁⟩ := p
    rw [hw] at hrun
    have hs₁ := (hwCl w s₁ (hwEq.trans hw)).2
    cases w with
    | sort u' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact hs₁
    | _ => exact nomatch hrun

end Ix.Kernel.Cached
