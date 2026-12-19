import IxCC.Cfg.Rc.PtrEq
import IxCC.Fir.Proof.Shape
import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap
import IxCC.Sem.Forall2

/-! # Zero-TCB Soundness of `IxCC.Cfg.Rc.PtrEq` Reflexivity Checker (`IxCC.Cfg.Rc.Proof.PtrEqReflect`)

Proves that every reflexive equality function accepted by
`IxCC.Cfg.Rc.PtrEq.checkReflEqProgramCtorBounded` evaluates to `true` on key-equivalent inputs
within the explicit linear FIR clock budget `ptrSlopeOf * ctorDepth v₁ + ptrSlackOf`, and that
when `programCtorsTableOk F = true`, the returned `CtorInfo` matches `F.ctorInfo?` verbatim
(`evalCall_refl_exact`).

Self-contained inside `IxCC` with zero `IxCCAiur` imports and standard axioms only
(`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.PtrEq

open IxCC.Fir IxCC.Key IxCC.Shape IxCC.Fir.Shape

/-! ## 0. Local FIR Monotonicity, Map Lookup, Primitive & `nodupNat` Helpers -/

namespace FirFacts

theorem eval_mono (P : Fir.Program) {k k' : Nat} {ρ : Fir.Env} {J : List Fir.JEntry}
    {c : Fir.Code} {v : Fir.Val} (hok : Fir.eval P k ρ J c = .ok v) (hk : k ≤ k') :
    Fir.eval P k' ρ J c = .ok v :=
  (Fir.eval_agrees P k k' hk ρ J c (by rw [hok]; intro h; cases h)).trans hok

theorem evalCall_mono (P : Fir.Program) {k k' : Nat} {f : Fir.FunId} {vs : List Fir.Val}
    {v : Fir.Val} (hok : Fir.evalCall P k f vs = .ok v) (hk : k ≤ k') :
    Fir.evalCall P k' f vs = .ok v :=
  (Fir.evalCall_agrees P hk f vs (by rw [hok]; intro h; cases h)).trans hok

theorem eval_stuck_mono (P : Fir.Program) {k k' : Nat} {ρ : Fir.Env} {J : List Fir.JEntry}
    {c : Fir.Code} (hs : Fir.eval P k ρ J c = .stuck) (hk : k ≤ k') :
    Fir.eval P k' ρ J c = .stuck :=
  (Fir.eval_agrees P k k' hk ρ J c (by rw [hs]; intro h; cases h)).trans hs

theorem evalCall_stuck_mono (P : Fir.Program) {k k' : Nat} {f : Fir.FunId} {vs : List Fir.Val}
    (hs : Fir.evalCall P k f vs = .stuck) (hk : k ≤ k') :
    Fir.evalCall P k' f vs = .stuck :=
  (Fir.evalCall_agrees P hk f vs (by rw [hs]; intro h; cases h)).trans hs

theorem get?_insert_ne {α : Type} (m : IxCC.Src.NatMap α) {k k' : Nat} (x : α) (hne : k ≠ k') :
    (m.insert k x).get? k' = m.get? k' :=
  IxCC.Src.NatMap.get?_insert_ne m x (Ne.symm hne)

@[simp] theorem sem_natBeq (a b : Nat) :
    IxCC.Lam.Prim.sem .natBeq [a, b] = some (.bool (a == b)) := rfl

@[simp] theorem sem_natBle (a b : Nat) :
    IxCC.Lam.Prim.sem .natBle [a, b] = some (.bool (decide (a ≤ b))) := rfl

@[simp] theorem sem_natBlt (a b : Nat) :
    IxCC.Lam.Prim.sem .natBlt [a, b] = some (.bool (decide (a < b))) := rfl

end FirFacts

private theorem _root_.Nat.le.trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

private theorem _root_.IxCC.Sem.Forall2.length_eq {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : IxCC.Sem.Forall2 R xs ys) : xs.length = ys.length :=
  h.length

private theorem mem_zip_of_getElem {α β : Type} :
    ∀ {xs : List α} {ys : List β} {i : Nat} (hx : i < xs.length) (hy : i < ys.length),
      (xs[i], ys[i]) ∈ xs.zip ys
  | _ :: _, _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: _, _ :: _, _i + 1, hx, hy =>
    List.mem_cons_of_mem _ (mem_zip_of_getElem (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy))

theorem nodupNat_iff : ∀ {xs : List Nat}, nodupNat xs = true ↔ xs.Nodup
  | [] => by simp [nodupNat]
  | x :: xs => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, nodupNat_iff]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨fun hmem => ?_, hn⟩
      have : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [hc] at this; cases this
    · rintro ⟨hnm, hn⟩
      refine ⟨?_, hn⟩
      cases hc : xs.contains x with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hnm

def checkReflFun (P : Fir.Program) (cert : ShapeCert) (cands : List PtrEqCand)
    (cand : PtrEqCand) : Bool :=
  (checkReflFunAux true P cert cands cand).isSome

def checkReflEqProgram (P : Fir.Program) (cert : ShapeCert) (cands : List PtrEqCand) : Bool :=
  cands.all (checkReflFun P cert cands)

/-! ## 1. Value Equivalence up to Constructor Metadata (`FirValKeyEq`) & Depth -/

/-- Structural equivalence of `Fir.Val` values observing only constructor keys
(not `CtorInfo.tag`/`nobj`/`nscalar`/`fieldKinds`), literals, and erased values. -/
inductive FirValKeyEq : Fir.Val → Fir.Val → Prop where
  | erased : FirValKeyEq .erased .erased
  | lit (l : IxCC.Lam.Lit) : FirValKeyEq (.lit l) (.lit l)
  | ctor {c₁ c₂ : Fir.CtorInfo} {fs₁ fs₂ : List Fir.Val}
      (hkey : c₁.key = c₂.key)
      (hfs : IxCC.Sem.Forall2 FirValKeyEq fs₁ fs₂) :
      FirValKeyEq (.ctor c₁ fs₁) (.ctor c₂ fs₂)

theorem FirValKeyEq.refl : ∀ (v : Fir.Val), FirValKeyEq v v
  | .erased => .erased
  | .lit l => .lit l
  | .ctor _ fs => .ctor rfl (aux fs)
where
  aux : ∀ (fs : List Fir.Val), IxCC.Sem.Forall2 FirValKeyEq fs fs
    | [] => .nil
    | v :: vs => .cons (FirValKeyEq.refl v) (aux vs)

theorem FirValKeyEq.symm {u v : Fir.Val} (h : FirValKeyEq u v) : FirValKeyEq v u := by
  induction h using FirValKeyEq.rec
    (motive_2 := fun xs ys _ => IxCC.Sem.Forall2 FirValKeyEq ys xs) with
  | erased => exact .erased
  | lit l => exact .lit l
  | ctor hkey _ ih => exact .ctor hkey.symm ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

mutual

theorem FirValKeyEq.trans : ∀ {u v w : Fir.Val}, FirValKeyEq u v → FirValKeyEq v w → FirValKeyEq u w
  | _, _, _, .erased, .erased => .erased
  | _, _, _, .lit l, .lit _ => .lit l
  | _, _, _, .ctor h1 fs1, .ctor h2 fs2 => .ctor (h1.trans h2) (FirValKeyEq.transList fs1 fs2)

theorem FirValKeyEq.transList :
    ∀ {xs ys zs : List Fir.Val},
      IxCC.Sem.Forall2 FirValKeyEq xs ys → IxCC.Sem.Forall2 FirValKeyEq ys zs → IxCC.Sem.Forall2 FirValKeyEq xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons (FirValKeyEq.trans h1 h2) (FirValKeyEq.transList t1 t2)

end

theorem FirValKeyEq.asCtor_eq {K : IxCC.Lam.Known} {v₁ v₂ : Fir.Val} {k : CtorKey}
    {fs₁ : List Fir.Val} (heq : FirValKeyEq v₁ v₂) (ha : v₁.asCtor K = some (k, fs₁)) :
    ∃ fs₂, v₂.asCtor K = some (k, fs₂) ∧ IxCC.Sem.Forall2 FirValKeyEq fs₁ fs₂ := by
  cases heq with
  | erased => simp [Fir.Val.asCtor] at ha
  | lit l => exact ⟨fs₁, ha, FirValKeyEq.refl.aux fs₁⟩
  | ctor hkey hfs =>
    simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at ha ⊢
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨_, ⟨hkey.symm, rfl⟩, hfs⟩

theorem FirValKeyEq.asCtor_none {K : IxCC.Lam.Known} {v₁ v₂ : Fir.Val}
    (heq : FirValKeyEq v₁ v₂) (ha : v₁.asCtor K = none) :
    v₂.asCtor K = none := by
  cases h2 : v₂.asCtor K with
  | none => rfl
  | some p =>
    obtain ⟨_, h1, _⟩ := heq.symm.asCtor_eq h2
    rw [ha] at h1; cases h1

theorem FirValKeyEq.asArr_eq {v₁ v₂ : Fir.Val} {xs₁ : List Fir.Val}
    (heq : FirValKeyEq v₁ v₂) (ha : v₁.asArr = some xs₁) :
    ∃ xs₂, v₂.asArr = some xs₂ ∧ IxCC.Sem.Forall2 FirValKeyEq xs₁ xs₂ := by
  cases heq with
  | erased | lit _ => simp [Fir.Val.asArr] at ha
  | ctor hkey hfs =>
    simp only [Fir.Val.asArr] at ha ⊢
    split at ha
    · rename_i hk1
      simp only [Option.some.injEq] at ha; subst ha
      have hk2 : _ = CtorKey.arr := hkey.symm.trans hk1
      simp only [hk2, ↓reduceIte]
      exact ⟨_, rfl, hfs⟩
    · cases ha

theorem FirValKeyEq.asArr_none {v₁ v₂ : Fir.Val}
    (heq : FirValKeyEq v₁ v₂) (ha : v₁.asArr = none) :
    v₂.asArr = none := by
  cases h2 : v₂.asArr with
  | none => rfl
  | some xs₂ =>
    obtain ⟨_, h1, _⟩ := heq.symm.asArr_eq h2
    rw [ha] at h1; cases h1

theorem FirValKeyEq.ofList {nilC consC : Fir.CtorInfo} :
    ∀ {xs₁ xs₂ : List Fir.Val},
      IxCC.Sem.Forall2 FirValKeyEq xs₁ xs₂ →
      FirValKeyEq (Fir.Val.ofList nilC consC xs₁) (Fir.Val.ofList nilC consC xs₂)
  | _, _, .nil => .ctor rfl .nil
  | _, _, .cons h1 h2 => .ctor rfl (.cons h1 (.cons (FirValKeyEq.ofList h2) .nil))

mutual

/-- Metadata-invariant structural depth of a `Fir.Val` (strictly decreases under
both constructor field projection and `Nat.succ` peeling). -/
def valDepth : Fir.Val → Nat
  | .erased => 0
  | .lit (.nat n) => n
  | .lit (.str _) => 0
  | .ctor _ fs => 1 + valDepthList fs

def valDepthList : List Fir.Val → Nat
  | [] => 0
  | v :: vs => max (valDepth v) (valDepthList vs)

end

theorem valDepth_eq_of_keyEq {v₁ v₂ : Fir.Val} (h : FirValKeyEq v₁ v₂) :
    valDepth v₁ = valDepth v₂ := by
  induction h using FirValKeyEq.rec
    (motive_2 := fun xs ys _ => valDepthList xs = valDepthList ys) with
  | erased => rfl
  | lit _ => rfl
  | ctor _ _ ih => simp [valDepth, ih]
  | nil => rfl
  | cons _ _ ih1 ih2 => simp [valDepthList, ih1, ih2]

private theorem valDepth_le_list :
    ∀ {fs : List Fir.Val} {i : Nat} {fi : Fir.Val},
      fs[i]? = some fi → valDepth fi ≤ valDepthList fs
  | [], _, _, h => by simp at h
  | v :: vs, 0, fi, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact Nat.le_max_left _ _
  | v :: vs, i + 1, fi, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := valDepth_le_list h
    simp only [valDepthList]
    omega

theorem valDepth_proj_lt {K : IxCC.Lam.Known} {v fi : Fir.Val} {k : CtorKey}
    {fs : List Fir.Val} {i : Nat}
    (ha : v.asCtor K = some (k, fs)) (hget : fs[i]? = some fi) :
    valDepth fi < valDepth v := by
  cases v with
  | erased => simp [Fir.Val.asCtor] at ha
  | lit l =>
    cases l with
    | str _ => simp [Fir.Val.asCtor] at ha
    | nat n =>
      cases n with
      | zero =>
        simp only [Fir.Val.asCtor] at ha
        cases hnz : K.natZero with
        | none => simp [hnz] at ha
        | some kz =>
          simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨_, rfl⟩ := ha; simp at hget
      | succ n =>
        simp only [Fir.Val.asCtor] at ha
        cases hns : K.natSucc with
        | none => simp [hns] at ha
        | some ks =>
          simp only [hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨_, rfl⟩ := ha
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget; simp [valDepth]
          | succ j => simp at hget
  | ctor c vs =>
    simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨_, rfl⟩ := ha
    have hle := valDepth_le_list hget
    simp only [valDepth]; omega

mutual

/-- Structural constructor depth of a `Fir.Val` (counting `.ctor` layers plus array length for
`.arr` constructors so both `Array.toList` and `Array.size` stay bounded by `ctorDepth`). -/
def ctorDepth : Fir.Val → Nat
  | .erased => 0
  | .lit _ => 0
  | .ctor c fs => (if c.key == .arr then fs.length else 0) + 1 + ctorDepthList fs

def ctorDepthList : List Fir.Val → Nat
  | [] => 0
  | v :: vs => Nat.max (ctorDepth v) (ctorDepthList vs)

end

theorem ctorDepth_eq_of_keyEq {v₁ v₂ : Fir.Val} (h : FirValKeyEq v₁ v₂) :
    ctorDepth v₁ = ctorDepth v₂ := by
  induction h using FirValKeyEq.rec
    (motive_2 := fun xs ys _ => xs.length = ys.length ∧ ctorDepthList xs = ctorDepthList ys) with
  | erased => rfl
  | lit _ => rfl
  | ctor hkey _ ih => simp [ctorDepth, hkey, ih.1, ih.2]
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih1 ih2 =>
    exact ⟨by simp [ih2.1], by simp [ctorDepthList, ih1, ih2.2]⟩

private theorem ctorDepth_le_list :
    ∀ {fs : List Fir.Val} {i : Nat} {fi : Fir.Val},
      fs[i]? = some fi → ctorDepth fi ≤ ctorDepthList fs
  | [], _, _, h => by simp at h
  | v :: vs, 0, fi, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact Nat.le_max_left _ _
  | v :: vs, i + 1, fi, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := ctorDepth_le_list h
    simp only [ctorDepthList]
    exact ih.trans (Nat.le_max_right _ _)

theorem ctorDepth_ctor_proj_lt {c : Fir.CtorInfo} {fs : List Fir.Val} {i : Nat} {fi : Fir.Val}
    (hget : fs[i]? = some fi) :
    ctorDepth fi < ctorDepth (.ctor c fs) := by
  have hle := ctorDepth_le_list hget
  simp only [ctorDepth]; omega

theorem ctorDepth_proj_le {K : IxCC.Lam.Known} {v fi : Fir.Val} {k : CtorKey}
    {fs : List Fir.Val} {i : Nat}
    (ha : v.asCtor K = some (k, fs)) (hget : fs[i]? = some fi) :
    ctorDepth fi ≤ ctorDepth v := by
  cases v with
  | erased => simp [Fir.Val.asCtor] at ha
  | lit l =>
    cases l with
    | str _ => simp [Fir.Val.asCtor] at ha
    | nat n =>
      cases n with
      | zero =>
        simp only [Fir.Val.asCtor] at ha
        cases hnz : K.natZero with
        | none => simp [hnz] at ha
        | some kz =>
          simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨_, rfl⟩ := ha; simp at hget
      | succ n =>
        simp only [Fir.Val.asCtor] at ha
        cases hns : K.natSucc with
        | none => simp [hns] at ha
        | some ks =>
          simp only [hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨_, rfl⟩ := ha
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget; simp [ctorDepth]
          | succ j => simp at hget
  | ctor c vs =>
    simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨_, rfl⟩ := ha
    exact Nat.le_of_lt (ctorDepth_ctor_proj_lt hget)

private theorem ctorDepthList_le_of_forall :
    ∀ {vs : List Fir.Val} {B : Nat},
      (∀ v ∈ vs, ctorDepth v ≤ B) → ctorDepthList vs ≤ B
  | [], _, _ => Nat.zero_le _
  | v :: vs, B, h => by
    have hv : ctorDepth v ≤ B := h v List.mem_cons_self
    have hvs : ctorDepthList vs ≤ B :=
      ctorDepthList_le_of_forall (fun w hw => h w (List.mem_cons_of_mem v hw))
    simp only [ctorDepthList]
    exact Nat.max_le.mpr ⟨hv, hvs⟩

private theorem ctorDepth_ofList_cons_le {nilC consC : Fir.CtorInfo} (hcons : consC.key ≠ .arr) :
    ∀ (x : Fir.Val) (xs : List Fir.Val),
      ctorDepth (Fir.Val.ofList nilC consC (x :: xs)) ≤
        (x :: xs).length + Nat.max 1 (ctorDepthList (x :: xs))
  | x, [] => by
    have hcb : (consC.key == .arr) = false := beq_eq_false_iff_ne.mpr hcons
    simp only [Fir.Val.ofList, ctorDepth, hcb, Bool.false_eq_true, ↓reduceIte, ite_self,
      ctorDepthList, List.length_nil, List.length_singleton, Nat.zero_add, Nat.add_zero]
    exact Nat.add_le_add_left
      (Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.zero_le _⟩⟩) 1
  | x, y :: rest => by
    have ih := ctorDepth_ofList_cons_le (nilC := nilC) hcons y rest
    have hcb : (consC.key == .arr) = false := beq_eq_false_iff_ne.mpr hcons
    change ctorDepth (.ctor consC [x, Fir.Val.ofList nilC consC (y :: rest)]) ≤
      (y :: rest).length + 1 + Nat.max 1 (Nat.max (ctorDepth x) (ctorDepthList (y :: rest)))
    simp only [ctorDepth, hcb, Bool.false_eq_true, ↓reduceIte, ctorDepthList, Nat.zero_add]
    have h0 : Nat.max (ctorDepth (Fir.Val.ofList nilC consC (y :: rest))) 0 ≤
        ctorDepth (Fir.Val.ofList nilC consC (y :: rest)) :=
      Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩
    have h1 : ctorDepth x ≤ Nat.max 1 (Nat.max (ctorDepth x) (Nat.max (ctorDepth y) (ctorDepthList rest))) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h2 : Nat.max 1 (Nat.max (ctorDepth y) (ctorDepthList rest)) ≤
        Nat.max 1 (Nat.max (ctorDepth x) (Nat.max (ctorDepth y) (ctorDepthList rest))) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
    have hm : Nat.max (ctorDepth x) (Nat.max (ctorDepth (Fir.Val.ofList nilC consC (y :: rest))) 0) ≤
        (y :: rest).length + Nat.max 1 (Nat.max (ctorDepth x) (Nat.max (ctorDepth y) (ctorDepthList rest))) :=
      Nat.max_le.mpr ⟨by omega, by simp only [ctorDepthList] at ih; omega⟩
    omega

theorem ctorDepth_ofList_le {nilC consC : Fir.CtorInfo} (hcons : consC.key ≠ .arr)
    (xs : List Fir.Val) :
    ctorDepth (Fir.Val.ofList nilC consC xs) ≤ xs.length + 1 + ctorDepthList xs := by
  cases xs with
  | nil =>
    simp [Fir.Val.ofList, ctorDepth, ctorDepthList]
  | cons x rest =>
    have h := ctorDepth_ofList_cons_le (nilC := nilC) hcons x rest
    have hmax : Nat.max 1 (ctorDepthList (x :: rest)) ≤ 1 + ctorDepthList (x :: rest) :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega

theorem ctorDepth_ofList_le_arr {nilC consC : Fir.CtorInfo} {v : Fir.Val} {xs : List Fir.Val}
    (hcons : consC.key ≠ .arr) (ha : v.asArr = some xs) :
    ctorDepth (Fir.Val.ofList nilC consC xs) ≤ ctorDepth v := by
  cases v with
  | erased | lit _ => simp [Fir.Val.asArr] at ha
  | ctor c fs =>
    simp only [Fir.Val.asArr] at ha
    split at ha
    · rename_i hk
      simp only [Option.some.injEq] at ha; subst ha
      have hle := ctorDepth_ofList_le (nilC := nilC) hcons fs
      simp only [ctorDepth, hk, beq_self_eq_true, ↓reduceIte]
      exact hle
    · cases ha

theorem arrSize_lt_ctorDepth {v : Fir.Val} {xs : List Fir.Val} (ha : v.asArr = some xs) :
    xs.length < ctorDepth v := by
  cases v with
  | erased | lit _ => simp [Fir.Val.asArr] at ha
  | ctor c fs =>
    simp only [Fir.Val.asArr] at ha
    split at ha
    · rename_i hk
      simp only [Option.some.injEq] at ha; subst ha
      simp only [ctorDepth, hk, beq_self_eq_true, ↓reduceIte]
      omega
    · cases ha

/-- Parameterized depth measure: `valDepth` when `allowNatRec = true`, `ctorDepth` when
`allowNatRec = false`. -/
def depthOf (allowNatRec : Bool) (v : Fir.Val) : Nat :=
  if allowNatRec then valDepth v else ctorDepth v

theorem depthOf_eq_of_keyEq {allowNatRec : Bool} {v₁ v₂ : Fir.Val} (h : FirValKeyEq v₁ v₂) :
    depthOf allowNatRec v₁ = depthOf allowNatRec v₂ := by
  cases allowNatRec <;> simp [depthOf, valDepth_eq_of_keyEq h, ctorDepth_eq_of_keyEq h]

private theorem checkAllBudget_mem {α : Type} {f : α → Option (Nat × Nat)} :
    ∀ {xs : List α} {B : Nat × Nat},
      checkAllBudget f xs = some B →
      ∀ {x : α}, x ∈ xs → ∃ bx, f x = some bx ∧ bx.1 ≤ B.1 ∧ bx.2 ≤ B.2
  | [], _, _, _, hx => by cases hx
  | y :: rest, B, h, x, hx => by
    simp only [checkAllBudget] at h
    cases hy : f y with
    | none => simp [hy] at h
    | some b1 =>
      cases hrest : checkAllBudget f rest with
      | none => simp [hy, hrest] at h
      | some b2 =>
        simp only [hy, hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨b1, hy, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
        · obtain ⟨bx, hfx, h1, h2⟩ := checkAllBudget_mem hrest htl
          exact ⟨bx, hfx, h1.trans (Nat.le_max_right _ _), h2.trans (Nat.le_max_right _ _)⟩

private theorem checkAllBudget_of_all_isSome {α : Type} {f : α → Option (Nat × Nat)} :
    ∀ {xs : List α}, xs.all (fun x => (f x).isSome) = true → ∃ B, checkAllBudget f xs = some B
  | [], _ => ⟨(0, 0), rfl⟩
  | y :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hy : f y with
    | none => simp [hy] at h
    | some b1 =>
      obtain ⟨b2, hrest⟩ := checkAllBudget_of_all_isSome h.2
      exact ⟨mergeBudget b1 b2, by simp [checkAllBudget, hy, hrest]⟩

theorem evalAlts_of_findAlt {P : Fir.Program} {clock : Nat} {ρ : Env} {J : List JEntry}
    {k : CtorKey} {d : Option Code} {b : Code} :
    ∀ {alts : List Alt}, findAlt alts d k = some b →
      Fir.evalAlts P clock ρ J k alts d = Fir.eval P clock ρ J b
  | [], h => by
    simp only [findAlt] at h
    rw [Fir.evalAlts_nil, h]
  | .mk k' b' :: rest, h => by
    simp only [findAlt] at h
    rw [Fir.evalAlts_cons]
    by_cases heq : k' = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; simp
    · have hb : (k' == k) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      simp only [heq, ↓reduceIte]
      exact evalAlts_of_findAlt h

theorem evalAlts_of_findAlt_none {P : Fir.Program} {clock : Nat} {ρ : Env} {J : List JEntry}
    {k : CtorKey} :
    ∀ {alts : List Alt}, findAlt alts none k = none →
      Fir.evalAlts P clock ρ J k alts none = .stuck
  | [], _ => by rw [Fir.evalAlts_nil]
  | .mk k' b' :: rest, h => by
    simp only [findAlt] at h
    rw [Fir.evalAlts_cons]
    by_cases heq : k' = k
    · subst heq; simp at h
    · have hb : (k' == k) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      simp only [heq, ↓reduceIte]
      exact evalAlts_of_findAlt_none h

theorem mem_keys_of_findAlt_none_some {k : CtorKey} {arm : Code} :
    ∀ {alts : List Alt}, findAlt alts none k = some arm → k ∈ alts.map (·.key)
  | [], h => by simp [findAlt] at h
  | .mk k' b' :: rest, h => by
    simp only [findAlt] at h
    by_cases heq : k' = k
    · subst heq; exact List.mem_cons_self
    · have hb : (k' == k) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_keys_of_findAlt_none_some h)

private theorem codeOk_of_findAlt {P : Fir.Program} {cert : ShapeCert} {fsh : FunShapes}
    {alts : List Alt} {d : Option Code} {k : CtorKey} {arm : Code}
    (halts : AltsOk P cert fsh alts) (hd : OptOk P cert fsh d)
    (hfa : findAlt alts d k = some arm) : CodeOk P cert fsh arm := by
  induction alts with
  | nil =>
    simp only [findAlt] at hfa
    cases d with
    | none => cases hfa
    | some dc =>
      simp only [Option.some.injEq] at hfa; subst hfa
      cases hd with | present hdc => exact hdc
  | cons a rest ih =>
    cases a with
    | mk key body =>
      cases halts with
      | cons hbody hrest =>
        simp only [findAlt] at hfa
        by_cases heq : key = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfa
          subst hfa; exact hbody
        · have hb : (key == k) = false := beq_false_of_ne heq
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfa
          exact ih hrest hfa

private theorem evalCall_valOk {P : Fir.Program} {cert : ShapeCert} (hchk : Checked P cert)
    {g : FunId} {k : Nat} {vs : List Fir.Val} {rv : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params vs)
    (hcall : Fir.evalCall P k g vs = .ok rv) :
    ValOk cert arrEnc (cert.fn g).ret rv :=
  Fir.Proof.Shape.callSound hchk
    (fun _ _ _ _ _ _ hρ hc he => Fir.Proof.Shape.evalSound hchk hρ .nil hc he)
    hvs hcall

private theorem forall₂_getElem?_some {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, IxCC.Sem.Forall2 R xs ys →
      ∀ {i : Nat} {x : α} {y : β}, xs[i]? = some x → ys[i]? = some y → R x y
  | [], _, h, _, _, _, hx, _ => by cases h; simp at hx
  | _ :: xs, _, h, i, x, y, hx, hy => by
    cases h with
    | cons h1 h2 =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy; exact h1
      | succ i =>
        simp only [List.getElem?_cons_succ] at hx hy
        exact forall₂_getElem?_some h2 hx hy

private theorem evalRhs_wordToNat {P : Fir.Program} {ρ : Env} {w : IxCC.Src.Width} {u : Var} {n : Nat}
    (hget : ρ.get? u = some (.lit (.nat n))) (hlt : n < w.size) :
    Fir.evalRhs P ρ (.prim (.word w .toNat) [.var u]) = .ok (.lit (.nat n)) := by
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult, Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity, IxCC.Src.WordOp.isDecision,
    IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, hlt]

private theorem evalRhs_wordToNat_cases {P : Fir.Program} {ρ : Env} {w : IxCC.Src.Width} {u : Var}
    {vu : Fir.Val} (hget : ρ.get? u = some vu) :
    (∃ n, vu = .lit (.nat n) ∧ n < w.size ∧
      Fir.evalRhs P ρ (.prim (.word w .toNat) [.var u]) = .ok (.lit (.nat n))) ∨
    Fir.evalRhs P ρ (.prim (.word w .toNat) [.var u]) = .stuck := by
  cases vu with
  | erased | ctor _ _ =>
    right
    rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
    simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult, Fir.natArgs, Fir.arrResult]
  | lit l =>
    cases l with
    | str _ =>
      right
      rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
      simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult, Fir.natArgs, Fir.arrResult]
    | nat n =>
      by_cases hlt : n < w.size
      · left; exact ⟨n, rfl, hlt, evalRhs_wordToNat hget hlt⟩
      · right
        rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
        simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult, Fir.natArgs,
          IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity, IxCC.Src.WordOp.isDecision,
          hlt, Fir.arrResult]

private theorem evalRhs_wordToNat_stuck_of_keyEq {P : Fir.Program} {ρ₁ ρ₂ : Env}
    {w : IxCC.Src.Width} {u : Var} {v₁ v₂ : Fir.Val}
    (hg1 : ρ₁.get? u = some v₁) (hg2 : ρ₂.get? u = some v₂) (heq : FirValKeyEq v₁ v₂)
    (hs1 : Fir.evalRhs P ρ₁ (.prim (.word w .toNat) [.var u]) = .stuck) :
    Fir.evalRhs P ρ₂ (.prim (.word w .toNat) [.var u]) = .stuck := by
  rcases evalRhs_wordToNat_cases (P := P) (w := w) hg2 with ⟨n, rfl, hlt, _⟩ | hs2
  · cases heq
    have hok := evalRhs_wordToNat (P := P) hg1 hlt
    rw [hs1] at hok; cases hok
  · exact hs2

private theorem evalRhs_arrSize_ok {P : Fir.Program} {ρ : Env} {u : Var} {v : Fir.Val}
    {xs : List Fir.Val} (hget : ρ.get? u = some v) (ha : v.asArr = some xs) :
    Fir.evalRhs P ρ (.prim (.arr .size) [.var u]) = .ok (.lit (.nat xs.length)) := by
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult_arr, IxCC.Src.ArrOp.eval,
    Fir.modelOf, ha]

private theorem evalRhs_arrSize_stuck {P : Fir.Program} {ρ : Env} {u : Var} {v : Fir.Val}
    (hget : ρ.get? u = some v) (ha : v.asArr = none) :
    Fir.evalRhs P ρ (.prim (.arr .size) [.var u]) = .stuck := by
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult_arr, IxCC.Src.ArrOp.eval,
    Fir.modelOf, ha]

private theorem evalRhs_arrToList_ok {P : Fir.Program} {ρ : Env} {u : Var} {v : Fir.Val}
    {xs : List Fir.Val} {nilC consC : Fir.CtorInfo}
    (hget : ρ.get? u = some v) (ha : v.asArr = some xs)
    (hlc : Fir.listCtors P.ctors P.known = some (nilC, consC)) :
    Fir.evalRhs P ρ (.prim (.arr .toList) [.var u]) = .ok (Fir.Val.ofList nilC consC xs) := by
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult_arr, IxCC.Src.ArrOp.eval,
    Fir.modelOf, ha, hlc]

private theorem evalRhs_arrToList_stuck {P : Fir.Program} {ρ : Env} {u : Var} {v : Fir.Val}
    (hget : ρ.get? u = some v) (ha : v.asArr = none) :
    Fir.evalRhs P ρ (.prim (.arr .toList) [.var u]) = .stuck := by
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp [Fir.Arg.eval, hget, Sem.Result.ofOption, Fir.primResult_arr, IxCC.Src.ArrOp.eval,
    Fir.modelOf, ha]

private theorem bindAll_get?_mem_core {ρ : Env} :
    ∀ {ps : List Var} {vs : List Fir.Val} {p : Var} {v : Fir.Val},
      ps.Nodup → ps.length = vs.length → (p, v) ∈ ps.zip vs →
      (Fir.bindAll ρ ps vs).get? p = some v
  | [], _, _, _, _, _, hmem => by simp at hmem
  | q :: qs, [], _, _, _, hlen, _ => by simp at hlen
  | q :: qs, w :: ws, p, v, hnd, hlen, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hmem
    simp only [Fir.bindAll]
    rcases hmem with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hnot : ∀ (ρ' : Env) (l : List Var) (ws' : List Fir.Val),
          p ∉ l → (Fir.bindAll ρ' l ws').get? p = ρ'.get? p := by
        intro ρ' l; induction l generalizing ρ' with
        | nil => intro ws' _; cases ws' <;> rfl
        | cons x xs ih =>
          intro ws' hni
          cases ws' with
          | nil => rfl
          | cons y ys =>
            simp only [Fir.bindAll]
            rw [ih _ ys (fun hm => hni (List.mem_cons_of_mem _ hm))]
            exact FirFacts.get?_insert_ne ρ' y (fun heq => hni (heq ▸ List.mem_cons_self))
      rw [hnot _ qs ws hnd.1, Src.NatMap.get?_insert_self]
    · exact bindAll_get?_mem_core hnd.2 (by simp at hlen; exact hlen) htl

private theorem bindAll_get?_not_mem {ρ : Env} :
    ∀ {ps : List Var} {vs : List Fir.Val} {x : Var},
      x ∉ ps → (Fir.bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _ => by cases ‹List Fir.Val› <;> rfl
  | p :: ps, [], _, _ => rfl
  | p :: ps, v :: vs, x, hni => by
    simp only [Fir.bindAll]
    rw [bindAll_get?_not_mem (fun hm => hni (List.mem_cons_of_mem _ hm))]
    exact FirFacts.get?_insert_ne ρ v (fun heq => hni (heq ▸ List.mem_cons_self))

theorem eval_checkConstCtorCode {P : Fir.Program} {clock : Nat} {ρ : Env} {J : List JEntry}
    {tc : CtorKey} {c : Code} (h : checkConstCtorCode tc c = true) :
    ∃ ci, Fir.eval P clock ρ J c = .ok (.ctor ci []) ∧ ci.key = tc := by
  cases c with
  | bind z r k =>
    cases r with
    | ctor ci as =>
      cases as with
      | nil =>
        cases k with
        | ret a =>
          cases a with
          | var z' =>
            simp only [checkConstCtorCode, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, hkey⟩, har⟩ := h
            refine ⟨ci, ?_, hkey⟩
            rw [Fir.eval_bind_ctor]
            simp [Fir.evalRhs_ctor, Fir.evalArgs_nil, har, Sem.Result.ofOption,
              Fir.eval_ret, Fir.Arg.eval, Src.NatMap.get?_insert_self]
          | lit _ | erased => simp [checkConstCtorCode] at h
        | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap => simp [checkConstCtorCode] at h
      | cons _ _ => simp [checkConstCtorCode] at h
    | arg _ | proj _ _ _ | prim _ _ | call _ _ => simp [checkConstCtorCode] at h
  | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap => simp [checkConstCtorCode] at h

theorem valOk_asCtor_mem_shapeCtorKeys {P : Fir.Program} {cert : ShapeCert} {σ : Shape}
    {ks : List CtorKey} {v : Fir.Val}
    (hks : shapeCtorKeys? cert σ = some ks)
    (hok : ValOk cert arrEnc σ v) :
    ∃ k fs, v.asCtor P.known = some (k, fs) ∧ k ∈ ks := by
  cases σ with
  | data d =>
    simp only [shapeCtorKeys?] at hks
    cases hd : cert.data? d with
    | none => simp [hd] at hks
    | some D =>
      simp only [hd, Option.map_some, Option.some.injEq] at hks; subst hks
      cases hok with
      | data hd' hc _ =>
        rw [hd, Option.some.injEq] at hd'; subst hd'
        exact ⟨_, _, rfl, List.mem_map.mpr ⟨(_, _), hc, rfl⟩⟩
  | «enum» ind =>
    simp only [shapeCtorKeys?] at hks
    cases hok with
    | «enum» he hc =>
      rw [hks, Option.some.injEq] at he; subst he
      exact ⟨_, _, rfl, hc⟩
  | any | irr | nat | natLt _ | word _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [shapeCtorKeys?] at hks

private theorem valsOk_length {cert : ShapeCert} :
    ∀ {σs : List Shape} {vs : List Fir.Val},
      ValsOk cert arrEnc σs vs → vs.length = σs.length
  | _, _, .nil => rfl
  | _, _, .cons _ tl => congrArg Nat.succ (valsOk_length tl)

private theorem projInBoundsCoreAux_eval {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {bound : List Var} {kc : List (Var × CtorKey)}
    {x : Var} {c : CtorKey} {i : Nat}
    (hwf : cert.WF) (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hBound : ∀ y ∈ bound, ∃ vy, ρ.get? y = some vy)
    (hKc : ∀ p ∈ kc, ∃ vx fs, ρ.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs))
    (hpb : projInBoundsCoreAux allowNatRec P cert fsh bound kc x c i = true) :
    ∃ vx fs vz, ρ.get? x = some vx ∧ vx.asCtor P.known = some (c, fs) ∧
      fs[i]? = some vz ∧ Fir.evalRhs P ρ (.proj x c i) = .ok vz ∧
      depthOf allowNatRec vz < depthOf allowNatRec vx ∧
      ctorDepth vz ≤ ctorDepth vx := by
  unfold projInBoundsCoreAux at hpb
  cases hbx : bound.contains x with
  | false => simp only [hbx, Bool.not_false, ↓reduceIte] at hpb; cases hpb
  | true =>
    simp only [hbx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpb
    obtain ⟨vx, hgetx⟩ := hBound x (List.contains_iff_mem.mp hbx)
    have hvxOk : ValOk cert arrEnc (fsh.var x) vx := hEnvOk x vx hgetx
    cases hσ : fsh.var x with
    | data dx =>
      simp only [hσ] at hpb hvxOk
      cases hd : cert.data? dx with
      | none => simp [hd] at hpb
      | some D =>
        simp only [hd] at hpb
        cases hfind : D.ctors.find? (·.1 == c) with
        | none => simp [hfind] at hpb
        | some kfl =>
          rcases kfl with ⟨k', fl⟩
          simp only [hfind, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            List.any_eq_true, beq_iff_eq] at hpb
          obtain ⟨hiLt, hCtorProof⟩ := hpb
          have hk'Eq : k' = c := beq_iff_eq.mp (by simpa using List.find?_some hfind)
          have hflMem : (c, fl) ∈ D.ctors := hk'Eq ▸ List.mem_of_find?_eq_some hfind
          cases hvxOk with
          | data hd' hcMem hfsOk =>
            rename_i D' cInfo fl' fs
            rw [hd, Option.some.injEq] at hd'; subst hd'
            have hckEq : cInfo.key = c := by
              rcases hCtorProof with ⟨p, hpMem, hpx, hpc⟩ | hlen1
              · obtain ⟨vx', fs', hgetx', hasx'⟩ := hKc p hpMem
                rw [hpx, hgetx, Option.some.injEq] at hgetx'; subst hgetx'
                simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasx'
                exact hasx'.1.trans hpc
              · cases hctors : D.ctors with
                | nil => simp [hctors] at hlen1
                | cons a rest =>
                  cases rest with
                  | cons _ _ => simp [hctors] at hlen1
                  | nil =>
                    rw [hctors, List.mem_singleton] at hcMem hflMem
                    have h1 := congrArg Prod.fst hcMem
                    have h2 := congrArg Prod.fst hflMem
                    exact h1.trans h2.symm
            have hflEq : fl' = fl := hwf dx D hd c fl' fl (hckEq ▸ hcMem) hflMem
            subst hflEq
            have hfsLen : fs.length = fl'.length := valsOk_length hfsOk
            have hiFs : i < fs.length := hfsLen ▸ hiLt
            have hgetElem : fs[i]? = some fs[i] := List.getElem?_eq_getElem hiFs
            have hasCtor : (Fir.Val.ctor cInfo fs).asCtor P.known = some (c, fs) := by
              simp [Fir.Val.asCtor, hckEq]
            have hCtorLt : ctorDepth fs[i] < ctorDepth (.ctor cInfo fs) :=
              ctorDepth_ctor_proj_lt hgetElem
            have hDepLt : depthOf allowNatRec fs[i] < depthOf allowNatRec (.ctor cInfo fs) := by
              cases allowNatRec
              · exact hCtorLt
              · exact valDepth_proj_lt hasCtor hgetElem
            refine ⟨.ctor cInfo fs, fs, fs[i], hgetx, hasCtor, hgetElem, ?_, hDepLt,
              Nat.le_of_lt hCtorLt⟩
            rw [Fir.evalRhs_proj, hgetx]
            simp [Sem.Result.ofOption, Fir.projVal, Fir.Val.asCtor, hckEq, hgetElem]
    | nat | natLt _ | word _ =>
      simp only [hσ, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at hpb
      obtain ⟨⟨⟨⟨hAllow, ⟨p, hpMem, hpx, hpc⟩⟩, hns⟩, hnzNe⟩, rfl⟩ := hpb
      subst hAllow
      obtain ⟨vx', fs, hgetx', hasx'⟩ := hKc p hpMem
      rw [hpx, hgetx, Option.some.injEq] at hgetx'; subst hgetx'
      obtain ⟨n, hnEq⟩ : ∃ n, vx = .lit (.nat n) := by
        rw [hσ] at hvxOk
        cases hvxOk
        exact ⟨_, rfl⟩
      subst hnEq
      cases n with
      | zero =>
        simp only [Fir.Val.asCtor] at hasx'
        cases hnz : P.known.natZero with
        | none => simp [hnz] at hasx'
        | some kz =>
          simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasx'
          exact absurd (by rw [hnz, hasx'.1, hpc]) hnzNe
      | succ m =>
        simp only [Fir.Val.asCtor, hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasx'
        obtain ⟨_, rfl⟩ := hasx'
        refine ⟨.lit (.nat (m + 1)), [.lit (.nat m)], .lit (.nat m), hgetx,
          by simp [Fir.Val.asCtor, hns], rfl, ?_, by simp [depthOf, valDepth], by simp [ctorDepth]⟩
        rw [Fir.evalRhs_proj, hgetx]
        simp [Sem.Result.ofOption, Fir.projVal, Fir.Val.asCtor, hns]
    | any | irr | «enum» _ | «fn» _ _ | inter _ _ | arr _ _ =>
      simp [hσ] at hpb

private theorem projInBoundsCore_eval {P : Fir.Program} {cert : ShapeCert} {fsh : FunShapes}
    {ρ : Env} {bound : List Var} {kc : List (Var × CtorKey)} {x : Var} {c : CtorKey} {i : Nat}
    (hwf : cert.WF) (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hBound : ∀ y ∈ bound, ∃ vy, ρ.get? y = some vy)
    (hKc : ∀ p ∈ kc, ∃ vx fs, ρ.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs))
    (hpb : projInBoundsCore P cert fsh bound kc x c i = true) :
    ∃ vx fs vz, ρ.get? x = some vx ∧ vx.asCtor P.known = some (c, fs) ∧
      fs[i]? = some vz ∧ Fir.evalRhs P ρ (.proj x c i) = .ok vz := by
  obtain ⟨vx, fs, vz, h1, h2, h3, h4, _, _⟩ :=
    projInBoundsCoreAux_eval hwf hEnvOk hBound hKc hpb
  exact ⟨vx, fs, vz, h1, h2, h3, h4⟩

private theorem valOk_wordBound {cert : ShapeCert} {w : IxCC.Src.Width} {σ : Shape} {v : Fir.Val}
    (hb : isWordBoundShape w σ = true) (hok : ValOk cert arrEnc σ v) :
    ∃ n, v = .lit (.nat n) ∧ n < w.size := by
  cases σ with
  | word w' =>
    cases hok with
    | word hlt =>
      simp only [isWordBoundShape, decide_eq_true_eq] at hb
      exact ⟨_, rfl, Nat.lt_of_lt_of_le hlt hb⟩
  | natLt b =>
    cases hok with
    | natLt hlt =>
      simp only [isWordBoundShape, decide_eq_true_eq] at hb
      exact ⟨_, rfl, Nat.lt_of_lt_of_le hlt hb⟩
  | any | irr | nat | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [isWordBoundShape] at hb

private inductive UnaryJpSat (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes) (D : Nat) :
    List JEntry → List JEntry → UnaryJpEnv → Prop where
  | nil : UnaryJpSat P cert fsh D [] [] []
  | cons {j : JoinId} {ps : List Var} {b : Code} {bnd : List Var} {kc : List (Var × CtorKey)}
      {ρ₁0 ρ₂0 : Env} {J₁ J₂ : List JEntry} {ujps : UnaryJpEnv}
      (hbnd : ∀ x ∈ bnd, ∃ v₁ v₂, ρ₁0.get? x = some v₁ ∧ ρ₂0.get? x = some v₂ ∧
        FirValKeyEq v₁ v₂ ∧ ctorDepth v₁ ≤ D)
      (hkc : ∀ p ∈ kc, ∃ vx fs, ρ₁0.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs))
      (hEnvOk0 : EnvOk cert arrEnc fsh ρ₁0)
      (hParamsOk : ParamsOk fsh ps (fsh.join j))
      (hBodyOk : CodeOk P cert fsh b)
      (hrest : UnaryJpSat P cert fsh D J₁ J₂ ujps) :
      UnaryJpSat P cert fsh D
        ({ id := j, charged := false, env := ρ₁0, params := ps, body := b, isRec := false } :: J₁)
        ({ id := j, charged := false, env := ρ₂0, params := ps, body := b, isRec := false } :: J₂)
        ((j, ps, b, bnd, kc) :: ujps)

private theorem UnaryJpSat.weaken_D {P : Fir.Program} {cert : ShapeCert} {fsh : FunShapes}
    {D₁ D₂ : Nat} (hle : D₁ ≤ D₂) :
    ∀ {J₁ J₂ : List JEntry} {ujps : UnaryJpEnv},
      UnaryJpSat P cert fsh D₁ J₁ J₂ ujps →
      UnaryJpSat P cert fsh D₂ J₁ J₂ ujps
  | _, _, _, .nil => .nil
  | _, _, _, .cons hbnd hkc hEnvOk0 hParamsOk hBodyOk hrest =>
    .cons
      (fun x hx => by
        obtain ⟨v₁, v₂, h1, h2, hq, hd⟩ := hbnd x hx
        exact ⟨v₁, v₂, h1, h2, hq, hd.trans hle⟩)
      hkc hEnvOk0 hParamsOk hBodyOk (weaken_D hle hrest)

private theorem lookupUnaryJp_sound {P : Fir.Program} {cert : ShapeCert} {fsh : FunShapes} {D : Nat}
    {j : JoinId} {ps : List Var} {b : Code} {bnd : List Var} {kc : List (Var × CtorKey)}
    {restUjps : UnaryJpEnv} :
    ∀ {J₁ J₂ : List JEntry} {ujps : UnaryJpEnv},
      UnaryJpSat P cert fsh D J₁ J₂ ujps →
      lookupUnaryJp j ujps = some ((ps, b, bnd, kc), restUjps) →
      ∃ ρ₁0 ρ₂0 restJ₁ restJ₂,
        lookupJ j J₁ = some ({ id := j, charged := false, env := ρ₁0, params := ps, body := b, isRec := false }, restJ₁) ∧
        lookupJ j J₂ = some ({ id := j, charged := false, env := ρ₂0, params := ps, body := b, isRec := false }, restJ₂) ∧
        (∀ x ∈ bnd, ∃ v₁ v₂, ρ₁0.get? x = some v₁ ∧ ρ₂0.get? x = some v₂ ∧
          FirValKeyEq v₁ v₂ ∧ ctorDepth v₁ ≤ D) ∧
        (∀ p ∈ kc, ∃ vx fs, ρ₁0.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs)) ∧
        EnvOk cert arrEnc fsh ρ₁0 ∧
        ParamsOk fsh ps (fsh.join j) ∧
        CodeOk P cert fsh b ∧
        UnaryJpSat P cert fsh D restJ₁ restJ₂ restUjps
  | _, _, _, .nil, h => by simp [lookupUnaryJp] at h
  | _, _, _, .cons (j := j') hbnd hkc hEnvOk0 hParamsOk hBodyOk hrest, h => by
    simp only [lookupUnaryJp] at h
    by_cases heq : j' = j
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, _, _, _, by simp [lookupJ], by simp [lookupJ],
        hbnd, hkc, hEnvOk0, hParamsOk, hBodyOk, hrest⟩
    · have hb : (j' == j) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ρ₁0, ρ₂0, rJ₁, rJ₂, hl1, hl2, h1, h2, h3, h4, h5, h6⟩ := lookupUnaryJp_sound hrest h
      exact ⟨ρ₁0, ρ₂0, rJ₁, rJ₂, by simp [lookupJ, heq, hl1], by simp [lookupJ, heq, hl2],
        h1, h2, h3, h4, h5, h6⟩

private theorem evalArg_keyEq {ρ₁ ρ₂ : Env} {bnd : List Var} {D : Nat}
    (hbnd : ∀ x ∈ bnd, ∃ v₁ v₂, ρ₁.get? x = some v₁ ∧ ρ₂.get? x = some v₂ ∧
      FirValKeyEq v₁ v₂ ∧ ctorDepth v₁ ≤ D)
    {a : Arg} (hab : argBoundList bnd a = true) :
    ∃ v₁ v₂, a.eval ρ₁ = some v₁ ∧ a.eval ρ₂ = some v₂ ∧ FirValKeyEq v₁ v₂ ∧ ctorDepth v₁ ≤ D := by
  cases a with
  | var u =>
    simp only [argBoundList, List.contains_iff_mem] at hab
    exact hbnd u hab
  | lit l => exact ⟨.lit l, .lit l, rfl, rfl, .lit l, Nat.zero_le _⟩
  | erased => exact ⟨.erased, .erased, rfl, rfl, .erased, Nat.zero_le _⟩

private theorem evalArgs_keyEq {ρ₁ ρ₂ : Env} {bnd : List Var} {D : Nat}
    (hbnd : ∀ x ∈ bnd, ∃ v₁ v₂, ρ₁.get? x = some v₁ ∧ ρ₂.get? x = some v₂ ∧
      FirValKeyEq v₁ v₂ ∧ ctorDepth v₁ ≤ D) :
    ∀ {as : List Arg}, as.all (argBoundList bnd) = true →
      ∃ vs₁ vs₂, Fir.evalArgs ρ₁ as = some vs₁ ∧ Fir.evalArgs ρ₂ as = some vs₂ ∧
        IxCC.Sem.Forall2 FirValKeyEq vs₁ vs₂ ∧ vs₁.length = as.length ∧ vs₂.length = as.length ∧
        (∀ v ∈ vs₁, ctorDepth v ≤ D)
  | [], _ => ⟨[], [], rfl, rfl, .nil, rfl, rfl, fun _ h => by cases h⟩
  | a :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v₁, v₂, ha1, ha2, hkeq, hd1⟩ := evalArg_keyEq hbnd h.1
    obtain ⟨vs₁, vs₂, hr1, hr2, hfor, hl1, hl2, hds⟩ := evalArgs_keyEq hbnd h.2
    refine ⟨v₁ :: vs₁, v₂ :: vs₂, ?_, ?_, .cons hkeq hfor, by simp [hl1], by simp [hl2], ?_⟩
    · rw [Fir.evalArgs_cons]; simp [ha1, hr1]
    · rw [Fir.evalArgs_cons]; simp [ha2, hr2]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | htl
      · exact hd1
      · exact hds w htl

/-- `checkPureUnaryStats` never accepts a `Nat` comparison binding, so it never accepts the
bind of a `CodeOk.caseNatBound` shape. -/
private theorem checkPureUnaryStats_natBound {P : Fir.Program} {cert : ShapeCert} {fsh : FunShapes}
    {fuel : Nat} {ujps : UnaryJpEnv} {bnd : List Var} {kc : List (Var × CtorKey)}
    {z : Var} {op : Lam.Prim} {args : List Arg} {k : Code} {fact : NatBoundFact}
    (h : natBoundOfPrim op args = some fact) :
    checkPureUnaryStats P cert fsh (fuel + 1) ujps bnd kc (.bind z (.prim op args) k) = none := by
  unfold natBoundOfPrim at h
  split at h <;> (try cases h) <;> rfl

private theorem evalCode_pureUnaryStats_keyEq {P : Fir.Program} {cert : ShapeCert}
    (hchk : Checked P cert) :
    ∀ (fuel : Nat) (fsh : FunShapes) (ujps : UnaryJpEnv) (bnd : List Var)
      (kc : List (Var × CtorKey)) (c : Code) (D : Nat) (B : Nat × Nat)
      (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      checkPureUnaryStats P cert fsh fuel ujps bnd kc c = some B →
      EnvOk cert arrEnc fsh ρ₁ →
      CodeOk P cert fsh c →
      (∀ x ∈ bnd, ∃ v₁ v₂, ρ₁.get? x = some v₁ ∧ ρ₂.get? x = some v₂ ∧
        FirValKeyEq v₁ v₂ ∧ ctorDepth v₁ ≤ D) →
      (∀ p ∈ kc, ∃ vx fs, ρ₁.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs)) →
      UnaryJpSat P cert fsh D J₁ J₂ ujps →
      ∃ k, k ≤ B.1 ∧
        ((∃ r₁ r₂, ctorDepth r₁ ≤ D + B.2 ∧
            Fir.eval P k ρ₁ J₁ c = .ok r₁ ∧ Fir.eval P k ρ₂ J₂ c = .ok r₂ ∧ FirValKeyEq r₁ r₂) ∨
         (Fir.eval P k ρ₁ J₁ c = .stuck ∧ Fir.eval P k ρ₂ J₂ c = .stuck)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [checkPureUnaryStats] at h
  | succ fuel ih =>
    intro fsh ujps bnd kc c D B ρ₁ ρ₂ J₁ J₂ hpu hEnvOk hCodeOk hbnd hkc hujps
    have hInsertBnd : ∀ (D' : Nat), D ≤ D' →
        ∀ (z : Var) (v₁ v₂ : Fir.Val), FirValKeyEq v₁ v₂ → ctorDepth v₁ ≤ D' →
        ∀ x ∈ z :: bnd.filter (· != z),
          ∃ w₁ w₂, (ρ₁.insert z v₁).get? x = some w₁ ∧
            (ρ₂.insert z v₂).get? x = some w₂ ∧ FirValKeyEq w₁ w₂ ∧ ctorDepth w₁ ≤ D' := by
      intro D' hDD z v₁ v₂ hkeq hdv x hx
      simp only [List.mem_cons, List.mem_filter, bne_iff_ne] at hx
      rcases hx with rfl | ⟨hm, hne⟩
      · exact ⟨v₁, v₂, Src.NatMap.get?_insert_self _ _ _, Src.NatMap.get?_insert_self _ _ _, hkeq, hdv⟩
      · obtain ⟨w₁, w₂, h1, h2, hq, hdw⟩ := hbnd x hm
        exact ⟨w₁, w₂, by rw [FirFacts.get?_insert_ne _ _ (Ne.symm hne)]; exact h1,
          by rw [FirFacts.get?_insert_ne _ _ (Ne.symm hne)]; exact h2, hq, hdw.trans hDD⟩
    have hInsertKc : ∀ (z : Var) (v₁ : Fir.Val),
        ∀ p ∈ kc.filter (·.1 != z),
          ∃ vx fs, (ρ₁.insert z v₁).get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs) := by
      intro z v₁ p hp
      simp only [List.mem_filter, bne_iff_ne] at hp
      obtain ⟨vx, fs, hg, has⟩ := hkc p hp.1
      exact ⟨vx, fs, by rw [FirFacts.get?_insert_ne _ _ (Ne.symm hp.2)]; exact hg, has⟩
    cases c with
    | trap => simp [checkPureUnaryStats] at hpu
    | ret a =>
      simp only [checkPureUnaryStats] at hpu
      split at hpu
      · rename_i hab
        simp only [Option.some.injEq] at hpu; subst hpu
        obtain ⟨v₁, v₂, ha1, ha2, hkeq, hdv⟩ := evalArg_keyEq hbnd hab
        refine ⟨0, Nat.le_refl _, .inl ⟨v₁, v₂, by omega, ?_, ?_, hkeq⟩⟩
        · rw [Fir.eval_ret]; simp [ha1, Sem.Result.ofOption]
        · rw [Fir.eval_ret]; simp [ha2, Sem.Result.ofOption]
      · cases hpu
    | jp j ps isRec b k =>
      simp only [checkPureUnaryStats] at hpu
      cases isRec with
      | true => simp at hpu
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpu
        cases hCodeOk with
        | jp hpsOk hbodyOk hkOk =>
          obtain ⟨clock, hclk, hres⟩ :=
            ih fsh ((j, ps, b, bnd, kc) :: ujps) bnd kc k D B ρ₁ ρ₂ _ _ hpu hEnvOk hkOk hbnd hkc
              (.cons hbnd hkc hEnvOk hpsOk hbodyOk hujps)
          refine ⟨clock, hclk, ?_⟩
          rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hkeq⟩ | ⟨hs1, hs2⟩
          · exact .inl ⟨r₁, r₂, hdep, by rw [Fir.eval_jp]; exact ev1,
              by rw [Fir.eval_jp]; exact ev2, hkeq⟩
          · exact .inr ⟨by rw [Fir.eval_jp]; exact hs1, by rw [Fir.eval_jp]; exact hs2⟩
    | jmp j as =>
      simp only [checkPureUnaryStats] at hpu
      cases hlu : lookupUnaryJp j ujps with
      | none => simp [hlu] at hpu
      | some res =>
        rcases res with ⟨⟨ps, b, bnd0, kc0⟩, restUjps⟩
        simp only [hlu] at hpu
        split at hpu
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, nodupNat_iff] at hcond
          obtain ⟨⟨hlen, hnd⟩, hasBnd⟩ := hcond
          obtain ⟨ρ₁0, ρ₂0, restJ₁, restJ₂, hlJ1, hlJ2, hbnd0, hkc0, hEnvOk0, hParamsOk, hBodyOk, hrestU⟩ :=
            lookupUnaryJp_sound hujps hlu
          cases hCodeOk with
          | jmp hargsOk =>
            obtain ⟨vs₁, vs₂, hev1, hev2, hfor, hl1, hl2, hds⟩ := evalArgs_keyEq hbnd hasBnd
            have hpsVs1 : ps.length = vs₁.length := hlen.trans hl1.symm
            have hpsVs2 : ps.length = vs₂.length := hlen.trans hl2.symm
            have hEnvOk' : EnvOk cert arrEnc fsh (Fir.bindAll ρ₁0 ps vs₁) :=
              Fir.Proof.Shape.envOk_bindAll ps (fsh.join j) vs₁ ρ₁0 hEnvOk0 hParamsOk
                (Fir.Proof.Shape.argsSound hEnvOk as (fsh.join j) vs₁ hargsOk hev1)
            have hbnd' : ∀ x ∈ ps ++ bnd0.filter (fun v => !ps.contains v),
                ∃ w₁ w₂, (Fir.bindAll ρ₁0 ps vs₁).get? x = some w₁ ∧
                  (Fir.bindAll ρ₂0 ps vs₂).get? x = some w₂ ∧ FirValKeyEq w₁ w₂ ∧ ctorDepth w₁ ≤ D := by
              intro x hx
              simp only [List.mem_append, List.mem_filter, Bool.not_eq_true',
                List.contains_eq_mem, decide_eq_false_iff_not] at hx
              rcases hx with hIn | ⟨hOld, hNotIn⟩
              · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hIn
                have hi1 : i < vs₁.length := hpsVs1 ▸ hi
                have hi2 : i < vs₂.length := hpsVs2 ▸ hi
                have hz1 : (ps[i], vs₁[i]) ∈ ps.zip vs₁ := mem_zip_of_getElem hi hi1
                have hz2 : (ps[i], vs₂[i]) ∈ ps.zip vs₂ := mem_zip_of_getElem hi hi2
                exact ⟨vs₁[i], vs₂[i], bindAll_get?_mem_core hnd hpsVs1 hz1,
                  bindAll_get?_mem_core hnd hpsVs2 hz2,
                  forall₂_getElem?_some hfor (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2),
                  hds vs₁[i] (List.getElem_mem hi1)⟩
              · obtain ⟨w₁, w₂, g1, g2, hq, hdw⟩ := hbnd0 x hOld
                exact ⟨w₁, w₂, by rw [bindAll_get?_not_mem hNotIn]; exact g1,
                  by rw [bindAll_get?_not_mem hNotIn]; exact g2, hq, hdw⟩
            have hkc' : ∀ p ∈ kc0.filter (fun p => !ps.contains p.1),
                ∃ vx fs, (Fir.bindAll ρ₁0 ps vs₁).get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs) := by
              intro p hp
              simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not] at hp
              obtain ⟨vx, fs, g1, has⟩ := hkc0 p hp.1
              exact ⟨vx, fs, by rw [bindAll_get?_not_mem hp.2]; exact g1, has⟩
            obtain ⟨clock, hclk, hres⟩ :=
              ih fsh restUjps _ _ b D B (Fir.bindAll ρ₁0 ps vs₁) (Fir.bindAll ρ₂0 ps vs₂) restJ₁ restJ₂
                hpu hEnvOk' hBodyOk hbnd' hkc' hrestU
            refine ⟨clock, hclk, ?_⟩
            rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hkeq⟩ | ⟨hs1, hs2⟩
            · refine .inl ⟨r₁, r₂, hdep, ?_, ?_, hkeq⟩
              · rw [Fir.eval_jmp_of P clock ρ₁ J₁ hlJ1 hev1]
                simp [Fir.jumpTo, hpsVs1.symm, Fir.JEntry.after, ev1]
              · rw [Fir.eval_jmp_of P clock ρ₂ J₂ hlJ2 hev2]
                simp [Fir.jumpTo, hpsVs2.symm, Fir.JEntry.after, ev2]
            · refine .inr ⟨?_, ?_⟩
              · rw [Fir.eval_jmp_of P clock ρ₁ J₁ hlJ1 hev1]
                simp [Fir.jumpTo, hpsVs1.symm, Fir.JEntry.after, hs1]
              · rw [Fir.eval_jmp_of P clock ρ₂ J₂ hlJ2 hev2]
                simp [Fir.jumpTo, hpsVs2.symm, Fir.JEntry.after, hs2]
        · cases hpu
    | case x alts d =>
      simp only [checkPureUnaryStats] at hpu
      cases hbx : bnd.contains x with
      | false => simp only [hbx, Bool.not_false, ↓reduceIte] at hpu; cases hpu
      | true =>
        simp only [hbx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpu
        have hxMem : x ∈ bnd := List.contains_iff_mem.mp hbx
        cases hCodeOk with
        | case haltsOk hdOk =>
          obtain ⟨vx₁, vx₂, hg1, hg2, hxEq, _⟩ := hbnd x hxMem
          cases hfk : kc.find? (fun p => p.1 == x) with
          | some p =>
            have hpMem := List.mem_of_find?_eq_some hfk
            have hp1 : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hfk)
            rcases p with ⟨px, ck⟩
            simp only at hp1
            subst hp1
            simp only [hfk] at hpu
            obtain ⟨vx₁', fs₁, hg1', has1⟩ := hkc (px, ck) hpMem
            simp only at hg1' has1
            rw [hg1, Option.some.injEq] at hg1'; subst hg1'
            obtain ⟨fs₂, has2, _⟩ := hxEq.asCtor_eq has1
            cases hfa : findAlt alts d ck with
            | none => simp [hfa] at hpu
            | some arm =>
              simp only [hfa] at hpu
              obtain ⟨clock, hclk, hres⟩ :=
                ih fsh ujps bnd kc arm D B ρ₁ ρ₂ J₁ J₂ hpu hEnvOk
                  (codeOk_of_findAlt haltsOk hdOk hfa) hbnd hkc hujps
              refine ⟨clock, hclk, ?_⟩
              rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hkeq⟩ | ⟨hs1, hs2⟩
              · refine .inl ⟨r₁, r₂, hdep, ?_, ?_, hkeq⟩
                · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                  rw [evalAlts_of_findAlt hfa]; exact ev1
                · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                  rw [evalAlts_of_findAlt hfa]; exact ev2
              · refine .inr ⟨?_, ?_⟩
                · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                  rw [evalAlts_of_findAlt hfa]; exact hs1
                · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                  rw [evalAlts_of_findAlt hfa]; exact hs2
          | none =>
            simp only [hfk] at hpu
            cases hks : shapeCtorKeys? cert (fsh.var x) with
            | some ks =>
              simp only [hks] at hpu
              obtain ⟨ck, fs₁, has1, hckMem⟩ := valOk_asCtor_mem_shapeCtorKeys (P := P) hks (hEnvOk x vx₁ hg1)
              obtain ⟨fs₂, has2, _⟩ := hxEq.asCtor_eq has1
              obtain ⟨bx, harmCheck, hbx1, hbx2⟩ := checkAllBudget_mem hpu hckMem
              cases hfa : findAlt alts d ck with
              | none => simp [hfa] at harmCheck
              | some arm =>
                simp only [hfa] at harmCheck
                have hkc' : ∀ p ∈ (x, ck) :: kc,
                    ∃ vx fs, ρ₁.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs) := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hOld
                  · exact ⟨vx₁, fs₁, hg1, has1⟩
                  · exact hkc p hOld
                obtain ⟨clock, hclk, hres⟩ :=
                  ih fsh ujps bnd ((x, ck) :: kc) arm D bx ρ₁ ρ₂ J₁ J₂ harmCheck hEnvOk
                    (codeOk_of_findAlt haltsOk hdOk hfa) hbnd hkc' hujps
                refine ⟨clock, hclk.trans hbx1, ?_⟩
                rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hkeq⟩ | ⟨hs1, hs2⟩
                · refine .inl ⟨r₁, r₂, by omega, ?_, ?_, hkeq⟩
                  · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                    rw [evalAlts_of_findAlt hfa]; exact ev1
                  · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                    rw [evalAlts_of_findAlt hfa]; exact ev2
                · refine .inr ⟨?_, ?_⟩
                  · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                    rw [evalAlts_of_findAlt hfa]; exact hs1
                  · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                    rw [evalAlts_of_findAlt hfa]; exact hs2
            | none =>
              simp only [hks] at hpu
              cases d with
              | some _ => simp at hpu
              | none =>
                simp only [Option.isNone_none, ↓reduceIte] at hpu
                cases has1 : vx₁.asCtor P.known with
                | none =>
                  have has2 := hxEq.asCtor_none has1
                  refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                  · rw [Fir.eval_case, hg1]; simp [Sem.Result.ofOption, has1]
                  · rw [Fir.eval_case, hg2]; simp [Sem.Result.ofOption, has2]
                | some p1 =>
                  rcases p1 with ⟨ck, fs₁⟩
                  obtain ⟨fs₂, has2, _⟩ := hxEq.asCtor_eq has1
                  cases hfa : findAlt alts none ck with
                  | none =>
                    refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                    · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                      exact evalAlts_of_findAlt_none hfa
                    · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                      exact evalAlts_of_findAlt_none hfa
                  | some arm =>
                    have hckMem : ck ∈ alts.map (·.key) := mem_keys_of_findAlt_none_some hfa
                    obtain ⟨bx, harmCheck, hbx1, hbx2⟩ := checkAllBudget_mem hpu hckMem
                    simp only [hfa] at harmCheck
                    have hkc' : ∀ p ∈ (x, ck) :: kc,
                        ∃ vx fs, ρ₁.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs) := by
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨vx₁, fs₁, hg1, has1⟩
                      · exact hkc p hOld
                    obtain ⟨clock, hclk, hres⟩ :=
                      ih fsh ujps bnd ((x, ck) :: kc) arm D bx ρ₁ ρ₂ J₁ J₂ harmCheck hEnvOk
                        (codeOk_of_findAlt haltsOk hdOk hfa) hbnd hkc' hujps
                    refine ⟨clock, hclk.trans hbx1, ?_⟩
                    rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hkeq⟩ | ⟨hs1, hs2⟩
                    · refine .inl ⟨r₁, r₂, by omega, ?_, ?_, hkeq⟩
                      · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                        rw [evalAlts_of_findAlt hfa]; exact ev1
                      · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                        rw [evalAlts_of_findAlt hfa]; exact ev2
                    · refine .inr ⟨?_, ?_⟩
                      · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                        rw [evalAlts_of_findAlt hfa]; exact hs1
                      · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                        rw [evalAlts_of_findAlt hfa]; exact hs2
    | tcall h as =>
      cases as with
      | nil => simp [checkPureUnaryStats] at hpu
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [checkPureUnaryStats] at hpu
        | nil =>
          cases a with
          | lit _ | erased => simp [checkPureUnaryStats] at hpu
          | var x =>
            simp only [checkPureUnaryStats] at hpu
            split at hpu
            · rename_i hbx
              have hxMem : x ∈ bnd := List.contains_iff_mem.mp hbx
              cases hhfun : P.fun? h with
              | none => simp [hhfun] at hpu
              | some hfd =>
                simp only [hhfun] at hpu
                cases hhps : hfd.params with
                | nil => simp [hhps] at hpu
                | cons p0 pr =>
                  cases pr with
                  | cons _ _ => simp [hhps] at hpu
                  | nil =>
                    rcases p0 with ⟨hp, _⟩
                    simp only [hhps] at hpu
                    cases hstat : checkPureUnaryStats P cert (cert.fn h) fuel [] [hp] [] hfd.body with
                    | none => simp [hstat] at hpu
                    | some bh =>
                      rcases bh with ⟨clkH, gainH⟩
                      simp only [hstat, Option.map_some, Option.some.injEq] at hpu
                      subst hpu
                      cases hCodeOk with
                      | tcall hargsOk _ =>
                        obtain ⟨vx₁, vx₂, hg1, hg2, hxEq, hdvx⟩ := hbnd x hxMem
                        obtain ⟨hhpsOk, hhbodyOk⟩ := hchk.funs h hfd hhfun
                        have hevA1 : Fir.evalArgs ρ₁ [.var x] = some [vx₁] := by
                          rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hg1]
                        have hevA2 : Fir.evalArgs ρ₂ [.var x] = some [vx₂] := by
                          rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hg2]
                        have hvs1 : ValsOk cert arrEnc (cert.fn h).params [vx₁] :=
                          Fir.Proof.Shape.argsSound hEnvOk [.var x] _ [vx₁] hargsOk hevA1
                        have hEnvH : EnvOk cert arrEnc (cert.fn h) (Fir.bindAll .leaf [hp] [vx₁]) := by
                          have hpsOk' : ParamsOk (cert.fn h) [hp] (cert.fn h).params := by
                            simpa [hhps] using hhpsOk
                          exact Fir.Proof.Shape.envOk_bindAll [hp] _ [vx₁] .leaf
                            (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hpsOk' hvs1
                        have hbndH : ∀ y ∈ ([hp] : List Var),
                            ∃ w₁ w₂, (Fir.bindAll .leaf [hp] [vx₁]).get? y = some w₁ ∧
                              (Fir.bindAll .leaf [hp] [vx₂]).get? y = some w₂ ∧
                              FirValKeyEq w₁ w₂ ∧ ctorDepth w₁ ≤ D := by
                          intro y hy; simp only [List.mem_singleton] at hy; subst hy
                          exact ⟨vx₁, vx₂, by simp [Fir.bindAll, Src.NatMap.get?_insert_self],
                            by simp [Fir.bindAll, Src.NatMap.get?_insert_self], hxEq, hdvx⟩
                        obtain ⟨kh, hclkH, hresH⟩ :=
                          ih (cert.fn h) [] [hp] [] hfd.body D (clkH, gainH)
                            (Fir.bindAll .leaf [hp] [vx₁]) (Fir.bindAll .leaf [hp] [vx₂]) [] []
                            hstat hEnvH hhbodyOk hbndH (fun _ hm => by cases hm) .nil
                        refine ⟨kh + 1, Nat.add_le_add_right hclkH 1, ?_⟩
                        rcases hresH with ⟨r₁, r₂, hdepH, evh1, evh2, hkeq⟩ | ⟨hs1, hs2⟩
                        · refine .inl ⟨r₁, r₂, hdepH, ?_, ?_, hkeq⟩
                          · rw [Fir.eval_tcall, hevA1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                            rw [Fir.evalCall_of P (kh + 1) hhfun]
                            simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                              List.map_cons, List.map_nil]
                            exact evh1
                          · rw [Fir.eval_tcall, hevA2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                            rw [Fir.evalCall_of P (kh + 1) hhfun]
                            simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                              List.map_cons, List.map_nil]
                            exact evh2
                        · refine .inr ⟨?_, ?_⟩
                          · rw [Fir.eval_tcall, hevA1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                            rw [Fir.evalCall_of P (kh + 1) hhfun]
                            simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                              List.map_cons, List.map_nil]
                            exact hs1
                          · rw [Fir.eval_tcall, hevA2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                            rw [Fir.evalCall_of P (kh + 1) hhfun]
                            simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                              List.map_cons, List.map_nil]
                            exact hs2
            · cases hpu
    | bind z rhs k =>
      cases hCodeOk with
      | caseNatBound hfact =>
        rw [checkPureUnaryStats_natBound hfact] at hpu
        cases hpu
      | bind hrhsOk hkOk =>
        cases rhs with
        | arg a =>
          simp only [checkPureUnaryStats] at hpu
          split at hpu
          · rename_i hab
            obtain ⟨v₁, v₂, ha1, ha2, hkeq, hdv⟩ := evalArg_keyEq hbnd hab
            have hr1 : Fir.evalRhs P ρ₁ (.arg a) = .ok v₁ := by
              rw [Fir.evalRhs_arg, ha1]; rfl
            have hr2 : Fir.evalRhs P ρ₂ (.arg a) = .ok v₂ := by
              rw [Fir.evalRhs_arg, ha2]; rfl
            have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
              (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
            obtain ⟨clock, hclk, hres⟩ :=
              ih fsh ujps _ _ k D B (ρ₁.insert z v₁) (ρ₂.insert z v₂) J₁ J₂ hpu hEnvOk' hkOk
                (hInsertBnd D (Nat.le_refl D) z v₁ v₂ hkeq hdv) (hInsertKc z v₁) hujps
            refine ⟨clock, hclk, ?_⟩
            rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hretEq⟩ | ⟨hs1, hs2⟩
            · exact .inl ⟨r₁, r₂, hdep, by rw [Fir.eval_bind_arg, hr1]; exact ev1,
                by rw [Fir.eval_bind_arg, hr2]; exact ev2, hretEq⟩
            · exact .inr ⟨by rw [Fir.eval_bind_arg, hr1]; exact hs1,
                by rw [Fir.eval_bind_arg, hr2]; exact hs2⟩
          · cases hpu
        | ctor ci as =>
          simp only [checkPureUnaryStats] at hpu
          split at hpu
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨har, hasBnd⟩ := hcond
            let step := if ci.key == .arr then as.length + 1 else 1
            cases hkstat : checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z))
                ((z, ci.key) :: kc.filter (·.1 != z)) k with
            | none => simp [hkstat] at hpu
            | some bk =>
              rcases bk with ⟨clkK, gainK⟩
              simp only [hkstat, Option.map_some, Option.some.injEq] at hpu
              subst hpu
              obtain ⟨vs₁, vs₂, hev1, hev2, hfor, hl1, hl2, hds⟩ := evalArgs_keyEq hbnd hasBnd
              have hr1 : Fir.evalRhs P ρ₁ (.ctor ci as) = .ok (.ctor ci vs₁) := by
                rw [Fir.evalRhs_ctor, hev1]; simp [Sem.Result.ofOption, hl1, har]
              have hr2 : Fir.evalRhs P ρ₂ (.ctor ci as) = .ok (.ctor ci vs₂) := by
                rw [Fir.evalRhs_ctor, hev2]; simp [Sem.Result.ofOption, hl2, har]
              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
              have hkc' : ∀ p ∈ (z, ci.key) :: kc.filter (·.1 != z),
                  ∃ vx fs, (ρ₁.insert z (.ctor ci vs₁)).get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs) := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hOld
                · exact ⟨.ctor ci vs₁, vs₁, Src.NatMap.get?_insert_self _ _ _, rfl⟩
                · exact hInsertKc z (.ctor ci vs₁) p hOld
              have hCtorDep : ctorDepth (.ctor ci vs₁) ≤ D + step := by
                have hdl := ctorDepthList_le_of_forall hds
                simp only [ctorDepth, step, hl1]
                cases (ci.key == .arr) <;> simp <;> omega
              obtain ⟨clock, hclk, hres⟩ :=
                ih fsh ujps _ _ k (D + step) (clkK, gainK)
                  (ρ₁.insert z (.ctor ci vs₁)) (ρ₂.insert z (.ctor ci vs₂)) J₁ J₂
                  hkstat hEnvOk' hkOk
                  (hInsertBnd (D + step) (Nat.le_add_right D step) z _ _ (.ctor rfl hfor) hCtorDep)
                  hkc' (hujps.weaken_D (Nat.le_add_right D step))
              refine ⟨clock, hclk, ?_⟩
              rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hretEq⟩ | ⟨hs1, hs2⟩
              · exact .inl ⟨r₁, r₂, by dsimp only [step] at hdep ⊢; omega,
                  by rw [Fir.eval_bind_ctor, hr1]; exact ev1,
                  by rw [Fir.eval_bind_ctor, hr2]; exact ev2, hretEq⟩
              · exact .inr ⟨by rw [Fir.eval_bind_ctor, hr1]; exact hs1,
                  by rw [Fir.eval_bind_ctor, hr2]; exact hs2⟩
          · cases hpu
        | proj x ck i =>
          simp only [checkPureUnaryStats] at hpu
          split at hpu
          · rename_i hcond
            have hxIn : x ∈ bnd := by
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
              rcases hcond with hpb | ⟨⟨hbx, _⟩, _⟩
              · unfold projInBoundsCore projInBoundsCoreAux at hpb
                cases hbx : bnd.contains x with
                | false => simp only [hbx, Bool.not_false, ↓reduceIte] at hpb; cases hpb
                | true => exact List.contains_iff_mem.mp hbx
              · exact List.contains_iff_mem.mp hbx
            obtain ⟨vx₁, vx₂, hg1, hg2, hxEq, hdvx⟩ := hbnd x hxIn
            cases has1 : vx₁.asCtor P.known with
            | none =>
              have has2 := hxEq.asCtor_none has1
              refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
              · rw [Fir.eval_bind_proj, Fir.evalRhs_proj, hg1]; simp [Fir.projVal, has1, Sem.Result.ofOption, Sem.Result.bind]
              · rw [Fir.eval_bind_proj, Fir.evalRhs_proj, hg2]; simp [Fir.projVal, has2, Sem.Result.ofOption, Sem.Result.bind]
            | some p1 =>
              rcases p1 with ⟨ck', fs₁⟩
              obtain ⟨fs₂, has2, hfor⟩ := hxEq.asCtor_eq has1
              by_cases hckEq : ck' = ck
              · subst hckEq
                cases hfs1 : fs₁[i]? with
                | none =>
                  have hge : fs₁.length ≤ i := List.getElem?_eq_none_iff.mp hfs1
                  have hfs2 : fs₂[i]? = none := List.getElem?_eq_none (hfor.length_eq ▸ hge)
                  refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                  · rw [Fir.eval_bind_proj, Fir.evalRhs_proj, hg1]
                    simp [Fir.projVal, has1, hfs1, Sem.Result.ofOption, Sem.Result.bind]
                  · rw [Fir.eval_bind_proj, Fir.evalRhs_proj, hg2]
                    simp [Fir.projVal, has2, hfs2, Sem.Result.ofOption, Sem.Result.bind]
                | some vz₁ =>
                  have hi1 : i < fs₁.length := (List.getElem?_eq_some_iff.mp hfs1).1
                  have hi2 : i < fs₂.length := hfor.length_eq ▸ hi1
                  have hfs2 : fs₂[i]? = some fs₂[i] := List.getElem?_eq_getElem hi2
                  have hvzEq : FirValKeyEq vz₁ fs₂[i] := forall₂_getElem?_some hfor hfs1 hfs2
                  have hr1 : Fir.evalRhs P ρ₁ (.proj x ck' i) = .ok vz₁ := by
                    rw [Fir.evalRhs_proj, hg1]; simp [Sem.Result.ofOption, Fir.projVal, has1, hfs1]
                  have hr2 : Fir.evalRhs P ρ₂ (.proj x ck' i) = .ok fs₂[i] := by
                    rw [Fir.evalRhs_proj, hg2]; simp [Sem.Result.ofOption, Fir.projVal, has2, hfs2]
                  have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                    (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
                  have hdvz : ctorDepth vz₁ ≤ D := (ctorDepth_proj_le has1 hfs1).trans hdvx
                  obtain ⟨clock, hclk, hres⟩ :=
                    ih fsh ujps _ _ k D B (ρ₁.insert z vz₁) (ρ₂.insert z fs₂[i]) J₁ J₂ hpu hEnvOk' hkOk
                      (hInsertBnd D (Nat.le_refl D) z vz₁ fs₂[i] hvzEq hdvz) (hInsertKc z vz₁) hujps
                  refine ⟨clock, hclk, ?_⟩
                  rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hretEq⟩ | ⟨hs1, hs2⟩
                  · exact .inl ⟨r₁, r₂, hdep, by rw [Fir.eval_bind_proj, hr1]; exact ev1,
                      by rw [Fir.eval_bind_proj, hr2]; exact ev2, hretEq⟩
                  · exact .inr ⟨by rw [Fir.eval_bind_proj, hr1]; exact hs1,
                      by rw [Fir.eval_bind_proj, hr2]; exact hs2⟩
              · refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                · rw [Fir.eval_bind_proj, Fir.evalRhs_proj, hg1]; simp [Fir.projVal, has1, hckEq, Sem.Result.ofOption, Sem.Result.bind]
                · rw [Fir.eval_bind_proj, Fir.evalRhs_proj, hg2]; simp [Fir.projVal, has2, hckEq, Sem.Result.ofOption, Sem.Result.bind]
          · cases hpu
        | prim op as =>
          cases op with
          | word w wop =>
            cases wop with
            | toNat =>
              cases as with
              | nil => simp [checkPureUnaryStats] at hpu
              | cons a rest =>
                cases rest with
                | cons _ _ => simp [checkPureUnaryStats] at hpu
                | nil =>
                  cases a with
                  | lit _ | erased => simp [checkPureUnaryStats] at hpu
                  | var u =>
                    simp only [checkPureUnaryStats] at hpu
                    split at hpu
                    · rename_i hbu
                      have huMem : u ∈ bnd := List.contains_iff_mem.mp hbu
                      obtain ⟨vu₁, vu₂, hg1, hg2, huEq, _⟩ := hbnd u huMem
                      rcases evalRhs_wordToNat_cases (P := P) (w := w) hg1 with ⟨n, rfl, hlt, hr1⟩ | hs1
                      · cases huEq
                        have hr2 := evalRhs_wordToNat (P := P) hg2 hlt
                        have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                          (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
                        obtain ⟨clock, hclk, hres⟩ :=
                          ih fsh ujps _ _ k D B (ρ₁.insert z (.lit (.nat n))) (ρ₂.insert z (.lit (.nat n)))
                            J₁ J₂ hpu hEnvOk' hkOk
                            (hInsertBnd D (Nat.le_refl D) z _ _ (.lit (.nat n)) (Nat.zero_le _))
                            (hInsertKc z _) hujps
                        refine ⟨clock, hclk, ?_⟩
                        rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hretEq⟩ | ⟨hs1', hs2'⟩
                        · exact .inl ⟨r₁, r₂, hdep, by rw [Fir.eval_bind_prim, hr1]; exact ev1,
                            by rw [Fir.eval_bind_prim, hr2]; exact ev2, hretEq⟩
                        · exact .inr ⟨by rw [Fir.eval_bind_prim, hr1]; exact hs1',
                            by rw [Fir.eval_bind_prim, hr2]; exact hs2'⟩
                      · have hs2 := evalRhs_wordToNat_stuck_of_keyEq hg1 hg2 huEq hs1
                        refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                        · rw [Fir.eval_bind_prim, hs1]; rfl
                        · rw [Fir.eval_bind_prim, hs2]; rfl
                    · cases hpu
            | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
            | complement | neg | decEq | decLt | decLe | ofNat | convert _
            | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
            | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
              simp [checkPureUnaryStats] at hpu
          | arr aop =>
            cases aop with
            | toList =>
              cases as with
              | nil => simp [checkPureUnaryStats] at hpu
              | cons a rest =>
                cases rest with
                | cons _ _ => simp [checkPureUnaryStats] at hpu
                | nil =>
                  cases a with
                  | lit _ | erased => simp [checkPureUnaryStats] at hpu
                  | var u =>
                    simp only [checkPureUnaryStats] at hpu
                    split at hpu
                    · rename_i hcond
                      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
                      obtain ⟨huMem, hlcSome⟩ := hcond
                      cases hlc : Fir.listCtors P.ctors P.known with
                      | none => simp [hlc] at hlcSome
                      | some p =>
                        rcases p with ⟨nilC, consC⟩
                        obtain ⟨_, _, _, hconsNe, _, _⟩ := Fir.listCtors_spec hlc
                        obtain ⟨vu₁, vu₂, hg1, hg2, huEq, hdu⟩ := hbnd u huMem
                        cases ha1 : vu₁.asArr with
                        | none =>
                          have ha2 := huEq.asArr_none ha1
                          refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                          · rw [Fir.eval_bind_prim, evalRhs_arrToList_stuck hg1 ha1]; rfl
                          · rw [Fir.eval_bind_prim, evalRhs_arrToList_stuck hg2 ha2]; rfl
                        | some xs₁ =>
                          obtain ⟨xs₂, ha2, hfor⟩ := huEq.asArr_eq ha1
                          have hr1 := evalRhs_arrToList_ok hg1 ha1 hlc
                          have hr2 := evalRhs_arrToList_ok hg2 ha2 hlc
                          have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                            (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
                          have hdepL : ctorDepth (Fir.Val.ofList nilC consC xs₁) ≤ D :=
                            (ctorDepth_ofList_le_arr hconsNe ha1).trans hdu
                          obtain ⟨clock, hclk, hres⟩ :=
                            ih fsh ujps _ _ k D B
                              (ρ₁.insert z (Fir.Val.ofList nilC consC xs₁))
                              (ρ₂.insert z (Fir.Val.ofList nilC consC xs₂)) J₁ J₂ hpu hEnvOk' hkOk
                              (hInsertBnd D (Nat.le_refl D) z _ _ (FirValKeyEq.ofList hfor) hdepL)
                              (hInsertKc z _) hujps
                          refine ⟨clock, hclk, ?_⟩
                          rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hretEq⟩ | ⟨hs1, hs2⟩
                          · exact .inl ⟨r₁, r₂, hdep, by rw [Fir.eval_bind_prim, hr1]; exact ev1,
                              by rw [Fir.eval_bind_prim, hr2]; exact ev2, hretEq⟩
                          · exact .inr ⟨by rw [Fir.eval_bind_prim, hr1]; exact hs1,
                              by rw [Fir.eval_bind_prim, hr2]; exact hs2⟩
                    · cases hpu
            | size =>
              cases as with
              | nil => simp [checkPureUnaryStats] at hpu
              | cons a rest =>
                cases rest with
                | cons _ _ => simp [checkPureUnaryStats] at hpu
                | nil =>
                  cases a with
                  | lit _ | erased => simp [checkPureUnaryStats] at hpu
                  | var u =>
                    simp only [checkPureUnaryStats] at hpu
                    split at hpu
                    · rename_i hbu
                      have huMem : u ∈ bnd := List.contains_iff_mem.mp hbu
                      obtain ⟨vu₁, vu₂, hg1, hg2, huEq, _⟩ := hbnd u huMem
                      cases ha1 : vu₁.asArr with
                      | none =>
                        have ha2 := huEq.asArr_none ha1
                        refine ⟨0, Nat.zero_le _, .inr ⟨?_, ?_⟩⟩
                        · rw [Fir.eval_bind_prim, evalRhs_arrSize_stuck hg1 ha1]; rfl
                        · rw [Fir.eval_bind_prim, evalRhs_arrSize_stuck hg2 ha2]; rfl
                      | some xs₁ =>
                        obtain ⟨xs₂, ha2, hfor⟩ := huEq.asArr_eq ha1
                        have hr1 := evalRhs_arrSize_ok (P := P) hg1 ha1
                        have hr2 := evalRhs_arrSize_ok (P := P) hg2 ha2
                        rw [← hfor.length_eq] at hr2
                        have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                          (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
                        obtain ⟨clock, hclk, hres⟩ :=
                          ih fsh ujps _ _ k D B
                            (ρ₁.insert z (.lit (.nat xs₁.length)))
                            (ρ₂.insert z (.lit (.nat xs₁.length))) J₁ J₂ hpu hEnvOk' hkOk
                            (hInsertBnd D (Nat.le_refl D) z _ _ (.lit _) (Nat.zero_le _))
                            (hInsertKc z _) hujps
                        refine ⟨clock, hclk, ?_⟩
                        rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hretEq⟩ | ⟨hs1, hs2⟩
                        · exact .inl ⟨r₁, r₂, hdep, by rw [Fir.eval_bind_prim, hr1]; exact ev1,
                            by rw [Fir.eval_bind_prim, hr2]; exact ev2, hretEq⟩
                        · exact .inr ⟨by rw [Fir.eval_bind_prim, hr1]; exact hs1,
                            by rw [Fir.eval_bind_prim, hr2]; exact hs2⟩
                    · cases hpu
            | empty | replicate | get | set | push | pop | append | extract | copySlice
            | ofList | toLimbs | ofLimbs =>
              simp [checkPureUnaryStats] at hpu
          | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
          | natLand | natLor | natXor | natShl | natShr | natPred | natBlt =>
            simp [checkPureUnaryStats] at hpu
        | call h as =>
          cases as with
          | nil => simp [checkPureUnaryStats] at hpu
          | cons a rest =>
            cases rest with
            | cons _ _ => simp [checkPureUnaryStats] at hpu
            | nil =>
              cases a with
              | lit _ | erased => simp [checkPureUnaryStats] at hpu
              | var x =>
                simp only [checkPureUnaryStats] at hpu
                split at hpu
                · rename_i hbx
                  have hxMem : x ∈ bnd := List.contains_iff_mem.mp hbx
                  cases hhfun : P.fun? h with
                  | none => simp [hhfun] at hpu
                  | some hfd =>
                    simp only [hhfun] at hpu
                    cases hhps : hfd.params with
                    | nil => simp [hhps] at hpu
                    | cons p0 pr =>
                      cases pr with
                      | cons _ _ => simp [hhps] at hpu
                      | nil =>
                        rcases p0 with ⟨hp, _⟩
                        simp only [hhps] at hpu
                        cases hstatH : checkPureUnaryStats P cert (cert.fn h) fuel [] [hp] [] hfd.body with
                        | none => simp [hstatH] at hpu
                        | some bh =>
                          cases hstatK : checkPureUnaryStats P cert fsh fuel ujps
                              (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k with
                          | none => simp [hstatH, hstatK] at hpu
                          | some bk =>
                            rcases bh with ⟨clkH, gainH⟩
                            rcases bk with ⟨clkK, gainK⟩
                            simp only [hstatH, hstatK, Option.some.injEq] at hpu
                            subst hpu
                            obtain ⟨vx₁, vx₂, hg1, hg2, hxEq, hdvx⟩ := hbnd x hxMem
                            obtain ⟨hhpsOk, hhbodyOk⟩ := hchk.funs h hfd hhfun
                            obtain ⟨hargsOk, hretOk⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hrhsOk
                            have hevA1 : Fir.evalArgs ρ₁ [.var x] = some [vx₁] := by
                              rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hg1]
                            have hevA2 : Fir.evalArgs ρ₂ [.var x] = some [vx₂] := by
                              rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hg2]
                            have hvs1 : ValsOk cert arrEnc (cert.fn h).params [vx₁] :=
                              Fir.Proof.Shape.argsSound hEnvOk [.var x] _ [vx₁] hargsOk hevA1
                            have hEnvH : EnvOk cert arrEnc (cert.fn h) (Fir.bindAll .leaf [hp] [vx₁]) := by
                              have hpsOk' : ParamsOk (cert.fn h) [hp] (cert.fn h).params := by
                                simpa [hhps] using hhpsOk
                              exact Fir.Proof.Shape.envOk_bindAll [hp] _ [vx₁] .leaf
                                (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hpsOk' hvs1
                            have hbndH : ∀ y ∈ ([hp] : List Var),
                                ∃ w₁ w₂, (Fir.bindAll .leaf [hp] [vx₁]).get? y = some w₁ ∧
                                  (Fir.bindAll .leaf [hp] [vx₂]).get? y = some w₂ ∧
                                  FirValKeyEq w₁ w₂ ∧ ctorDepth w₁ ≤ D := by
                              intro y hy; simp only [List.mem_singleton] at hy; subst hy
                              exact ⟨vx₁, vx₂, by simp [Fir.bindAll, Src.NatMap.get?_insert_self],
                                by simp [Fir.bindAll, Src.NatMap.get?_insert_self], hxEq, hdvx⟩
                            obtain ⟨kh, hclkH, hresH⟩ :=
                              ih (cert.fn h) [] [hp] [] hfd.body D (clkH, gainH)
                                (Fir.bindAll .leaf [hp] [vx₁]) (Fir.bindAll .leaf [hp] [vx₂]) [] []
                                hstatH hEnvH hhbodyOk hbndH (fun _ hm => by cases hm) .nil
                            rcases hresH with ⟨v₁, v₂, hdepH, evh1, evh2, hvEq⟩ | ⟨hsh1, hsh2⟩
                            · have hcall1 : Fir.evalCall P (kh + 1) h [vx₁] = .ok v₁ := by
                                rw [Fir.evalCall_of P (kh + 1) hhfun]
                                simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                                  List.map_cons, List.map_nil]
                                exact evh1
                              have hcall2 : Fir.evalCall P (kh + 1) h [vx₂] = .ok v₂ := by
                                rw [Fir.evalCall_of P (kh + 1) hhfun]
                                simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                                  List.map_cons, List.map_nil]
                                exact evh2
                              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                                (hretOk v₁ (evalCall_valOk hchk hvs1 hcall1))
                              obtain ⟨krest, hclkK, hresK⟩ :=
                                ih fsh ujps _ _ k (D + gainH) (clkK, gainK)
                                  (ρ₁.insert z v₁) (ρ₂.insert z v₂) J₁ J₂ hstatK hEnvOk'
                                  hkOk (hInsertBnd (D + gainH) (Nat.le_add_right D gainH) z v₁ v₂ hvEq hdepH)
                                  (hInsertKc z v₁) (hujps.weaken_D (Nat.le_add_right D gainH))
                              refine ⟨max (kh + 1) krest,
                                Nat.max_le.mpr ⟨(Nat.add_le_add_right hclkH 1).trans (Nat.le_max_left _ _),
                                  hclkK.trans (Nat.le_max_right _ _)⟩, ?_⟩
                              rcases hresK with ⟨r₁, r₂, hdepK, ev1, ev2, hretEq⟩ | ⟨hs1, hs2⟩
                              · refine .inl ⟨r₁, r₂, by omega, ?_, ?_, hretEq⟩
                                · rw [Fir.eval_bindCall, hevA1]
                                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                                  rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left _ _)]
                                  exact FirFacts.eval_mono P ev1 (Nat.le_max_right _ _)
                                · rw [Fir.eval_bindCall, hevA2]
                                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                                  rw [FirFacts.evalCall_mono P hcall2 (Nat.le_max_left _ _)]
                                  exact FirFacts.eval_mono P ev2 (Nat.le_max_right _ _)
                              · refine .inr ⟨?_, ?_⟩
                                · rw [Fir.eval_bindCall, hevA1]
                                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                                  rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left _ _)]
                                  exact FirFacts.eval_stuck_mono P hs1 (Nat.le_max_right _ _)
                                · rw [Fir.eval_bindCall, hevA2]
                                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                                  rw [FirFacts.evalCall_mono P hcall2 (Nat.le_max_left _ _)]
                                  exact FirFacts.eval_stuck_mono P hs2 (Nat.le_max_right _ _)
                            · have hcall1 : Fir.evalCall P (kh + 1) h [vx₁] = .stuck := by
                                rw [Fir.evalCall_of P (kh + 1) hhfun]
                                simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                                  List.map_cons, List.map_nil]
                                exact hsh1
                              have hcall2 : Fir.evalCall P (kh + 1) h [vx₂] = .stuck := by
                                rw [Fir.evalCall_of P (kh + 1) hhfun]
                                simp only [Fir.callFun, hhps, List.length_singleton, ↓reduceIte, Sem.later,
                                  List.map_cons, List.map_nil]
                                exact hsh2
                              refine ⟨kh + 1, (Nat.add_le_add_right hclkH 1).trans (Nat.le_max_left _ _),
                                .inr ⟨?_, ?_⟩⟩
                              · rw [Fir.eval_bindCall, hevA1]
                                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hcall1]; rfl
                              · rw [Fir.eval_bindCall, hevA2]
                                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hcall2]; rfl
                · cases hpu

theorem evalCall_pureUnary_keyEq_bounded {P : Fir.Program} {cert : ShapeCert} {g : FunId}
    {uClk uGain : Nat}
    (hchk : Checked P cert)
    (hpu : checkPureUnaryFunStats P cert g = some (uClk, uGain))
    {v₁ v₂ : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params [v₁])
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k, k ≤ uClk ∧
      ((∃ r₁ r₂, ctorDepth r₁ ≤ ctorDepth v₁ + uGain ∧
          Fir.evalCall P k g [v₁] = .ok r₁ ∧
          Fir.evalCall P k g [v₂] = .ok r₂ ∧ FirValKeyEq r₁ r₂) ∨
       (Fir.evalCall P k g [v₁] = .stuck ∧ Fir.evalCall P k g [v₂] = .stuck)) := by
  unfold checkPureUnaryFunStats at hpu
  cases hfun : P.fun? g with
  | none => simp [hfun] at hpu
  | some fd =>
    simp only [hfun] at hpu
    cases hps : fd.params with
    | nil => simp [hps] at hpu
    | cons p0 rest =>
      cases rest with
      | cons _ _ => simp [hps] at hpu
      | nil =>
        rcases p0 with ⟨p, _⟩
        simp only [hps] at hpu
        cases hstat : checkPureUnaryStats P cert (cert.fn g) (fd.body.size + 32) [] [p] [] fd.body with
        | none => simp [hstat] at hpu
        | some bg =>
          rcases bg with ⟨clk, gain⟩
          simp only [hstat, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpu
          obtain ⟨rfl, rfl⟩ := hpu
          obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs g fd hfun
          have hpsOk' : ParamsOk (cert.fn g) [p] (cert.fn g).params := by
            simpa [hps] using hpsOk
          have hEnvOk : EnvOk cert arrEnc (cert.fn g) (Fir.bindAll .leaf [p] [v₁]) :=
            Fir.Proof.Shape.envOk_bindAll [p] _ [v₁] .leaf
              (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hpsOk' hvs
          have hbnd : ∀ y ∈ ([p] : List Var),
              ∃ w₁ w₂, (Fir.bindAll .leaf [p] [v₁]).get? y = some w₁ ∧
                (Fir.bindAll .leaf [p] [v₂]).get? y = some w₂ ∧
                FirValKeyEq w₁ w₂ ∧ ctorDepth w₁ ≤ ctorDepth v₁ := by
            intro y hy; simp only [List.mem_singleton] at hy; subst hy
            exact ⟨v₁, v₂, by simp [Fir.bindAll, Src.NatMap.get?_insert_self],
              by simp [Fir.bindAll, Src.NatMap.get?_insert_self], heq, Nat.le_refl _⟩
          obtain ⟨k, hclk, hres⟩ :=
            evalCode_pureUnaryStats_keyEq hchk _ (cert.fn g) [] [p] [] fd.body (ctorDepth v₁) (clk, gain)
              (Fir.bindAll .leaf [p] [v₁]) (Fir.bindAll .leaf [p] [v₂]) [] []
              hstat hEnvOk hbodyOk hbnd (fun _ hm => by cases hm) .nil
          refine ⟨k + 1, Nat.add_le_add_right hclk 1, ?_⟩
          rcases hres with ⟨r₁, r₂, hdep, ev1, ev2, hkeq⟩ | ⟨hs1, hs2⟩
          · refine .inl ⟨r₁, r₂, hdep, ?_, ?_, hkeq⟩
            · rw [Fir.evalCall_of P (k + 1) hfun]
              simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
                List.map_cons, List.map_nil]
              exact ev1
            · rw [Fir.evalCall_of P (k + 1) hfun]
              simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
                List.map_cons, List.map_nil]
              exact ev2
          · refine .inr ⟨?_, ?_⟩
            · rw [Fir.evalCall_of P (k + 1) hfun]
              simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
                List.map_cons, List.map_nil]
              exact hs1
            · rw [Fir.evalCall_of P (k + 1) hfun]
              simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
                List.map_cons, List.map_nil]
              exact hs2

theorem evalCall_pureUnary_keyEq {P : Fir.Program} {cert : ShapeCert} {g : FunId}
    (hchk : Checked P cert)
    (hpu : checkPureUnaryFun P cert g = true)
    {v₁ v₂ : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params [v₁])
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k,
      ((∃ r₁ r₂, Fir.evalCall P k g [v₁] = .ok r₁ ∧
          Fir.evalCall P k g [v₂] = .ok r₂ ∧ FirValKeyEq r₁ r₂) ∨
       (Fir.evalCall P k g [v₁] = .stuck ∧ Fir.evalCall P k g [v₂] = .stuck)) := by
  unfold checkPureUnaryFun at hpu
  cases hstat : checkPureUnaryFunStats P cert g with
  | none => simp [hstat] at hpu
  | some bg =>
    rcases bg with ⟨uClk, uGain⟩
    obtain ⟨k, _, hres⟩ := evalCall_pureUnary_keyEq_bounded hchk hstat hvs heq
    refine ⟨k, ?_⟩
    rcases hres with ⟨r₁, r₂, _, h1, h2, h3⟩ | hs
    · exact .inl ⟨r₁, r₂, h1, h2, h3⟩
    · exact .inr hs

private theorem isRetVar_eq_true {p : Var} {b : Code} (h : isRetVar p b = true) :
    b = .ret (.var p) := by
  cases b with
  | ret a =>
    cases a with
    | var r => simp only [isRetVar, beq_iff_eq] at h; rw [h]
    | lit _ | erased => simp [isRetVar] at h
  | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap => simp [isRetVar] at h

theorem evalCall_decide_true {P : Fir.Program} {g : FunId} {inTrue outTrue : CtorKey}
    (hd : checkDecideFun P g inTrue outTrue = true)
    {c : Fir.CtorInfo} (hkey : c.key = inTrue) :
    ∃ c', Fir.evalCall P 1 g [.ctor c []] = .ok (.ctor c' []) ∧ c'.key = outTrue := by
  unfold checkDecideFun at hd
  cases hfun : P.fun? g with
  | none => simp [hfun] at hd
  | some fd =>
    simp only [hfun] at hd
    cases hps : fd.params with
    | nil => simp [hps] at hd
    | cons p0 rest =>
      cases rest with
      | cons _ _ => simp [hps] at hd
      | nil =>
        rcases p0 with ⟨p, _⟩
        cases hbody : fd.body with
        | case x alts d =>
          simp only [hps, hbody, Bool.and_eq_true, beq_iff_eq] at hd
          obtain ⟨rfl, hfaCheck⟩ := hd
          cases hfa : findAlt alts d inTrue with
          | none => simp [hfa] at hfaCheck
          | some b =>
            simp only [hfa, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfaCheck
            rw [Fir.evalCall_of P 1 hfun]
            simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
              List.map_cons, List.map_nil, Fir.bindAll, hbody]
            rw [Fir.eval_case, Src.NatMap.get?_insert_self]
            simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor, hkey]
            rw [evalAlts_of_findAlt hfa]
            rcases hfaCheck with hconst | ⟨hio, hrv⟩
            · exact eval_checkConstCtorCode hconst
            · rw [isRetVar_eq_true hrv]
              refine ⟨c, ?_, hkey.trans hio⟩
              rw [Fir.eval_ret]
              simp [Fir.Arg.eval, Src.NatMap.get?_insert_self, Sem.Result.ofOption]
        | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [hps, hbody] at hd

theorem evalCall_boolAnd_true {P : Fir.Program} {g : FunId} {bt : CtorKey}
    (ha : checkBoolAndFun P g bt = true)
    {c₁ c₂ : Fir.CtorInfo} (hk₁ : c₁.key = bt) (hk₂ : c₂.key = bt) :
    ∃ c', Fir.evalCall P 1 g [.ctor c₁ [], .ctor c₂ []] = .ok (.ctor c' []) ∧ c'.key = bt := by
  unfold checkBoolAndFun at ha
  cases hfun : P.fun? g with
  | none => simp [hfun] at ha
  | some fd =>
    simp only [hfun] at ha
    cases hps : fd.params with
    | nil => simp [hps] at ha
    | cons p0 r0 =>
      cases r0 with
      | nil => simp [hps] at ha
      | cons p1 r1 =>
        cases r1 with
        | cons _ _ => simp [hps] at ha
        | nil =>
          rcases p0 with ⟨v1, _⟩
          rcases p1 with ⟨v2, _⟩
          cases hbody : fd.body with
          | case x alts d =>
            simp only [hps, hbody, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
            obtain ⟨⟨hne, hxEq⟩, hfaCheck⟩ := ha
            subst x
            rw [Fir.evalCall_of P 1 hfun]
            simp only [Fir.callFun, hps, List.length_cons, List.length_nil, ↓reduceIte, Sem.later,
              List.map_cons, List.map_nil, Fir.bindAll, hbody]
            have hget1 : (((Src.NatMap.leaf : Env).insert v1 (Fir.Val.ctor c₁ [])).insert v2 (Fir.Val.ctor c₂ [])).get? v1 =
                some (Fir.Val.ctor c₁ []) := by
              rw [FirFacts.get?_insert_ne _ _ (Ne.symm hne), Src.NatMap.get?_insert_self]
            have hget2 : (((Src.NatMap.leaf : Env).insert v1 (Fir.Val.ctor c₁ [])).insert v2 (Fir.Val.ctor c₂ [])).get? v2 =
                some (Fir.Val.ctor c₂ []) := Src.NatMap.get?_insert_self _ _ _
            rw [Fir.eval_case, hget1]
            simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor, hk₁]
            cases hfa : findAlt alts d bt with
            | none => simp [hfa] at hfaCheck
            | some b =>
              rw [evalAlts_of_findAlt hfa]
              simp only [hfa] at hfaCheck
              cases b with
              | ret a =>
                cases a with
                | var r =>
                  simp only [Bool.or_eq_true, beq_iff_eq] at hfaCheck
                  rw [Fir.eval_ret]
                  rcases hfaCheck with rfl | rfl
                  · exact ⟨c₂, by simp [Fir.Arg.eval, hget2, Sem.Result.ofOption], hk₂⟩
                  · exact ⟨c₁, by simp [Fir.Arg.eval, hget1, Sem.Result.ofOption], hk₁⟩
                | lit _ | erased => simp [checkConstCtorCode] at hfaCheck
              | case y alts2 d2 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hfaCheck
                obtain ⟨rfl, hfa2Check⟩ := hfaCheck
                rw [Fir.eval_case, hget2]
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor, hk₂]
                cases hfa2 : findAlt alts2 d2 bt with
                | none => simp [hfa2] at hfa2Check
                | some b2 =>
                  rw [evalAlts_of_findAlt hfa2]
                  simp only [hfa2, Bool.or_eq_true] at hfa2Check
                  rcases hfa2Check with (hcc | hrv2) | hrv1
                  · exact eval_checkConstCtorCode hcc
                  · rw [isRetVar_eq_true hrv2, Fir.eval_ret]
                    exact ⟨c₂, by simp [Fir.Arg.eval, hget2, Sem.Result.ofOption], hk₂⟩
                  · rw [isRetVar_eq_true hrv1, Fir.eval_ret]
                    exact ⟨c₁, by simp [Fir.Arg.eval, hget1, Sem.Result.ofOption], hk₁⟩
              | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | tcall _ _ | trap =>
                exact eval_checkConstCtorCode hfaCheck
          | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [hps, hbody] at ha

/-! ## 5. Zero-TCB Backward Soundness (`evalCall_refl_of_checkReflEq`) -/

/-- Exact evaluation relation of a `SymVal` in concrete FIR environment `ρ`. -/
inductive SymVal.Rel (P : Fir.Program) (ρ : Env) : SymVal → Fir.Val → Prop where
  | var {x : Var} {v : Fir.Val} (h : ρ.get? x = some v) : SymVal.Rel P ρ (.var x) v
  | lit (l : IxCC.Lam.Lit) : SymVal.Rel P ρ (.lit l) (.lit l)
  | erased : SymVal.Rel P ρ .erased .erased
  | proj {base : SymVal} {c : CtorKey} {i : Nat} {vb v : Fir.Val} {fs : List Fir.Val}
      (hb : SymVal.Rel P ρ base vb)
      (has : vb.asCtor P.known = some (c, fs))
      (hget : fs[i]? = some v) :
      SymVal.Rel P ρ (.proj base c i) v
  | ctor {k : CtorKey} {fs : List SymVal} {ci : Fir.CtorInfo} {vs : List Fir.Val}
      (hkey : ci.key = k)
      (hfs : IxCC.Sem.Forall2 (SymVal.Rel P ρ) fs vs) :
      SymVal.Rel P ρ (.ctor k fs) (.ctor ci vs)
  | prim {op : IxCC.Lam.Prim} {as : List SymVal} {vs : List Fir.Val} {v : Fir.Val}
      (hsym : isSymPrim op = true)
      (hargs : IxCC.Sem.Forall2 (SymVal.Rel P ρ) as vs)
      (hev : Fir.primResult P op vs = .ok v) :
      SymVal.Rel P ρ (.prim op as) v

private theorem natArgs_eq_of_keyEq :
    ∀ {vs₁ vs₂ : List Fir.Val} {ns : List Nat},
      IxCC.Sem.Forall2 FirValKeyEq vs₁ vs₂ → Fir.natArgs vs₁ = some ns → vs₂ = vs₁
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h1 h2, hna => by
    rename_i v₁ v₂ r₁ r₂
    cases v₁ with
    | erased | ctor _ _ => simp [Fir.natArgs] at hna
    | lit l =>
      cases l with
      | str _ => simp [Fir.natArgs] at hna
      | nat n =>
        cases h1
        simp only [Fir.natArgs] at hna
        cases hrest : Fir.natArgs r₁ with
        | none => simp [hrest] at hna
        | some ns' =>
          rw [natArgs_eq_of_keyEq h2 hrest]

private theorem primResult_isSymPrim_keyEq {P : Fir.Program} {op : IxCC.Lam.Prim}
    {vs₁ vs₂ : List Fir.Val} {r₁ : Fir.Val}
    (hsym : isSymPrim op = true)
    (hfor : IxCC.Sem.Forall2 FirValKeyEq vs₁ vs₂)
    (hev : Fir.primResult P op vs₁ = .ok r₁) :
    ∃ r₂, Fir.primResult P op vs₂ = .ok r₂ ∧ FirValKeyEq r₁ r₂ := by
  cases op with
  | natBlt | natBeq | natBle =>
    unfold Fir.primResult at hev ⊢
    cases hna : Fir.natArgs vs₁ with
    | none => simp [hna, Fir.arrResult] at hev
    | some ns =>
      have hvEq := natArgs_eq_of_keyEq hfor hna
      subst hvEq
      exact ⟨r₁, hev, FirValKeyEq.refl r₁⟩
  | word w wop =>
    cases wop with
    | toNat =>
      unfold Fir.primResult at hev ⊢
      cases hna : Fir.natArgs vs₁ with
      | none => simp [hna, Fir.arrResult] at hev
      | some ns =>
        have hvEq := natArgs_eq_of_keyEq hfor hna
        subst hvEq
        exact ⟨r₁, hev, FirValKeyEq.refl r₁⟩
    | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
    | complement | neg | decEq | decLt | decLe | ofNat | convert _
    | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
    | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
      simp [isSymPrim] at hsym
  | arr aop =>
    cases aop with
    | size =>
      rw [Fir.primResult_arr] at hev ⊢
      cases hfor with
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
      | cons ha htl =>
        cases htl with
        | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
        | nil =>
          rename_i a₁ a₂
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev ⊢
          cases h1 : a₁.asArr with
          | none => rw [h1] at hev; cases hev
          | some xs₁ =>
            rw [h1] at hev
            simp only [Sem.Result.ok.injEq] at hev; subst hev
            obtain ⟨xs₂, h2, hforX⟩ := ha.asArr_eq h1
            simp only [h2, ← hforX.length_eq]
            exact ⟨_, rfl, .lit _⟩
    | get =>
      rw [Fir.primResult_arr] at hev ⊢
      cases hfor with
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
      | cons ha htl =>
        cases htl with
        | nil => simp [IxCC.Src.ArrOp.eval] at hev
        | cons hi htl2 =>
          cases htl2 with
          | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
          | nil =>
            rename_i a₁ a₂ i₁ i₂
            simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev ⊢
            cases h1 : a₁.asArr with
            | none => rw [h1] at hev; cases hev
            | some xs₁ =>
              rw [h1] at hev
              cases hidx : i₁.asNat with
              | none => rw [hidx] at hev; cases hev
              | some idx =>
                rw [hidx] at hev
                cases hg1 : xs₁[idx]? with
                | none => simp [hg1] at hev
                | some x₁ =>
                  simp only [hg1, Sem.Result.ok.injEq] at hev; subst hev
                  obtain ⟨xs₂, h2, hforX⟩ := ha.asArr_eq h1
                  have hiEq : i₂.asNat = some idx := by
                    cases hi with
                    | lit l => exact hidx
                    | erased | ctor _ _ => simp [Fir.Val.asNat] at hidx
                  have hlt1 : idx < xs₁.length := (List.getElem?_eq_some_iff.mp hg1).1
                  have hlt2 : idx < xs₂.length := hforX.length_eq ▸ hlt1
                  have hg2 : xs₂[idx]? = some xs₂[idx] := List.getElem?_eq_getElem hlt2
                  simp only [h2, hiEq, hg2]
                  exact ⟨xs₂[idx], rfl, forall₂_getElem?_some hforX hg1 hg2⟩
    | toList =>
      rw [Fir.primResult_arr] at hev ⊢
      cases hfor with
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
      | cons ha htl =>
        cases htl with
        | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
        | nil =>
          rename_i a₁ a₂
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev ⊢
          cases h1 : a₁.asArr with
          | none => rw [h1] at hev; cases hev
          | some xs₁ =>
            rw [h1] at hev
            simp only [Sem.Result.ok.injEq] at hev; subst hev
            obtain ⟨xs₂, h2, hforX⟩ := ha.asArr_eq h1
            rw [h2]
            cases hlc : Fir.listCtors P.ctors P.known with
            | none => exact ⟨.erased, rfl, .erased⟩
            | some p =>
              rcases p with ⟨nilC, consC⟩
              exact ⟨Fir.Val.ofList nilC consC xs₂, rfl, FirValKeyEq.ofList hforX⟩
    | empty | replicate | set | push | pop | append | extract | copySlice
    | ofList | toLimbs | ofLimbs =>
      simp [isSymPrim] at hsym
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natLand | natLor | natXor | natShl | natShr | natPred =>
    simp [isSymPrim] at hsym

mutual

private theorem SymVal.Rel.transport {P : Fir.Program} {ρ ρ' : Env} {keep : Var → Bool}
    (hAgree : ∀ x, keep x = true → ρ.get? x = ρ'.get? x) :
    ∀ {sv : SymVal} {v : Fir.Val},
      sv.usesOnly keep = true → SymVal.Rel P ρ sv v → SymVal.Rel P ρ' sv v
  | .var x, _, hu, .var hx => .var (by rw [← hAgree x hu]; exact hx)
  | .lit l, _, _, .lit _ => .lit l
  | .erased, _, _, .erased => .erased
  | .proj _ _ _, _, hu, .proj hb has hget =>
    .proj (SymVal.Rel.transport hAgree hu hb) has hget
  | .ctor _ _, _, hu, .ctor hkey hfs =>
    .ctor hkey (SymVal.Rel.transportList hAgree hu hfs)
  | .prim _ _, _, hu, .prim hsym hargs hev =>
    .prim hsym (SymVal.Rel.transportList hAgree hu hargs) hev

private theorem SymVal.Rel.transportList {P : Fir.Program} {ρ ρ' : Env} {keep : Var → Bool}
    (hAgree : ∀ x, keep x = true → ρ.get? x = ρ'.get? x) :
    ∀ {fs : List SymVal} {vs : List Fir.Val},
      SymVal.usesOnlyList keep fs = true →
      IxCC.Sem.Forall2 (SymVal.Rel P ρ) fs vs → IxCC.Sem.Forall2 (SymVal.Rel P ρ') fs vs
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hu, .cons h1 h2 => by
    simp only [SymVal.usesOnlyList, Bool.and_eq_true] at hu
    exact .cons (SymVal.Rel.transport hAgree hu.1 h1) (SymVal.Rel.transportList hAgree hu.2 h2)

end

mutual

private theorem SymVal.equiv_sound {P : Fir.Program} {ρ : Env}
    {bound : List Var} {eqPairs : List (Var × Var)}
    (hBase : ∀ x y, isBaseEqPair bound eqPairs x y = true →
      ∃ vx vy, ρ.get? x = some vx ∧ ρ.get? y = some vy ∧ FirValKeyEq vx vy) :
    ∀ {s₁ s₂ : SymVal} {v₁ v₂ : Fir.Val},
      SymVal.equiv bound eqPairs s₁ s₂ = true →
      SymVal.Rel P ρ s₁ v₁ → SymVal.Rel P ρ s₂ v₂ → FirValKeyEq v₁ v₂
  | .var x, .var y, _, _, heq, .var h1, .var h2 => by
    obtain ⟨vx, vy, gx, gy, hkeq⟩ := hBase x y heq
    rw [h1, Option.some.injEq] at gx; subst gx
    rw [h2, Option.some.injEq] at gy; subst gy
    exact hkeq
  | .lit l₁, .lit l₂, _, _, heq, .lit _, .lit _ => by
    simp only [SymVal.equiv, beq_iff_eq] at heq; subst heq; exact .lit l₁
  | .erased, .erased, _, _, _, .erased, .erased => .erased
  | .proj _ _ _, .proj _ _ _, _, _, heq, .proj hb1 has1 hg1, .proj hb2 has2 hg2 => by
    simp only [SymVal.equiv, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨rfl, rfl⟩, hbeq⟩ := heq
    have hbk := SymVal.equiv_sound hBase hbeq hb1 hb2
    obtain ⟨fs₂', has2', hfor⟩ := hbk.asCtor_eq has1
    rw [has2, Option.some.injEq, Prod.mk.injEq] at has2'
    obtain ⟨_, hfsEq⟩ := has2'; subst hfsEq
    exact forall₂_getElem?_some hfor hg1 hg2
  | .ctor _ _, .ctor _ _, _, _, heq, .ctor hk1 hfs1, .ctor hk2 hfs2 => by
    simp only [SymVal.equiv, Bool.and_eq_true, beq_iff_eq] at heq
    exact .ctor (hk1.trans (heq.1.trans hk2.symm)) (SymVal.equivList_sound hBase heq.2 hfs1 hfs2)
  | .prim _ _, .prim _ _, _, _, heq, .prim hsym1 ha1 hev1, .prim _ ha2 hev2 => by
    simp only [SymVal.equiv, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨rfl, hargEq⟩ := heq
    have hfor := SymVal.equivList_sound hBase hargEq ha1 ha2
    obtain ⟨r₂', hev2', hkeq⟩ := primResult_isSymPrim_keyEq hsym1 hfor hev1
    rw [hev2, Sem.Result.ok.injEq] at hev2'; subst hev2'
    exact hkeq
  | .var _, .lit _, _, _, heq, _, _ | .var _, .erased, _, _, heq, _, _
  | .var _, .proj _ _ _, _, _, heq, _, _ | .var _, .ctor _ _, _, _, heq, _, _
  | .var _, .prim _ _, _, _, heq, _, _
  | .lit _, .var _, _, _, heq, _, _ | .lit _, .erased, _, _, heq, _, _
  | .lit _, .proj _ _ _, _, _, heq, _, _ | .lit _, .ctor _ _, _, _, heq, _, _
  | .lit _, .prim _ _, _, _, heq, _, _
  | .erased, .var _, _, _, heq, _, _ | .erased, .lit _, _, _, heq, _, _
  | .erased, .proj _ _ _, _, _, heq, _, _ | .erased, .ctor _ _, _, _, heq, _, _
  | .erased, .prim _ _, _, _, heq, _, _
  | .proj _ _ _, .var _, _, _, heq, _, _ | .proj _ _ _, .lit _, _, _, heq, _, _
  | .proj _ _ _, .erased, _, _, heq, _, _ | .proj _ _ _, .ctor _ _, _, _, heq, _, _
  | .proj _ _ _, .prim _ _, _, _, heq, _, _
  | .ctor _ _, .var _, _, _, heq, _, _ | .ctor _ _, .lit _, _, _, heq, _, _
  | .ctor _ _, .erased, _, _, heq, _, _ | .ctor _ _, .proj _ _ _, _, _, heq, _, _
  | .ctor _ _, .prim _ _, _, _, heq, _, _
  | .prim _ _, .var _, _, _, heq, _, _ | .prim _ _, .lit _, _, _, heq, _, _
  | .prim _ _, .erased, _, _, heq, _, _ | .prim _ _, .proj _ _ _, _, _, heq, _, _
  | .prim _ _, .ctor _ _, _, _, heq, _, _ => by
    cases heq

private theorem SymVal.equivList_sound {P : Fir.Program} {ρ : Env}
    {bound : List Var} {eqPairs : List (Var × Var)}
    (hBase : ∀ x y, isBaseEqPair bound eqPairs x y = true →
      ∃ vx vy, ρ.get? x = some vx ∧ ρ.get? y = some vy ∧ FirValKeyEq vx vy) :
    ∀ {fs₁ fs₂ : List SymVal} {vs₁ vs₂ : List Fir.Val},
      SymVal.equivList bound eqPairs fs₁ fs₂ = true →
      IxCC.Sem.Forall2 (SymVal.Rel P ρ) fs₁ vs₁ →
      IxCC.Sem.Forall2 (SymVal.Rel P ρ) fs₂ vs₂ →
      IxCC.Sem.Forall2 FirValKeyEq vs₁ vs₂
  | [], [], _, _, _, .nil, .nil => .nil
  | _ :: _, _ :: _, _, _, heq, .cons h1 t1, .cons h2 t2 => by
    simp only [SymVal.equivList, Bool.and_eq_true] at heq
    exact .cons (SymVal.equiv_sound hBase heq.1 h1 h2)
      (SymVal.equivList_sound hBase heq.2 t1 t2)
  | [], _ :: _, _, _, heq, _, _ | _ :: _, [], _, _, heq, _, _ => by cases heq

end

/-- Semantic validity of abstract facts `env` in concrete FIR environment `ρ` under
depth parameterization `allowNatRec` (`valDepth` when `true`, `ctorDepth` when `false`)
and countdown measure bound `measDepth`. -/
structure ReflEnv.Satisfies (allowNatRec : Bool) (P : Fir.Program) (cert : ShapeCert) (ρ : Env)
    (v0 : Fir.Val) (measDepth : Nat) (env : ReflEnv) : Prop where
  bound : ∀ x ∈ env.bound, ∃ vx, ρ.get? x = some vx
  eqPairs : ∀ p ∈ env.eqPairs, ∃ vx vy, ρ.get? p.1 = some vx ∧ ρ.get? p.2 = some vy ∧ FirValKeyEq vx vy
  leRoot : ∀ x ∈ env.leRoot, ∃ vx, ρ.get? x = some vx ∧ depthOf allowNatRec vx ≤ depthOf allowNatRec v0
  ltRoot : ∀ x ∈ env.ltRoot, ∃ vx, ρ.get? x = some vx ∧ depthOf allowNatRec vx < depthOf allowNatRec v0
  knownCtor : ∀ p ∈ env.knownCtor, ∃ vx fs, ρ.get? p.1 = some vx ∧ vx.asCtor P.known = some (p.2, fs)
  projs : ∀ p ∈ env.projs, ∃ vz vx fs,
    ρ.get? p.1 = some vz ∧ ρ.get? p.2.1 = some vx ∧
    vx.asCtor P.known = some (p.2.2.1, fs) ∧ fs[p.2.2.2]? = some vz
  ctorConst : ∀ p ∈ env.ctorConst, ∃ c, ρ.get? p.1 = some (.ctor c []) ∧ c.key = p.2
  pureCalls : ∀ p ∈ env.pureCalls, ∃ vz vx k,
    ρ.get? p.1 = some vz ∧ ρ.get? p.2.2 = some vx ∧
    Fir.evalCall P k p.2.1 [vx] = .ok vz ∧ checkPureUnaryFun P cert p.2.1 = true
  syms : ∀ p ∈ env.syms, ∃ vx, ρ.get? p.1 = some vx ∧ SymVal.Rel P ρ p.2 vx
  natVars : ∀ x ∈ env.natVars, ∃ n, ρ.get? x = some (.lit (.nat n))
  depthOffsets : ∀ p ∈ env.depthOffsets, ∃ vx, ρ.get? p.1 = some vx ∧ ctorDepth vx ≤ ctorDepth v0 + p.2
  sizeOffsets : ∀ p ∈ env.sizeOffsets, ∃ n, ρ.get? p.1 = some (.lit (.nat n)) ∧ n < ctorDepth v0 + p.2
  leMeasure : ∀ x ∈ env.leMeasure, ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ n ≤ measDepth
  ltMeasure : ∀ x ∈ env.ltMeasure, ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ n < measDepth

/-- `fsc` refines the checker's shapes `fsh`: a value fitting a variable's `fsc` shape fits its
`fsh` shape, and join-point shapes coincide. Code under a `caseNatBound` arm is `CodeOk` only
under such a narrowing of the enclosing shapes, while the checker keeps reading `fsh`. -/
private structure ShapesRefine (cert : ShapeCert) (fsc fsh : FunShapes) : Prop where
  var : ∀ z v, ValOk cert arrEnc (fsc.var z) v → ValOk cert arrEnc (fsh.var z) v
  joins : fsc.joins = fsh.joins

private theorem ShapesRefine.rfl' {cert : ShapeCert} {fs : FunShapes} : ShapesRefine cert fs fs :=
  ⟨fun _ _ h => h, rfl⟩

private theorem ShapesRefine.refineVar {cert : ShapeCert} {fsc fsh : FunShapes}
    (hR : ShapesRefine cert fsc fsh) (x : Var) (bound : Nat) :
    ShapesRefine cert (fsc.refineVar x bound) fsh :=
  ⟨fun z v h => hR.var z v
      (Fir.Proof.Shape.leSound arrEnc cert _ _ _ (Fir.Proof.Shape.refineVar_le fsc x bound z) h),
    (Fir.Proof.Shape.refineVar_joins fsc x bound).trans hR.joins⟩

private theorem ShapesRefine.join {cert : ShapeCert} {fsc fsh : FunShapes}
    (hR : ShapesRefine cert fsc fsh) (j : JoinId) : fsc.join j = fsh.join j := by
  simp only [FunShapes.join, hR.joins]

private theorem ShapesRefine.envOk {cert : ShapeCert} {fsc fsh : FunShapes} {ρ : Env}
    (hR : ShapesRefine cert fsc fsh) (h : EnvOk cert arrEnc fsc ρ) : EnvOk cert arrEnc fsh ρ :=
  fun y v hy => hR.var y v (h y v hy)

/-- Semantic correspondence between abstract `JpEnv` snapshots and runtime join stack `J`
relative to the current runtime environment `ρ`. Each join point is checked under its own
refinement `fse` of the checker's shapes `fsh`. -/
inductive JpEnvSat (allowNatRec : Bool) (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes)
    (v0 : Fir.Val) (measDepth : Nat) : Env → List JEntry → JpEnv → Prop where
  | nil {ρ : Env} : JpEnvSat allowNatRec P cert fsh v0 measDepth ρ [] []
  | cons {ρ : Env} {j : JoinId} {ps : List Var} {b : Code} {env0 : ReflEnv}
      {shadowed : List Var} {ρ0 : Env} {J : List JEntry} {jps : JpEnv} {fse : FunShapes}
      (henv0 : env0.Satisfies allowNatRec P cert ρ0 v0 measDepth)
      (hR0 : ShapesRefine cert fse fsh)
      (hEnvOk0 : EnvOk cert arrEnc fse ρ0)
      (hParamsOk : ParamsOk fse ps (fse.join j))
      (hBodyOk : CodeOk P cert fse b)
      (hAgree : ∀ x ∈ env0.bound, x ∉ shadowed → ρ.get? x = ρ0.get? x)
      (hrestCur : JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps)
      (hrest0 : JpEnvSat allowNatRec P cert fsh v0 measDepth ρ0 J jps) :
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ
        ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false } :: J)
        ((j, ps, b, env0, shadowed) :: jps)

private theorem JpEnvSat.weaken_shadow {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val} {measDepth : Nat} (z : Var) :
    ∀ {ρ : Env} {J : List JEntry} {jps : JpEnv},
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps →
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J (shadowJp z jps)
  | _, _, _, .nil => .nil
  | _, _, _, .cons henv0 hR0 hEnvOk0 hParamsOk hBodyOk hAgree hrestCur hrest0 =>
    .cons henv0 hR0 hEnvOk0 hParamsOk hBodyOk
      (fun x hx hnot => hAgree x hx (fun hm => hnot (List.mem_cons_of_mem z hm)))
      (weaken_shadow z hrestCur) (weaken_shadow z hrest0)

private theorem JpEnvSat.insert_var {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val} {measDepth : Nat} (z : Var) (v : Fir.Val) :
    ∀ {ρ : Env} {J : List JEntry} {jps : JpEnv},
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps →
      JpEnvSat allowNatRec P cert fsh v0 measDepth (ρ.insert z v) J (shadowJp z jps)
  | _, _, _, .nil => .nil
  | _, _, _, .cons (shadowed := sh) henv0 hR0 hEnvOk0 hParamsOk hBodyOk hAgree hrestCur hrest0 =>
    .cons henv0 hR0 hEnvOk0 hParamsOk hBodyOk
      (fun x hx hnot => by
        have hne : z ≠ x := fun heq => hnot (heq ▸ List.mem_cons_self)
        have hnot' : x ∉ sh := fun hm => hnot (List.mem_cons_of_mem z hm)
        rw [FirFacts.get?_insert_ne _ v hne]
        exact hAgree x hx hnot')
      (insert_var z v hrestCur) (weaken_shadow z hrest0)

private theorem JpEnvSat.bindAll_vars {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val} {measDepth : Nat} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ : Env} {J : List JEntry} {jps : JpEnv},
      ps.length = vs.length →
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps →
      JpEnvSat allowNatRec P cert fsh v0 measDepth (Fir.bindAll ρ ps vs) J (shadowJpList ps jps)
  | [], [], _, _, _, _, hs => hs
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, _, _, _, hlen, hs => by
    simp only [Fir.bindAll, shadowJpList, List.foldl_cons]
    exact bindAll_vars (by simp at hlen; exact hlen) (hs.insert_var p v)

private theorem lookupJpEnv_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val} {measDepth : Nat}
    {j : JoinId} {ps : List Var} {b : Code} {env0 : ReflEnv} {sh : List Var} {restJps : JpEnv} :
    ∀ {ρ : Env} {J : List JEntry} {jps : JpEnv},
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps →
      lookupJpEnv j jps = some ((ps, b, env0, sh), restJps) →
      ∃ ρ0 restJ fse,
        lookupJ j J = some ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false }, restJ) ∧
        env0.Satisfies allowNatRec P cert ρ0 v0 measDepth ∧
        ShapesRefine cert fse fsh ∧
        EnvOk cert arrEnc fse ρ0 ∧
        ParamsOk fse ps (fse.join j) ∧
        CodeOk P cert fse b ∧
        (∀ x ∈ env0.bound, x ∉ sh → ρ.get? x = ρ0.get? x) ∧
        JpEnvSat allowNatRec P cert fsh v0 measDepth ρ0 restJ restJps
  | _, _, _, .nil, h => by simp [lookupJpEnv] at h
  | _, _, _, .cons (j := j') henv0 hR0 hEnvOk0 hParamsOk hBodyOk hAgree hrestCur hrest0, h => by
    simp only [lookupJpEnv] at h
    by_cases heq : j' = j
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, _, _, by simp [lookupJ], henv0, hR0, hEnvOk0, hParamsOk, hBodyOk, hAgree, hrest0⟩
    · have hb : (j' == j) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ρ0, restJ, fse, hlook, hs1, hs0, hs2, hs3, hs4, hs5, hs6⟩ := lookupJpEnv_sound hrestCur h
      exact ⟨ρ0, restJ, fse, by simp [lookupJ, heq, hlook], hs1, hs0, hs2, hs3, hs4, hs5, hs6⟩

private theorem ReflEnv.Satisfies.killVar_sat {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 v : Fir.Val} {measDepth : Nat} {env : ReflEnv} {z : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) :
    (env.killVar z).Satisfies allowNatRec P cert (ρ.insert z v) v0 measDepth where
  bound x hx := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hx
    obtain ⟨vx, hget⟩ := hs.bound x hx.1
    exact ⟨vx, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hx.2)]; exact hget⟩
  eqPairs p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
    obtain ⟨vx, vy, h1, h2, heq⟩ := hs.eqPairs p hp.1
    exact ⟨vx, vy, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2.1)]; exact h1,
      by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2.2)]; exact h2, heq⟩
  leRoot x hx := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hx
    obtain ⟨vx, hget, hle⟩ := hs.leRoot x hx.1
    exact ⟨vx, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hx.2)]; exact hget, hle⟩
  ltRoot x hx := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hx
    obtain ⟨vx, hget, hlt⟩ := hs.ltRoot x hx.1
    exact ⟨vx, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hx.2)]; exact hget, hlt⟩
  knownCtor p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hp
    obtain ⟨vx, fs, hget, has⟩ := hs.knownCtor p hp.1
    exact ⟨vx, fs, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2)]; exact hget, has⟩
  projs p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
    obtain ⟨vz, vx, fs, h1, h2, has, hget⟩ := hs.projs p hp.1
    exact ⟨vz, vx, fs, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2.1)]; exact h1,
      by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2.2)]; exact h2, has, hget⟩
  ctorConst p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hp
    obtain ⟨c, hget, hkey⟩ := hs.ctorConst p hp.1
    exact ⟨c, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2)]; exact hget, hkey⟩
  pureCalls p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
    obtain ⟨vz, vx, k, h1, h2, hev, hc⟩ := hs.pureCalls p hp.1
    exact ⟨vz, vx, k, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2.1)]; exact h1,
      by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2.2)]; exact h2, hev, hc⟩
  syms p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true] at hp
    have hne : p.1 ≠ z := bne_iff_ne.mp hp.2.1
    obtain ⟨vx, hget, hrel⟩ := hs.syms p hp.1
    have hAgree : ∀ w, (w != z) = true → ρ.get? w = (ρ.insert z v).get? w := fun w hw =>
      (FirFacts.get?_insert_ne ρ v (Ne.symm (bne_iff_ne.mp hw))).symm
    exact ⟨vx, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hne)]; exact hget,
      SymVal.Rel.transport hAgree hp.2.2 hrel⟩
  natVars x hx := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hx
    obtain ⟨n, hget⟩ := hs.natVars x hx.1
    exact ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hx.2)]; exact hget⟩
  depthOffsets p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hp
    obtain ⟨vx, hget, hdep⟩ := hs.depthOffsets p hp.1
    exact ⟨vx, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2)]; exact hget, hdep⟩
  sizeOffsets p hp := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hp
    obtain ⟨n, hget, hlt⟩ := hs.sizeOffsets p hp.1
    exact ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hp.2)]; exact hget, hlt⟩
  leMeasure x hx := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hx
    obtain ⟨n, hget, hle⟩ := hs.leMeasure x hx.1
    exact ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hx.2)]; exact hget, hle⟩
  ltMeasure x hx := by
    simp only [ReflEnv.killVar, List.mem_filter, bne_iff_ne] at hx
    obtain ⟨n, hget, hlt⟩ := hs.ltMeasure x hx.1
    exact ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hx.2)]; exact hget, hlt⟩

private theorem ReflEnv.Satisfies.findDepthOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv} {x : Var} {d : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) (hf : env.findDepthOffset? x = some d) :
    ∃ vx, ρ.get? x = some vx ∧ ctorDepth vx ≤ ctorDepth v0 + d := by
  unfold ReflEnv.findDepthOffset? at hf
  cases hfind : env.depthOffsets.find? (fun p => p.1 == x) with
  | none => simp [hfind] at hf
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    obtain ⟨vx, hget, hdep⟩ := hs.depthOffsets p hmem
    rw [hp1] at hget
    exact ⟨vx, hget, hf ▸ hdep⟩

private theorem ReflEnv.Satisfies.findSizeOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv} {x : Var} {d : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) (hf : env.findSizeOffset? x = some d) :
    ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ n < ctorDepth v0 + d := by
  unfold ReflEnv.findSizeOffset? at hf
  cases hfind : env.sizeOffsets.find? (fun p => p.1 == x) with
  | none => simp [hfind] at hf
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    obtain ⟨n, hget, hlt⟩ := hs.sizeOffsets p hmem
    rw [hp1] at hget
    exact ⟨n, hget, hf ▸ hlt⟩

private theorem ReflEnv.Satisfies.argSizeOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 v : Fir.Val} {measDepth : Nat} {env : ReflEnv} {a : Arg} {d : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hf : env.argSizeOffset? a = some d) (hev : a.eval ρ = some v) :
    ∃ n, v = .lit (.nat n) ∧ n < ctorDepth v0 + d := by
  cases a with
  | var u =>
    simp only [ReflEnv.argSizeOffset?] at hf
    simp only [Fir.Arg.eval] at hev
    obtain ⟨n, hgu, hlt⟩ := hs.findSizeOffset?_sound hf
    rw [hev, Option.some.injEq] at hgu; subst hgu
    exact ⟨n, rfl, hlt⟩
  | lit _ | erased => simp [ReflEnv.argSizeOffset?] at hf

private theorem ReflEnv.Satisfies.argDepthOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 v : Fir.Val} {measDepth : Nat} {env : ReflEnv} {a : Arg} {d : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hf : env.argDepthOffset? a = some d) (hev : a.eval ρ = some v) :
    ctorDepth v ≤ ctorDepth v0 + d := by
  cases a with
  | var u =>
    simp only [ReflEnv.argDepthOffset?] at hf
    simp only [Fir.Arg.eval] at hev
    obtain ⟨vu, hgu, hdep⟩ := hs.findDepthOffset?_sound hf
    rw [hev, Option.some.injEq] at hgu; subst hgu
    exact hdep
  | lit l =>
    simp only [Fir.Arg.eval, Option.some.injEq] at hev; subst hev
    simp [ctorDepth]
  | erased =>
    simp only [Fir.Arg.eval, Option.some.injEq] at hev; subst hev
    simp [ctorDepth]

private theorem ReflEnv.Satisfies.pairDepthOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 vx vy : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {x y : Var} {δ : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hf : env.pairDepthOffset? x y = some δ)
    (hgx : ρ.get? x = some vx) (hgy : ρ.get? y = some vy) (hkeq : FirValKeyEq vx vy) :
    ctorDepth vx ≤ ctorDepth v0 + δ := by
  unfold ReflEnv.pairDepthOffset? at hf
  cases hfx : env.findDepthOffset? x with
  | none =>
    cases hfy : env.findDepthOffset? y with
    | none => simp [hfx, hfy] at hf
    | some dy =>
      simp only [hfx, hfy, Option.some.injEq] at hf; subst hf
      obtain ⟨vy', hgy', hdep⟩ := hs.findDepthOffset?_sound hfy
      rw [hgy, Option.some.injEq] at hgy'; subst hgy'
      rw [ctorDepth_eq_of_keyEq hkeq]; exact hdep
  | some dx =>
    cases hfy : env.findDepthOffset? y with
    | none =>
      simp only [hfx, hfy, Option.some.injEq] at hf; subst hf
      obtain ⟨vx', hgx', hdep⟩ := hs.findDepthOffset?_sound hfx
      rw [hgx, Option.some.injEq] at hgx'; subst hgx'
      exact hdep
    | some dy =>
      simp only [hfx, hfy, Option.some.injEq] at hf; subst hf
      obtain ⟨vx', hgx', hdepx⟩ := hs.findDepthOffset?_sound hfx
      obtain ⟨vy', hgy', hdepy⟩ := hs.findDepthOffset?_sound hfy
      rw [hgx, Option.some.injEq] at hgx'; subst hgx'
      rw [hgy, Option.some.injEq] at hgy'; subst hgy'
      have heqD : ctorDepth vx = ctorDepth vy := ctorDepth_eq_of_keyEq hkeq
      by_cases hle : dx ≤ dy
      · have hminEq : Nat.min dx dy = dx := Nat.min_eq_left hle
        rw [hminEq]; exact hdepx
      · have hminEq : Nat.min dx dy = dy := Nat.min_eq_right (Nat.le_of_not_le hle)
        rw [hminEq, heqD]; exact hdepy

private theorem listMaxOpt_args_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) :
    ∀ {as : List Arg} {vs : List Fir.Val} {d : Nat},
      Fir.evalArgs ρ as = some vs →
      listMaxOpt (as.map env.argDepthOffset?) = some d →
      ∀ v ∈ vs, ctorDepth v ≤ ctorDepth v0 + d
  | [], vs, _, hev, _, v, hv => by
    rw [Fir.evalArgs_nil, Option.some.injEq] at hev; subst hev; cases hv
  | a :: rest, vs, d, hev, hmax, v, hv => by
    rw [Fir.evalArgs_cons] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some va =>
      rw [ha] at hev
      cases hrest : Fir.evalArgs ρ rest with
      | none => simp [hrest] at hev
      | some vrs =>
        simp only [hrest, Option.bind_some, Option.map_some, Option.some.injEq] at hev
        subst hev
        simp only [List.map_cons] at hmax
        cases hoa : env.argDepthOffset? a with
        | none => simp [hoa, listMaxOpt] at hmax
        | some da =>
          simp only [hoa, listMaxOpt] at hmax
          cases hm : listMaxOpt (rest.map env.argDepthOffset?) with
          | none => simp [hm] at hmax
          | some dr =>
            simp only [hm, Option.map_some, Option.some.injEq] at hmax
            subst hmax
            rcases List.mem_cons.mp hv with rfl | htl
            · have hda := hs.argDepthOffset?_sound hoa ha
              exact hda.trans (Nat.add_le_add_left (Nat.le_max_left da dr) _)
            · have hdr := listMaxOpt_args_sound hs hrest hm v htl
              exact hdr.trans (Nat.add_le_add_left (Nat.le_max_right da dr) _)

private theorem ReflEnv.Satisfies.findSym?_rel {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {x : Var} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) (hf : env.findSym? x = some sv) :
    ∃ vx, ρ.get? x = some vx ∧ SymVal.Rel P ρ sv vx := by
  unfold ReflEnv.findSym? at hf
  cases hfind : env.syms.find? (fun p => p.1 == x) with
  | none => simp [hfind] at hf
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    obtain ⟨vx, hget, hrel⟩ := hs.syms p hmem
    rw [hp1] at hget
    exact ⟨vx, hget, hf ▸ hrel⟩

private theorem ReflEnv.Satisfies.symOf_rel {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 vx : Fir.Val} {measDepth : Nat} {env : ReflEnv} {x : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) (hgx : ρ.get? x = some vx) :
    SymVal.Rel P ρ (env.symOf x) vx := by
  unfold ReflEnv.symOf
  cases hf : env.findSym? x with
  | none => exact .var hgx
  | some sv =>
    obtain ⟨vx', hgx', hrel⟩ := hs.findSym?_rel hf
    rw [hgx, Option.some.injEq] at hgx'; subst hgx'
    exact hrel

private theorem ReflEnv.Satisfies.argSym_rel {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 v : Fir.Val} {measDepth : Nat} {env : ReflEnv} {a : Arg}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) (hev : a.eval ρ = some v) :
    SymVal.Rel P ρ (env.argSym a) v := by
  cases a with
  | var u =>
    simp only [Fir.Arg.eval] at hev
    exact hs.symOf_rel hev
  | lit l =>
    simp only [Fir.Arg.eval, Option.some.injEq] at hev; subst hev
    exact .lit l
  | erased =>
    simp only [Fir.Arg.eval, Option.some.injEq] at hev; subst hev
    exact .erased

private theorem ReflEnv.Satisfies.isBaseEqPair_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv} {x y : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (heq : isBaseEqPair env.bound env.eqPairs x y = true) :
    ∃ vx vy, ρ.get? x = some vx ∧ ρ.get? y = some vy ∧ FirValKeyEq vx vy := by
  unfold isBaseEqPair at heq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem] at heq
  rcases heq with ⟨rfl, hmem⟩ | ⟨p, hpMem, hxy⟩
  · obtain ⟨vx, hget⟩ := hs.bound x hmem
    exact ⟨vx, vx, hget, hget, FirValKeyEq.refl vx⟩
  · obtain ⟨vx, vy, h1, h2, hk⟩ := hs.eqPairs p hpMem
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨vx, vy, h1, h2, hk⟩
    · exact ⟨vy, vx, h2, h1, hk.symm⟩

private theorem ReflEnv.Satisfies.isEqPair_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv} {x y : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (heq : env.isEqPair x y = true) :
    ∃ vx vy, ρ.get? x = some vx ∧ ρ.get? y = some vy ∧ FirValKeyEq vx vy := by
  unfold ReflEnv.isEqPair at heq
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at heq
  rcases heq with hBase | ⟨⟨hxMem, hyMem⟩, hSym⟩
  · exact hs.isBaseEqPair_sound hBase
  · obtain ⟨vx, hgx⟩ := hs.bound x hxMem
    obtain ⟨vy, hgy⟩ := hs.bound y hyMem
    exact ⟨vx, vy, hgx, hgy,
      SymVal.equiv_sound (fun _ _ hb => hs.isBaseEqPair_sound hb) hSym
        (hs.symOf_rel hgx) (hs.symOf_rel hgy)⟩

private theorem ReflEnv.Satisfies.findCtorConst?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {x : Var} {tc : CtorKey}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hf : env.findCtorConst? x = some tc) :
    ∃ c, ρ.get? x = some (.ctor c []) ∧ c.key = tc := by
  unfold ReflEnv.findCtorConst? at hf
  cases hfind : env.ctorConst.find? (fun p => p.1 == x) with
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    obtain ⟨c, hget, hkey⟩ := hs.ctorConst p hmem
    rw [hp1] at hget
    exact ⟨c, hget, hkey.trans hf⟩
  | none =>
    simp only [hfind, Option.map_none] at hf
    cases hfs : env.findSym? x with
    | none => simp [hfs] at hf
    | some sv =>
      simp only [hfs] at hf
      cases sv with
      | ctor k args =>
        cases args with
        | nil =>
          simp only [Option.some.injEq] at hf; subst hf
          obtain ⟨vx, hgx, hrel⟩ := hs.findSym?_rel hfs
          cases hrel with
          | ctor hk hfor =>
            cases hfor
            exact ⟨_, hgx, hk⟩
        | cons _ _ => simp at hf
      | var _ | lit _ | erased | proj _ _ _ | prim _ _ => simp at hf

private theorem ReflEnv.Satisfies.findEqKnownCtor?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {x : Var} {k : CtorKey}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hf : env.findEqKnownCtor? x = some k) :
    ∃ vx fs, ρ.get? x = some vx ∧ vx.asCtor P.known = some (k, fs) := by
  unfold ReflEnv.findEqKnownCtor? at hf
  cases hfind : env.knownCtor.find? (fun p => env.isEqPair x p.1) with
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hf
    have hmem := List.mem_of_find?_eq_some hfind
    have heqp : env.isEqPair x p.1 = true := by simpa using List.find?_some hfind
    obtain ⟨vx, vy, hgetx, hgety, hkeyEq⟩ := hs.isEqPair_sound heqp
    obtain ⟨vy', fs', hgety', hasy⟩ := hs.knownCtor p hmem
    rw [hgety, Option.some.injEq] at hgety'; subst hgety'
    obtain ⟨fs, hasx, _⟩ := hkeyEq.symm.asCtor_eq hasy
    exact ⟨vx, fs, hgetx, hf ▸ hasx⟩
  | none =>
    simp only [hfind, Option.map_none] at hf
    cases hfs : env.findSym? x with
    | none => simp [hfs] at hf
    | some sv =>
      simp only [hfs] at hf
      cases sv with
      | ctor ck args =>
        simp only [Option.some.injEq] at hf; subst hf
        obtain ⟨vx, hgx, hrel⟩ := hs.findSym?_rel hfs
        cases hrel with
        | ctor hk _ => exact ⟨_, _, hgx, by rw [Fir.Val.asCtor, hk]⟩
      | var _ | lit _ | erased | proj _ _ _ | prim _ _ => simp at hf

private theorem ReflEnv.Satisfies.findKnownCtorConst?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {fsh : FunShapes} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat}
    {env : ReflEnv} {x : Var} {tc : CtorKey}
    (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hf : env.findKnownCtorConst? fsh x = some tc) :
    ∃ c, ρ.get? x = some (.ctor c []) ∧ c.key = tc := by
  unfold ReflEnv.findKnownCtorConst? at hf
  cases hcc : env.findCtorConst? x with
  | some k =>
    simp only [hcc, Option.some.injEq] at hf; subst hf
    exact hs.findCtorConst?_sound hcc
  | none =>
    simp only [hcc] at hf
    cases hσ : fsh.var x with
    | «enum» ind =>
      simp only [hσ, isEnumShape, ↓reduceIte] at hf
      obtain ⟨vx, fs, hgetx, hasx⟩ := hs.findEqKnownCtor?_sound hf
      have hvxOk : ValOk cert arrEnc (.enum ind) vx := hσ ▸ hEnvOk x vx hgetx
      obtain ⟨c, rfl⟩ : ∃ c, vx = .ctor c [] := by cases hvxOk; exact ⟨_, rfl⟩
      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasx
      exact ⟨c, hgetx, hasx.1⟩
    | any | irr | nat | natLt _ | word _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
      simp [hσ, isEnumShape] at hf

private theorem findDecideOut?_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {retTrue : CtorKey} {g : FunId} {env : ReflEnv} {ρ : Env} {v0 : Fir.Val}
    {measDepth : Nat} {x : Var} {outTrue : CtorKey}
    (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (h : findDecideOut? P fsh retTrue g env x = some outTrue) :
    ∃ cx c', ρ.get? x = some (.ctor cx []) ∧
      Fir.evalCall P 1 g [.ctor cx []] = .ok (.ctor c' []) ∧ c'.key = outTrue := by
  unfold findDecideOut? at h
  cases hfc : env.findKnownCtorConst? fsh x with
  | none => simp [hfc] at h
  | some tcx =>
    simp only [hfc] at h
    obtain ⟨cx, hgx, hkx⟩ := hs.findKnownCtorConst?_sound hEnvOk hfc
    by_cases hd1 : checkDecideFun P g tcx retTrue = true
    · simp only [hd1, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨c', hev, hkey⟩ := evalCall_decide_true hd1 hkx
      exact ⟨cx, c', hgx, hev, hkey⟩
    · have hdf1 : checkDecideFun P g tcx retTrue = false := Bool.eq_false_iff.mpr hd1
      simp only [hdf1, Bool.false_eq_true, ↓reduceIte] at h
      cases hbt : P.known.boolTrue with
      | none => simp [hbt] at h
      | some bt =>
        simp only [hbt] at h
        by_cases hd2 : checkDecideFun P g tcx bt = true
        · simp only [hd2, ↓reduceIte, Option.some.injEq] at h; subst h
          obtain ⟨c', hev, hkey⟩ := evalCall_decide_true hd2 hkx
          exact ⟨cx, c', hgx, hev, hkey⟩
        · have hdf2 : checkDecideFun P g tcx bt = false := Bool.eq_false_iff.mpr hd2
          simp [hdf2] at h

private theorem evalArgs_argSym_rel {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) :
    ∀ {as : List Arg} {vs : List Fir.Val},
      Fir.evalArgs ρ as = some vs →
      IxCC.Sem.Forall2 (SymVal.Rel P ρ) (as.map env.argSym) vs
  | [], vs, h => by
    rw [Fir.evalArgs_nil, Option.some.injEq] at h; subst h; exact .nil
  | a :: rest, vs, h => by
    rw [Fir.evalArgs_cons] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some va =>
      rw [ha] at h
      cases hr : Fir.evalArgs ρ rest with
      | none => simp [hr] at h
      | some vrs =>
        simp only [hr, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        exact .cons (hs.argSym_rel ha) (evalArgs_argSym_rel hs hr)

private theorem usesOnlyList_of_all {keep : Var → Bool} :
    ∀ {ss : List SymVal},
      ss.all (fun s => decide (s.depth < 7) && s.usesOnly keep) = true →
      SymVal.usesOnlyList keep ss = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [SymVal.usesOnlyList, h.1.2, usesOnlyList_of_all h.2, Bool.and_self]

private theorem ctorSym?_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert} {ρ : Env}
    {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv} {z : Var} {ci : Fir.CtorInfo} {as : List Arg}
    {vs : List Fir.Val} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hev : Fir.evalArgs ρ as = some vs)
    (hcs : ctorSym? env z ci.key as = some sv) :
    SymVal.Rel P (ρ.insert z (.ctor ci vs)) sv (.ctor ci vs) := by
  unfold ctorSym? at hcs
  dsimp only at hcs
  split at hcs
  · rename_i hAll
    simp only [Option.some.injEq] at hcs; subst hcs
    have hAgree : ∀ w, (w != z) = true → ρ.get? w = (ρ.insert z (.ctor ci vs)).get? w := fun w hw =>
      (FirFacts.get?_insert_ne ρ (.ctor ci vs) (Ne.symm (bne_iff_ne.mp hw))).symm
    exact .ctor rfl (SymVal.Rel.transportList hAgree (usesOnlyList_of_all hAll) (evalArgs_argSym_rel hs hev))
  · cases hcs

private theorem primSym?_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert} {ρ : Env}
    {v0 v : Fir.Val} {measDepth : Nat} {env : ReflEnv} {z : Var} {op : IxCC.Lam.Prim}
    {as : List Arg} {vs : List Fir.Val} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hsym : isSymPrim op = true)
    (hevArgs : Fir.evalArgs ρ as = some vs)
    (hevPrim : Fir.primResult P op vs = .ok v)
    (hps : primSym? env z op as = some sv) :
    SymVal.Rel P (ρ.insert z v) sv v := by
  unfold primSym? at hps
  dsimp only at hps
  split at hps
  · rename_i hAll
    simp only [Option.some.injEq] at hps; subst hps
    have hAgree : ∀ w, (w != z) = true → ρ.get? w = (ρ.insert z v).get? w := fun w hw =>
      (FirFacts.get?_insert_ne ρ v (Ne.symm (bne_iff_ne.mp hw))).symm
    exact .prim hsym
      (SymVal.Rel.transportList hAgree (usesOnlyList_of_all hAll) (evalArgs_argSym_rel hs hevArgs))
      hevPrim
  · cases hps

private theorem projSym?_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert} {ρ : Env}
    {v0 vx vz : Fir.Val} {measDepth : Nat} {fs : List Fir.Val} {env : ReflEnv} {z x : Var}
    {c : CtorKey} {i : Nat} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hgx : ρ.get? x = some vx)
    (has : vx.asCtor P.known = some (c, fs))
    (hfsi : fs[i]? = some vz)
    (hps : projSym? env z x c i = some sv) :
    SymVal.Rel P (ρ.insert z vz) sv vz := by
  have hrx : SymVal.Rel P ρ (env.symOf x) vx := hs.symOf_rel hgx
  have hAgree : ∀ w, (w != z) = true → ρ.get? w = (ρ.insert z vz).get? w := fun w hw =>
    (FirFacts.get?_insert_ne ρ vz (Ne.symm (bne_iff_ne.mp hw))).symm
  unfold projSym? at hps
  cases hsx : env.symOf x with
  | ctor c' sfs =>
    rw [hsx] at hrx hps
    dsimp only at hps
    split at hps
    · cases hget : sfs[i]? with
      | none => simp only [hget] at hps; cases hps
      | some fi =>
        simp only [hget] at hps
        split at hps
        · rename_i hu
          simp only [Option.some.injEq] at hps; subst hps
          cases hrx with
          | ctor _ hfor =>
            simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
            obtain ⟨_, rfl⟩ := has
            exact SymVal.Rel.transport hAgree hu (forall₂_getElem?_some hfor hget hfsi)
        · cases hps
    · cases hps
  | var _ | lit _ | erased | proj _ _ _ | prim _ _ =>
    rw [hsx] at hrx hps
    dsimp only at hps
    split at hps
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [Option.some.injEq] at hps; subst hps
      exact .proj (SymVal.Rel.transport hAgree hcond.2 hrx) has hfsi
    · cases hps

private theorem bindAliasEnv_sat {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert} {ρ : Env}
    {v0 vu : Fir.Val} {measDepth : Nat} {env : ReflEnv} {z u : Var} {isNat : Bool}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) (hgetu : ρ.get? u = some vu)
    (hIsNat : isNat = true → ∃ n, vu = .lit (.nat n)) :
    (bindAliasEnv env z u isNat).Satisfies allowNatRec P cert (ρ.insert z vu) v0 measDepth := by
  have hKill := hs.killVar_sat (z := z) (v := vu)
  constructor
  · intro x hx
    simp only [bindAliasEnv, List.mem_cons] at hx
    rcases hx with rfl | hOld
    · exact ⟨vu, Src.NatMap.get?_insert_self _ _ _⟩
    · exact hKill.bound x hOld
  · intro p hp
    simp only [bindAliasEnv, List.mem_append] at hp
    rcases hp with (hSelf | hTrans) | hOld
    · split at hSelf
      · rename_i hne
        simp only [List.mem_singleton] at hSelf; subst hSelf
        have hne' : u ≠ z := bne_iff_ne.mp hne
        exact ⟨vu, vu, Src.NatMap.get?_insert_self _ _ _,
          by rw [FirFacts.get?_insert_ne ρ vu hne'.symm]; exact hgetu, FirValKeyEq.refl vu⟩
      · cases hSelf
    · rw [List.mem_filterMap] at hTrans
      obtain ⟨q, hqMem, hqSome⟩ := hTrans
      have hqMemOrig : q ∈ env.eqPairs ∧ q.1 ≠ z ∧ q.2 ≠ z := by
        simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hqMem
        exact ⟨hqMem.1, hqMem.2.1, hqMem.2.2⟩
      obtain ⟨v1, v2, hg1, hg2, hkeq⟩ := hs.eqPairs q hqMemOrig.1
      split at hqSome
      · rename_i hq1
        have hq1Eq : q.1 = u := beq_iff_eq.mp hq1
        simp only [Option.some.injEq] at hqSome; subst hqSome
        rw [hq1Eq, hgetu, Option.some.injEq] at hg1; subst hg1
        exact ⟨vu, v2, Src.NatMap.get?_insert_self _ _ _,
          by rw [FirFacts.get?_insert_ne ρ vu hqMemOrig.2.2.symm]; exact hg2, hkeq⟩
      · split at hqSome
        · rename_i hq2
          have hq2Eq : q.2 = u := beq_iff_eq.mp hq2
          simp only [Option.some.injEq] at hqSome; subst hqSome
          rw [hq2Eq, hgetu, Option.some.injEq] at hg2; subst hg2
          exact ⟨v1, vu, by rw [FirFacts.get?_insert_ne ρ vu hqMemOrig.2.1.symm]; exact hg1,
            Src.NatMap.get?_insert_self _ _ _, hkeq⟩
        · cases hqSome
    · exact hKill.eqPairs p hOld
  · intro x hx
    simp only [bindAliasEnv] at hx
    split at hx
    · rename_i hle
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hOld
      · obtain ⟨vu', hgu', hdep⟩ := hs.leRoot u (List.contains_iff_mem.mp hle)
        rw [hgetu, Option.some.injEq] at hgu'; subst hgu'
        exact ⟨vu, Src.NatMap.get?_insert_self _ _ _, hdep⟩
      · exact hKill.leRoot x hOld
    · exact hKill.leRoot x hx
  · intro x hx
    simp only [bindAliasEnv] at hx
    split at hx
    · rename_i hlt
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hOld
      · obtain ⟨vu', hgu', hdep⟩ := hs.ltRoot u (List.contains_iff_mem.mp hlt)
        rw [hgetu, Option.some.injEq] at hgu'; subst hgu'
        exact ⟨vu, Src.NatMap.get?_insert_self _ _ _, hdep⟩
      · exact hKill.ltRoot x hOld
    · exact hKill.ltRoot x hx
  · intro p hp
    simp only [bindAliasEnv, List.mem_append] at hp
    rcases hp with hNew | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨q, hqMem, hqSome⟩ := hNew
      split at hqSome
      · rename_i hq1
        have hq1Eq : q.1 = u := beq_iff_eq.mp hq1
        simp only [Option.some.injEq] at hqSome; subst hqSome
        obtain ⟨vx, fs, hgx, has⟩ := hs.knownCtor q hqMem
        rw [hq1Eq, hgetu, Option.some.injEq] at hgx; subst hgx
        exact ⟨vu, fs, Src.NatMap.get?_insert_self _ _ _, has⟩
      · cases hqSome
    · exact hKill.knownCtor p hOld
  · intro p hp; exact hKill.projs p hp
  · intro p hp
    simp only [bindAliasEnv, List.mem_append] at hp
    rcases hp with hNew | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨q, hqMem, hqSome⟩ := hNew
      split at hqSome
      · rename_i hq1
        have hq1Eq : q.1 = u := beq_iff_eq.mp hq1
        simp only [Option.some.injEq] at hqSome; subst hqSome
        obtain ⟨c, hgc, hkey⟩ := hs.ctorConst q hqMem
        rw [hq1Eq, hgetu, Option.some.injEq] at hgc; subst hgc
        exact ⟨c, Src.NatMap.get?_insert_self _ _ _, hkey⟩
      · cases hqSome
    · exact hKill.ctorConst p hOld
  · intro p hp; exact hKill.pureCalls p hp
  · intro p hp
    simp only [bindAliasEnv] at hp
    split at hp
    · rename_i hu
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hOld
      · have hAgree : ∀ w, (w != z) = true → ρ.get? w = (ρ.insert z vu).get? w := fun w hw =>
          (FirFacts.get?_insert_ne ρ vu (Ne.symm (bne_iff_ne.mp hw))).symm
        exact ⟨vu, Src.NatMap.get?_insert_self _ _ _,
          SymVal.Rel.transport hAgree hu (hs.symOf_rel hgetu)⟩
      · exact hKill.syms p hOld
    · exact hKill.syms p hp
  · intro x hx
    simp only [bindAliasEnv] at hx
    split at hx
    · rename_i hnat
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hOld
      · simp only [Bool.or_eq_true, List.contains_iff_mem] at hnat
        rcases hnat with hIn | huMem
        · obtain ⟨n, hvu⟩ := hIsNat hIn
          rw [hvu]; exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
        · obtain ⟨n, hgu'⟩ := hs.natVars u huMem
          rw [hgetu, Option.some.injEq] at hgu'
          rw [hgu']; exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
      · exact hKill.natVars x hOld
    · exact hKill.natVars x hx
  · intro p hp
    simp only [bindAliasEnv] at hp
    split at hp
    · rename_i hIn
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hOld
      · obtain ⟨n, hvu⟩ := hIsNat hIn
        exact ⟨vu, Src.NatMap.get?_insert_self _ _ _, by rw [hvu]; simp [ctorDepth]⟩
      · exact hKill.depthOffsets p hOld
    · cases hfu : env.findDepthOffset? u with
      | none => simp only [hfu] at hp; exact hKill.depthOffsets p hp
      | some du =>
        simp only [hfu, List.mem_cons] at hp
        rcases hp with rfl | hOld
        · obtain ⟨vu', hgu', hdep⟩ := hs.findDepthOffset?_sound hfu
          rw [hgetu, Option.some.injEq] at hgu'; subst hgu'
          exact ⟨vu, Src.NatMap.get?_insert_self _ _ _, hdep⟩
        · exact hKill.depthOffsets p hOld
  · intro p hp
    simp only [bindAliasEnv] at hp
    cases hfu : env.findSizeOffset? u with
    | none => simp only [hfu] at hp; exact hKill.sizeOffsets p hp
    | some du =>
      simp only [hfu, List.mem_cons] at hp
      rcases hp with rfl | hOld
      · obtain ⟨n, hgu', hlt⟩ := hs.findSizeOffset?_sound hfu
        rw [hgetu, Option.some.injEq] at hgu'; subst hgu'
        exact ⟨n, Src.NatMap.get?_insert_self _ _ _, hlt⟩
      · exact hKill.sizeOffsets p hOld
  · intro x hx
    simp only [bindAliasEnv] at hx
    split at hx
    · rename_i hle
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hOld
      · obtain ⟨n, hgu', hdep⟩ := hs.leMeasure u (List.contains_iff_mem.mp hle)
        rw [hgetu, Option.some.injEq] at hgu'; subst hgu'
        exact ⟨n, Src.NatMap.get?_insert_self _ _ _, hdep⟩
      · exact hKill.leMeasure x hOld
    · exact hKill.leMeasure x hx
  · intro x hx
    simp only [bindAliasEnv] at hx
    split at hx
    · rename_i hlt
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hOld
      · obtain ⟨n, hgu', hdep⟩ := hs.ltMeasure u (List.contains_iff_mem.mp hlt)
        rw [hgetu, Option.some.injEq] at hgu'; subst hgu'
        exact ⟨n, Src.NatMap.get?_insert_self _ _ _, hdep⟩
      · exact hKill.ltMeasure x hOld
    · exact hKill.ltMeasure x hx

private theorem evalArgs_of_argBound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth) :
    ∀ {as : List Arg}, as.all (argBound env) = true →
      ∃ vs, Fir.evalArgs ρ as = some vs ∧ vs.length = as.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, hrest, hlen⟩ := evalArgs_of_argBound hs h.2
    cases a with
    | var u =>
      simp only [argBound, List.contains_iff_mem] at h
      obtain ⟨vu, hget⟩ := hs.bound u h.1
      refine ⟨vu :: vs, ?_, by simp [hlen]⟩
      rw [Fir.evalArgs_cons]; simp [Fir.Arg.eval, hget, hrest]
    | lit l =>
      refine ⟨.lit l :: vs, ?_, by simp [hlen]⟩
      rw [Fir.evalArgs_cons]; simp [Fir.Arg.eval, hrest]
    | erased =>
      refine ⟨.erased :: vs, ?_, by simp [hlen]⟩
      rw [Fir.evalArgs_cons]; simp [Fir.Arg.eval, hrest]

private theorem foldl_killVar_sat {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {v0 : Fir.Val} {measDepth : Nat} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ0 : Env} {env0 : ReflEnv},
      ps.length = vs.length →
      env0.Satisfies allowNatRec P cert ρ0 v0 measDepth →
      (ps.foldl ReflEnv.killVar env0).Satisfies allowNatRec P cert (Fir.bindAll ρ0 ps vs) v0 measDepth
  | [], [], _, _, _, hs => hs
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, ρ0, env0, hlen, hs => by
    simp only [List.foldl_cons, Fir.bindAll]
    exact foldl_killVar_sat (by simp at hlen; exact hlen) (hs.killVar_sat (z := p) (v := v))

private theorem evalArgs_mem_zip {ρ : Env} :
    ∀ {ps : List Var} {as : List Arg} {vs : List Fir.Val} {p : Var} {a : Arg},
      Fir.evalArgs ρ as = some vs → ps.length = as.length → (p, a) ∈ ps.zip as →
      ∃ v, a.eval ρ = some v ∧ (p, v) ∈ ps.zip vs
  | [], _, _, _, _, _, _, hmem => by simp at hmem
  | q :: qs, [], _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs, a0 :: as0, vs, p, a, hev, hlen, hmem => by
    rw [Fir.evalArgs_cons] at hev
    cases ha0 : a0.eval ρ with
    | none => rw [ha0] at hev; cases hev
    | some v0 =>
      rw [ha0] at hev
      cases hrest : Fir.evalArgs ρ as0 with
      | none => rw [hrest] at hev; cases hev
      | some vs0 =>
        rw [hrest] at hev
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hev
        subst hev
        simp only [List.zip_cons_cons, List.mem_cons] at hmem ⊢
        rcases hmem with hEq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨v0, ha0, Or.inl rfl⟩
        · obtain ⟨v, hv, hzv⟩ := evalArgs_mem_zip hrest (by simp at hlen; exact hlen) htl
          exact ⟨v, hv, Or.inr hzv⟩

private theorem valOk_nat_of_isNatValShape {cert : ShapeCert} {σ : Shape} {v : Fir.Val}
    (hnat : isNatValShape σ = true) (hok : ValOk cert arrEnc σ v) :
    ∃ n, v = .lit (.nat n) := by
  cases σ with
  | nat => cases hok; exact ⟨_, rfl⟩
  | natLt _ => cases hok; exact ⟨_, rfl⟩
  | word _ => cases hok; exact ⟨_, rfl⟩
  | any | irr | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [isNatValShape] at hnat

private theorem valOk_enum_ctorDepth {cert : ShapeCert} {σ : Shape} {v : Fir.Val}
    (hen : isEnumShape σ = true) (hok : ValOk cert arrEnc σ v) :
    ctorDepth v = 1 := by
  cases σ with
  | «enum» _ => cases hok; simp [ctorDepth, ctorDepthList]
  | any | irr | nat | natLt _ | word _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [isEnumShape] at hen

private theorem isKnownNat_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {v0 vx : Fir.Val} {measDepth : Nat} {env : ReflEnv} {x : Var}
    (hEnvOk : EnvOk cert arrEnc fsh ρ) (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hgx : ρ.get? x = some vx) (hkn : env.isKnownNat fsh x = true) :
    ∃ n, vx = .lit (.nat n) := by
  unfold ReflEnv.isKnownNat at hkn
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hkn
  rcases hkn with hsh | hmem
  · exact valOk_nat_of_isNatValShape hsh (hEnvOk x vx hgx)
  · obtain ⟨n, hgx'⟩ := hs.natVars x hmem
    rw [hgx, Option.some.injEq] at hgx'
    exact ⟨n, hgx'⟩

private theorem bindJpArgs_sat {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ ρ0 : Env} {v0 : Fir.Val} {measDepth : Nat}
    {callerEnv env0 : ReflEnv} {ps : List Var} {as : List Arg} {vs : List Fir.Val}
    {shadowed : List Var}
    (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hCaller : callerEnv.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hBase : env0.Satisfies allowNatRec P cert ρ0 v0 measDepth)
    (hAgree : ∀ x ∈ env0.bound, x ∉ shadowed → ρ.get? x = ρ0.get? x)
    (hnd : ps.Nodup) (hlen : ps.length = as.length)
    (hev : Fir.evalArgs ρ as = some vs) :
    (bindJpArgs fsh callerEnv ps as env0 shadowed).Satisfies allowNatRec P cert
      (Fir.bindAll ρ0 ps vs) v0 measDepth := by
  have hvsLen : vs.length = as.length := Fir.evalArgs_length ρ hev
  have hpsVs : ps.length = vs.length := hlen.trans hvsLen.symm
  have hKill := foldl_killVar_sat (v0 := v0) (measDepth := measDepth) hpsVs hBase
  have hKeepEq : ∀ x, jpKeepOuter env0 shadowed ps x = true → ρ.get? x = (Fir.bindAll ρ0 ps vs).get? x := by
    intro x hkx
    simp only [jpKeepOuter, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at hkx
    rw [bindAll_get?_not_mem hkx.2, hAgree x hkx.1.1 hkx.1.2]
  constructor
  · intro x hx
    simp only [bindJpArgs, List.mem_append] at hx
    rcases hx with hInPs | hOld
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInPs
      have hiVs : i < vs.length := hpsVs ▸ hi
      have hzip : (ps[i], vs[i]) ∈ ps.zip vs := mem_zip_of_getElem hi hiVs
      exact ⟨vs[i], bindAll_get?_mem_core hnd hpsVs hzip⟩
    · exact hKill.bound x hOld
  · intro pair hpair
    simp only [bindJpArgs, List.mem_append] at hpair
    rcases hpair with ((hPP | hCross) | hOuter) | hOld
    · rw [List.mem_flatMap] at hPP
      obtain ⟨⟨p1, a1⟩, hm1, hm2⟩ := hPP
      rw [List.mem_filterMap] at hm2
      obtain ⟨⟨p2, a2⟩, hm2', hsome⟩ := hm2
      cases a1 with
      | lit _ | erased => simp at hsome
      | var u1 =>
        cases a2 with
        | lit _ | erased => simp at hsome
        | var u2 =>
          simp only at hsome
          split at hsome
          · rename_i hcond
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            simp only [Option.some.injEq] at hsome; subst hsome
            obtain ⟨v1, hv1, hz1⟩ := evalArgs_mem_zip hev hlen hm1
            obtain ⟨v2, hv2, hz2⟩ := evalArgs_mem_zip hev hlen hm2'
            obtain ⟨vu1, vu2, hgu1, hgu2, hkeq⟩ := hCaller.isEqPair_sound hcond.2
            simp only [Fir.Arg.eval] at hv1 hv2
            rw [hgu1, Option.some.injEq] at hv1; subst hv1
            rw [hgu2, Option.some.injEq] at hv2; subst hv2
            exact ⟨vu1, vu2, bindAll_get?_mem_core hnd hpsVs hz1,
              bindAll_get?_mem_core hnd hpsVs hz2, hkeq⟩
          · cases hsome
    · rw [List.mem_flatMap] at hCross
      obtain ⟨⟨p, a⟩, hm, hInV⟩ := hCross
      cases a with
      | lit _ | erased => simp at hInV
      | var u =>
        rw [List.mem_filterMap] at hInV
        obtain ⟨v, hvMem, hsome⟩ := hInV
        rw [List.mem_filter] at hvMem
        simp only at hsome
        split at hsome
        · rename_i heqUV
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨vp, hvp, hzp⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨vu, vv, hgu, hgv, hkeq⟩ := hCaller.isEqPair_sound heqUV
          simp only [Fir.Arg.eval] at hvp
          rw [hgu, Option.some.injEq] at hvp; subst hvp
          exact ⟨vu, vv, bindAll_get?_mem_core hnd hpsVs hzp,
            by rw [← hKeepEq v hvMem.2]; exact hgv, hkeq⟩
        · cases hsome
    · rw [List.mem_filter] at hOuter
      simp only [Bool.and_eq_true] at hOuter
      obtain ⟨v1, v2, hg1, hg2, hkeq⟩ := hCaller.eqPairs pair hOuter.1
      exact ⟨v1, v2, by rw [← hKeepEq pair.1 hOuter.2.1]; exact hg1,
        by rw [← hKeepEq pair.2 hOuter.2.2]; exact hg2, hkeq⟩
    · exact hKill.eqPairs pair hOld
  · intro x hx
    simp only [bindJpArgs, List.mem_append] at hx
    rcases hx with hNew | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        simp only at hsome
        split at hsome
        · rename_i hle
          simp only [List.contains_iff_mem] at hle
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨vu, hgu, hdep⟩ := hCaller.leRoot u hle
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨vu, bindAll_get?_mem_core hnd hpsVs hz, hdep⟩
        · cases hsome
    · exact hKill.leRoot x hOld
  · intro x hx
    simp only [bindJpArgs, List.mem_append] at hx
    rcases hx with hNew | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        simp only at hsome
        split at hsome
        · rename_i hlt
          simp only [List.contains_iff_mem] at hlt
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨vu, hgu, hdep⟩ := hCaller.ltRoot u hlt
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨vu, bindAll_get?_mem_core hnd hpsVs hz, hdep⟩
        · cases hsome
    · exact hKill.ltRoot x hOld
  · intro pair hpair
    simp only [bindJpArgs, List.mem_append] at hpair
    rcases hpair with ((hNew | hOuterEq) | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        cases hfk : callerEnv.findEqKnownCtor? u with
        | none => simp [hfk] at hsome
        | some k =>
          simp only [hfk, Option.map_some, Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨vu, fs, hgu, has⟩ := hCaller.findEqKnownCtor?_sound hfk
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨vu, fs, bindAll_get?_mem_core hnd hpsVs hz, has⟩
    · rw [List.mem_filterMap] at hOuterEq
      obtain ⟨v, hvMem, hsome⟩ := hOuterEq
      rw [List.mem_filter] at hvMem
      cases hfk : callerEnv.findEqKnownCtor? v with
      | none => simp [hfk] at hsome
      | some k =>
        simp only [hfk, Option.map_some, Option.some.injEq] at hsome; subst hsome
        obtain ⟨vv, fs, hgv, has⟩ := hCaller.findEqKnownCtor?_sound hfk
        exact ⟨vv, fs, by rw [← hKeepEq v hvMem.2]; exact hgv, has⟩
    · rw [List.mem_filter] at hOuter
      obtain ⟨vx, fs, hgx, has⟩ := hCaller.knownCtor pair hOuter.1
      exact ⟨vx, fs, by rw [← hKeepEq pair.1 hOuter.2]; exact hgx, has⟩
    · exact hKill.knownCtor pair hOld
  · intro pair hpair
    exact hKill.projs pair hpair
  · intro pair hpair
    simp only [bindJpArgs, List.mem_append] at hpair
    rcases hpair with (hNew | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        cases hfc : callerEnv.findKnownCtorConst? fsh u with
        | none => simp [hfc] at hsome
        | some tc =>
          simp only [hfc, Option.map_some, Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨c, hgu, hkey⟩ := hCaller.findKnownCtorConst?_sound hEnvOk hfc
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨c, bindAll_get?_mem_core hnd hpsVs hz, hkey⟩
    · rw [List.mem_filter] at hOuter
      obtain ⟨c, hgx, hkey⟩ := hCaller.ctorConst pair hOuter.1
      exact ⟨c, by rw [← hKeepEq pair.1 hOuter.2]; exact hgx, hkey⟩
    · exact hKill.ctorConst pair hOld
  · intro pair hpair
    exact hKill.pureCalls pair hpair
  · intro pair hpair
    simp only [bindJpArgs, List.mem_append] at hpair
    rcases hpair with (hNew | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      simp only at hsome
      split at hsome
      · rename_i hu
        simp only [Option.some.injEq] at hsome; subst hsome
        obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
        exact ⟨v, bindAll_get?_mem_core hnd hpsVs hz,
          SymVal.Rel.transport hKeepEq hu (hCaller.argSym_rel hv)⟩
      · cases hsome
    · rw [List.mem_filter] at hOuter
      simp only [Bool.and_eq_true] at hOuter
      obtain ⟨vx, hgx, hrel⟩ := hCaller.syms pair hOuter.1
      exact ⟨vx, by rw [← hKeepEq pair.1 hOuter.2.1]; exact hgx,
        SymVal.Rel.transport hKeepEq hOuter.2.2 hrel⟩
    · exact hKill.syms pair hOld
  · intro x hx
    simp only [bindJpArgs, List.mem_append] at hx
    rcases hx with (hNew | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | erased => simp at hsome
      | lit l =>
        cases l with
        | str _ => simp at hsome
        | nat n =>
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          simp only [Fir.Arg.eval, Option.some.injEq] at hv; subst hv
          exact ⟨n, bindAll_get?_mem_core hnd hpsVs hz⟩
      | var u =>
        simp only at hsome
        split at hsome
        · rename_i hcond
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          simp only [Fir.Arg.eval] at hv
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hcond
          rcases hcond with huNat | ⟨_, huShape⟩
          · obtain ⟨n, hgu⟩ := hCaller.natVars u huNat
            rw [hv, Option.some.injEq] at hgu
            exact ⟨n, by rw [← hgu]; exact bindAll_get?_mem_core hnd hpsVs hz⟩
          · obtain ⟨n, hvEq⟩ := valOk_nat_of_isNatValShape huShape (hEnvOk u v hv)
            exact ⟨n, by rw [← hvEq]; exact bindAll_get?_mem_core hnd hpsVs hz⟩
        · cases hsome
    · rw [List.mem_filter] at hOuter
      obtain ⟨n, hgx⟩ := hCaller.natVars x hOuter.1
      exact ⟨n, by rw [← hKeepEq x hOuter.2]; exact hgx⟩
    · exact hKill.natVars x hOld
  · intro pair hpair
    simp only [bindJpArgs, List.mem_append] at hpair
    rcases hpair with (hNew | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases hfa : callerEnv.argDepthOffset? a with
      | none => simp [hfa] at hsome
      | some da =>
        simp only [hfa, Option.map_some, Option.some.injEq] at hsome; subst hsome
        obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
        exact ⟨v, bindAll_get?_mem_core hnd hpsVs hz, hCaller.argDepthOffset?_sound hfa hv⟩
    · rw [List.mem_filter] at hOuter
      obtain ⟨vx, hgx, hdep⟩ := hCaller.depthOffsets pair hOuter.1
      exact ⟨vx, by rw [← hKeepEq pair.1 hOuter.2]; exact hgx, hdep⟩
    · exact hKill.depthOffsets pair hOld
  · intro pair hpair
    simp only [bindJpArgs, List.mem_append] at hpair
    rcases hpair with (hNew | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases hfa : callerEnv.argSizeOffset? a with
      | none => simp [hfa] at hsome
      | some da =>
        simp only [hfa, Option.map_some, Option.some.injEq] at hsome; subst hsome
        obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
        obtain ⟨n, rfl, hlt⟩ := hCaller.argSizeOffset?_sound hfa hv
        exact ⟨n, bindAll_get?_mem_core hnd hpsVs hz, hlt⟩
    · rw [List.mem_filter] at hOuter
      obtain ⟨n, hgx, hlt⟩ := hCaller.sizeOffsets pair hOuter.1
      exact ⟨n, by rw [← hKeepEq pair.1 hOuter.2]; exact hgx, hlt⟩
    · exact hKill.sizeOffsets pair hOld
  · intro x hx
    simp only [bindJpArgs, List.mem_append] at hx
    rcases hx with hNew | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        simp only at hsome
        split at hsome
        · rename_i hle
          simp only [List.contains_iff_mem] at hle
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨n, hgu, hdep⟩ := hCaller.leMeasure u hle
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨n, bindAll_get?_mem_core hnd hpsVs hz, hdep⟩
        · cases hsome
    · exact hKill.leMeasure x hOld
  · intro x hx
    simp only [bindJpArgs, List.mem_append] at hx
    rcases hx with hNew | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        simp only at hsome
        split at hsome
        · rename_i hlt
          simp only [List.contains_iff_mem] at hlt
          simp only [Option.some.injEq] at hsome; subst hsome
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨n, hgu, hdep⟩ := hCaller.ltMeasure u hlt
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨n, bindAll_get?_mem_core hnd hpsVs hz, hdep⟩
        · cases hsome
    · exact hKill.ltMeasure x hOld

private theorem projInBoundsAux_eval {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {x : Var} {c : CtorKey} {i : Nat}
    (hwf : cert.WF) (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hpb : projInBoundsAux allowNatRec P cert fsh env x c i = true) :
    ∃ vx fs vz, ρ.get? x = some vx ∧ vx.asCtor P.known = some (c, fs) ∧
      fs[i]? = some vz ∧ Fir.evalRhs P ρ (.proj x c i) = .ok vz ∧
      depthOf allowNatRec vz < depthOf allowNatRec vx ∧
      ctorDepth vz ≤ ctorDepth vx :=
  projInBoundsCoreAux_eval hwf hEnvOk hs.bound hs.knownCtor hpb

private theorem evalArgs_append {ρ : Env} :
    ∀ {as₁ as₂ : List Arg} {vs₁ vs₂ : List Fir.Val},
      Fir.evalArgs ρ as₁ = some vs₁ →
      Fir.evalArgs ρ as₂ = some vs₂ →
      Fir.evalArgs ρ (as₁ ++ as₂) = some (vs₁ ++ vs₂)
  | [], _, vs₁, _, h1, h2 => by
    rw [Fir.evalArgs_nil, Option.some.injEq] at h1
    subst h1; simpa using h2
  | a :: rest, as₂, vs₁, vs₂, h1, h2 => by
    rw [Fir.evalArgs_cons] at h1
    cases ha : a.eval ρ with
    | none => simp [ha] at h1
    | some va =>
      rw [ha] at h1
      cases hr : Fir.evalArgs ρ rest with
      | none => simp [hr] at h1
      | some vrs =>
        simp only [hr, Option.bind_some, Option.map_some, Option.some.injEq] at h1
        subst h1
        rw [List.cons_append, Fir.evalArgs_cons, ha]
        simp only [Option.bind_some]
        rw [evalArgs_append hr h2]
        rfl

private theorem ctorInfo?_key {P : Fir.Program} {bt : CtorKey} {ci : Fir.CtorInfo}
    (h : P.ctorInfo? bt = some ci) : ci.key = bt := by
  unfold Fir.Program.ctorInfo? Fir.CtorInfo.ofKey at h
  cases hfind : P.ctors.find? (·.key == bt) with
  | none => simp [hfind] at h
  | some r =>
    simp only [hfind, Option.map_some, Option.some.injEq] at h
    rw [← h]

private theorem arrGetInBounds_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 va vi : Fir.Val} {measDepth : Nat} {env : ReflEnv} {a i : Arg}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hab : arrGetInBounds P env a i = true)
    (ha : a.eval ρ = some va) (hi : i.eval ρ = some vi) :
    ∃ v, Fir.primResult P (.arr .get) [va, vi] = .ok v := by
  unfold arrGetInBounds at hab
  cases hbt : P.known.boolTrue with
  | none => simp [hbt] at hab
  | some bt =>
    simp only [hbt, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hab
    obtain ⟨hbfNe, ⟨⟨b, ck⟩, hkcMem, hmatch⟩⟩ := hab
    simp only [beq_iff_eq] at hmatch
    obtain ⟨rfl, hsymMatch⟩ := hmatch
    cases hfs : env.findSym? b with
    | none => simp [hfs] at hsymMatch
    | some sv =>
      simp only [hfs] at hsymMatch
      cases sv with
      | prim op pargs =>
        cases op with
        | natBlt =>
          cases pargs with
          | cons si' r1 =>
            cases r1 with
            | cons ssz r2 =>
              cases r2 with
              | nil =>
                cases ssz with
                | prim op2 pargs2 =>
                  cases op2 with
                  | arr aop2 =>
                    cases aop2 with
                    | size =>
                      cases pargs2 with
                      | cons sa' r3 =>
                        cases r3 with
                        | nil =>
                          simp only [Bool.and_eq_true] at hsymMatch
                          obtain ⟨heqI, heqA⟩ := hsymMatch
                          obtain ⟨vb, fsb, hgb, hasb⟩ := hs.knownCtor (b, ck) hkcMem
                          obtain ⟨vb', hgb', hrelB⟩ := hs.findSym?_rel hfs
                          rw [hgb, Option.some.injEq] at hgb'; subst hgb'
                          cases hrelB with
                          | prim _ hforB hevB =>
                            cases hforB with
                            | cons hrelI hforB2 =>
                              cases hforB2 with
                              | cons hrelSz hforB3 =>
                                cases hforB3
                                rename_i vi' vsz'
                                cases hrelSz with
                                | prim _ hforSz hevSz =>
                                  cases hforSz with
                                  | cons hrelA hforSz2 =>
                                    cases hforSz2
                                    rename_i va'
                                    rw [Fir.primResult_arr] at hevSz
                                    simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hevSz
                                    cases ha' : va'.asArr with
                                    | none => simp [ha'] at hevSz
                                    | some xs' =>
                                      simp only [ha', Sem.Result.ok.injEq] at hevSz
                                      subst hevSz
                                      unfold Fir.primResult at hevB
                                      cases hna : Fir.natArgs [vi', .lit (.nat xs'.length)] with
                                      | none => simp [hna, Fir.arrResult] at hevB
                                      | some ns =>
                                        cases vi' with
                                        | erased | ctor _ _ => simp [Fir.natArgs] at hna
                                        | lit l =>
                                          cases l with
                                          | str _ => simp [Fir.natArgs] at hna
                                          | nat n =>
                                            simp only [Fir.natArgs, Option.map_some, Option.some.injEq] at hna
                                            subst hna
                                            simp only [Fir.natArgs, Option.map_some, FirFacts.sem_natBlt,
                                              Sem.Result.ofOption] at hevB
                                            have hlt' : n < xs'.length := by
                                              cases hdec : decide (n < xs'.length) with
                                              | true => exact decide_eq_true_eq.mp hdec
                                              | false =>
                                                rw [hdec] at hevB
                                                simp only [Fir.boolVal, Bool.false_eq_true, ↓reduceIte] at hevB
                                                cases hbf : P.known.boolFalse with
                                                | none => simp [hbf] at hevB
                                                | some bf =>
                                                  simp only [hbf] at hevB
                                                  cases hcbf : P.ctorInfo? bf with
                                                  | none => simp [hcbf] at hevB
                                                  | some cbf =>
                                                    simp only [hcbf, Option.map_some, Sem.Result.ok.injEq] at hevB
                                                    subst hevB
                                                    simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasb
                                                    have hkeyBf := ctorInfo?_key hcbf
                                                    have hbfEq : bf = ck := hkeyBf.symm.trans hasb.1
                                                    exact absurd (hbfEq ▸ hbf) hbfNe
                                            have hkeqI := SymVal.equiv_sound
                                              (fun _ _ hb => hs.isBaseEqPair_sound hb) heqI
                                              (hs.argSym_rel hi) hrelI
                                            have hkeqA := SymVal.equiv_sound
                                              (fun _ _ hb => hs.isBaseEqPair_sound hb) heqA
                                              (hs.argSym_rel ha) hrelA
                                            cases hkeqI
                                            obtain ⟨xs, hax, hforX⟩ := hkeqA.symm.asArr_eq ha'
                                            have hlt : n < xs.length := hforX.length_eq ▸ hlt'
                                            have hget : xs[n]? = some xs[n] := List.getElem?_eq_getElem hlt
                                            refine ⟨xs[n], ?_⟩
                                            rw [Fir.primResult_arr]
                                            simp [IxCC.Src.ArrOp.eval, Fir.modelOf, hax, Fir.Val.asNat, hget]
                        | cons _ _ => simp at hsymMatch
                      | nil => simp at hsymMatch
                    | empty | replicate | get | set | push | pop | append | extract
                    | copySlice | ofList | toList | toLimbs | ofLimbs => simp at hsymMatch
                  | _ => simp at hsymMatch
                | _ => simp at hsymMatch
              | cons _ _ => simp at hsymMatch
            | nil => simp at hsymMatch
          | nil => simp at hsymMatch
        | _ => simp at hsymMatch
      | _ => simp at hsymMatch

private theorem symPrimSafe_isSymPrim {P : Fir.Program} {env : ReflEnv} {op : IxCC.Lam.Prim}
    {as : List Arg} (h : symPrimSafe P env op as = true) : isSymPrim op = true := by
  unfold symPrimSafe at h
  split at h
  · rfl
  · cases h
  · exact h

private theorem symPrimSafe_cases {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {op : IxCC.Lam.Prim} {as : List Arg} {vs : List Fir.Val}
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hsafe : symPrimSafe P env op as = true)
    (hev : Fir.evalArgs ρ as = some vs) :
    (∃ v, Fir.primResult P op vs = .ok v) ∨ Fir.primResult P op vs = .stuck := by
  have hsym := symPrimSafe_isSymPrim hsafe
  have hnatLike : ∀ (op : IxCC.Lam.Prim),
      Fir.arrResult (Fir.listCtors P.ctors P.known) op vs = .stuck →
      (∃ v, Fir.primResult P op vs = .ok v) ∨ Fir.primResult P op vs = .stuck := by
    intro op harr
    unfold Fir.primResult
    cases hna : Fir.natArgs vs with
    | none => exact .inr (by simp [harr])
    | some ns =>
      cases hsem : op.sem ns with
      | none => exact .inr (by simp [hsem, harr])
      | some r =>
        cases r with
        | nat n => exact .inl ⟨.lit (.nat n), by simp [hsem]⟩
        | bool b =>
          cases hb : Fir.boolVal P b with
          | none => exact .inr (by simp [hsem, hb, Sem.Result.ofOption])
          | some v => exact .inl ⟨v, by simp [hsem, hb, Sem.Result.ofOption]⟩
  cases op with
  | arr aop =>
    cases aop with
    | get =>
      unfold symPrimSafe at hsafe
      cases as with
      | nil => cases hsafe
      | cons a r1 =>
        cases r1 with
        | nil => cases hsafe
        | cons i r2 =>
          cases r2 with
          | cons _ _ => cases hsafe
          | nil =>
            rw [Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil] at hev
            cases ha : a.eval ρ with
            | none => simp [ha] at hev
            | some va =>
              cases hi : i.eval ρ with
              | none => simp [ha, hi] at hev
              | some vi =>
                simp only [ha, hi, Option.bind_some, Option.map_some, Option.some.injEq] at hev
                subst hev
                exact .inl (arrGetInBounds_sound hs hsafe ha hi)
    | size =>
      rw [Fir.primResult_arr]
      cases vs with
      | cons a r =>
        cases r with
        | nil =>
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf]
          cases ha : a.asArr with
          | none => exact .inr rfl
          | some xs => exact .inl ⟨.lit (.nat xs.length), rfl⟩
        | cons _ _ => exact .inr rfl
      | nil => exact .inr rfl
    | toList =>
      rw [Fir.primResult_arr]
      cases vs with
      | cons a r =>
        cases r with
        | nil =>
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf]
          cases ha : a.asArr with
          | none => exact .inr rfl
          | some xs => exact .inl ⟨_, rfl⟩
        | cons _ _ => exact .inr rfl
      | nil => exact .inr rfl
    | empty | replicate | set | push | pop | append | extract | copySlice
    | ofList | toLimbs | ofLimbs =>
      simp [isSymPrim] at hsym
  | natBlt => exact hnatLike .natBlt (by simp [Fir.arrResult])
  | natBeq => exact hnatLike .natBeq (by simp [Fir.arrResult])
  | natBle => exact hnatLike .natBle (by simp [Fir.arrResult])
  | word w wop =>
    cases wop with
    | toNat => exact hnatLike (.word w .toNat) (by simp [Fir.arrResult])
    | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
    | complement | neg | decEq | decLt | decLe | ofNat | convert _
    | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
    | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
      simp [isSymPrim] at hsym
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natLand | natLor | natXor | natShl | natShr | natPred =>
    simp [isSymPrim] at hsym

private theorem evalCandCallArgsAux_sound {allowNatRec myNatMeasure : Bool} {P : Fir.Program}
    {cert : ShapeCert} {cands : List PtrEqCand} {myRank Δ Kbound measDepth : Nat}
    {fsh : FunShapes} {env : ReflEnv} {ρ : Env} {v0 : Fir.Val}
    {g : FunId} {as : List Arg} {tc : CtorKey} {oGain : Option Nat}
    (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hargsOk : ArgsOk fsh as (cert.fn g).params)
    (ihCall : ∀ (c : PtrEqCand) (pfxVals : List Fir.Val) (w₁ w₂ : Fir.Val),
      c ∈ cands →
      pfxVals.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pfxVals ++ [w₁, w₂]) →
      FirValKeyEq w₁ w₂ →
      (c.natMeasure = true → ∃ n, pfxVals = [.lit (.nat n)]) →
      ((myNatMeasure = false ∧ c.sccRank < myRank ∧ (allowNatRec = false →
          (if c.natMeasure then match pfxVals with | [m] => valDepth m | _ => 0 else ctorDepth w₁)
            ≤ ctorDepth v0 + Δ)) ∨
       (c.sccRank = myRank ∧
          if myNatMeasure then
            c.natMeasure = true ∧
              (match pfxVals with | [m] => valDepth m | _ => 0) < measDepth
          else
            c.natMeasure = false ∧ depthOf allowNatRec w₁ < depthOf allowNatRec v0)) →
      ∃ k, (allowNatRec = false → k ≤ Kbound) ∧
        ((∃ ci, Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .ok (.ctor ci []) ∧
            ci.key = c.trueCtor) ∨
         Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .stuck))
    (hchkCall : checkCandCallArgsAux allowNatRec myNatMeasure cands myRank env g as = some (tc, oGain))
    (hGain : oGain.getD 0 ≤ Δ) :
    ∃ (vs : List Fir.Val) (kg : Nat),
      (allowNatRec = false → kg ≤ Kbound) ∧
      Fir.evalArgs ρ as = some vs ∧
      ((∃ c' : Fir.CtorInfo, Fir.evalCall P kg g vs = .ok (.ctor c' []) ∧ c'.key = tc) ∨
       Fir.evalCall P kg g vs = .stuck) := by
  unfold checkCandCallArgsAux at hchkCall
  cases hfind : cands.find? (fun c => c.fid == g) with
  | none => simp [hfind] at hchkCall
  | some cand =>
    have hcmem := List.mem_of_find?_eq_some hfind
    have hcfid : cand.fid = g := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    simp only [hfind] at hchkCall
    by_cases hlen : (as.length == cand.prefixLen + 2) = true
    · simp only [hlen, ↓reduceIte] at hchkCall
      have hasLen : as.length = cand.prefixLen + 2 := beq_iff_eq.mp hlen
      cases hcm : cand.natMeasure with
      | true =>
        simp only [hcm, ↓reduceIte] at hchkCall
        split at hchkCall
        · cases hchkCall
        · rename_i hnotBad
          have hallowF : allowNatRec = false := by
            cases h1 : allowNatRec
            · rfl
            · exact absurd (by simp [h1]) hnotBad
          have hpfx1 : cand.prefixLen = 1 := by
            cases h1 : (cand.prefixLen == 1)
            · exact absurd (by simp [bne, h1]) hnotBad
            · exact beq_iff_eq.mp h1
          cases as with
          | nil => simp at hchkCall
          | cons a0 r0 =>
            cases r0 with
            | nil => simp at hchkCall
            | cons a1 r1 =>
              cases r1 with
              | nil => simp at hchkCall
              | cons a2 r2 =>
                cases r2 with
                | cons _ _ => simp at hchkCall
                | nil =>
                  cases a0 with
                  | lit _ | erased => simp at hchkCall
                  | var m =>
                    cases a1 with
                    | lit _ | erased => simp at hchkCall
                    | var x =>
                      cases a2 with
                      | lit _ | erased => simp at hchkCall
                      | var y =>
                        simp only at hchkCall
                        split at hchkCall
                        · rename_i hmeq
                          simp only [Bool.and_eq_true, List.contains_iff_mem] at hmeq
                          obtain ⟨hmMem, heqxy⟩ := hmeq
                          obtain ⟨vm, hgm⟩ := hs.bound m hmMem
                          obtain ⟨vx, vy, hgx, hgy, hkeq⟩ := hs.isEqPair_sound heqxy
                          have hevAs : Fir.evalArgs ρ [.var m, .var x, .var y] = some ([vm] ++ [vx, vy]) := by
                            rw [Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil]
                            simp [Fir.Arg.eval, hgm, hgx, hgy]
                          have hvsOk : ValsOk cert arrEnc (cert.fn cand.fid).params ([vm] ++ [vx, vy]) :=
                            hcfid.symm ▸ Fir.Proof.Shape.argsSound hEnvOk _ _ _ hargsOk hevAs
                          split at hchkCall
                          · rename_i hltR
                            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hltR
                            cases hso : env.findSizeOffset? m with
                            | none => simp [hso] at hchkCall
                            | some δ =>
                              simp only [hso, Option.some.injEq, Prod.mk.injEq] at hchkCall
                              obtain ⟨rfl, rfl⟩ := hchkCall
                              obtain ⟨n, hgm', hltSz⟩ := hs.findSizeOffset?_sound hso
                              rw [hgm, Option.some.injEq] at hgm'; subst hgm'
                              simp only [Option.getD_some] at hGain
                              obtain ⟨kg, hkb, hres⟩ :=
                                ihCall cand [.lit (.nat n)] vx vy hcmem (by simp [hpfx1]) hvsOk hkeq
                                  (fun _ => ⟨n, rfl⟩)
                                  (.inl ⟨hltR.2, hltR.1, fun _ => by simp [hcm, valDepth]; omega⟩)
                              exact ⟨[.lit (.nat n)] ++ [vx, vy], kg, hkb, hevAs, hcfid ▸ hres⟩
                          · split at hchkCall
                            · rename_i hsame
                              simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hsame
                              simp only [Option.some.injEq, Prod.mk.injEq] at hchkCall
                              obtain ⟨rfl, _⟩ := hchkCall
                              obtain ⟨⟨heqRank, hmyM⟩, hmLt⟩ := hsame
                              obtain ⟨n, hgm', hnLt⟩ := hs.ltMeasure m hmLt
                              rw [hgm, Option.some.injEq] at hgm'; subst hgm'
                              obtain ⟨kg, hkb, hres⟩ :=
                                ihCall cand [.lit (.nat n)] vx vy hcmem (by simp [hpfx1]) hvsOk hkeq
                                  (fun _ => ⟨n, rfl⟩)
                                  (.inr ⟨heqRank, by simp [hmyM, hcm, valDepth, hnLt]⟩)
                              exact ⟨[.lit (.nat n)] ++ [vx, vy], kg, hkb, hevAs, hcfid ▸ hres⟩
                            · cases hchkCall
                        · cases hchkCall
      | false =>
        simp only [hcm, Bool.false_eq_true, ↓reduceIte] at hchkCall
        cases hmyM : myNatMeasure with
        | true => simp [hmyM] at hchkCall
        | false =>
          simp only [hmyM, Bool.false_eq_true, ↓reduceIte] at hchkCall
          cases hdrop : as.drop cand.prefixLen with
          | nil => simp [hdrop] at hchkCall
          | cons a0 r0 =>
            cases r0 with
            | nil => simp [hdrop] at hchkCall
            | cons a1 r1 =>
              cases r1 with
              | cons _ _ => simp [hdrop] at hchkCall
              | nil =>
                cases a0 with
                | lit _ | erased => simp [hdrop] at hchkCall
                | var x =>
                  cases a1 with
                  | lit _ | erased => simp [hdrop] at hchkCall
                  | var y =>
                    simp only [hdrop] at hchkCall
                    split at hchkCall
                    · rename_i hpeq
                      simp only [Bool.and_eq_true] at hpeq
                      obtain ⟨hpfxBnd, heqxy⟩ := hpeq
                      obtain ⟨pfxVals, hevPfx, hpfxVLen⟩ := evalArgs_of_argBound hs hpfxBnd
                      have hpfxLen : pfxVals.length = cand.prefixLen := by
                        rw [hpfxVLen, List.length_take]; omega
                      obtain ⟨vx, vy, hgx, hgy, hkeq⟩ := hs.isEqPair_sound heqxy
                      have hevTail : Fir.evalArgs ρ [.var x, .var y] = some [vx, vy] := by
                        rw [Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil]
                        simp [Fir.Arg.eval, hgx, hgy]
                      have hevAs : Fir.evalArgs ρ as = some (pfxVals ++ [vx, vy]) := by
                        rw [← List.take_append_drop cand.prefixLen as, hdrop]
                        exact evalArgs_append hevPfx hevTail
                      have hvsOk : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [vx, vy]) :=
                        hcfid.symm ▸ Fir.Proof.Shape.argsSound hEnvOk as _ _ hargsOk hevAs
                      by_cases hltR : cand.sccRank < myRank
                      · simp only [hltR, ↓reduceIte] at hchkCall
                        cases allowNatRec with
                        | true =>
                          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hchkCall
                          obtain ⟨rfl, _⟩ := hchkCall
                          obtain ⟨kg, hkb, hres⟩ :=
                            ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                              (fun h => by rw [hcm] at h; cases h)
                              (.inl ⟨hmyM, hltR, fun h => by cases h⟩)
                          exact ⟨pfxVals ++ [vx, vy], kg, hkb, hevAs, hcfid ▸ hres⟩
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hchkCall
                          cases hpo : env.pairDepthOffset? x y with
                          | none => simp [hpo] at hchkCall
                          | some δ =>
                            simp only [hpo, Option.some.injEq, Prod.mk.injEq] at hchkCall
                            obtain ⟨rfl, rfl⟩ := hchkCall
                            have hdep : ctorDepth vx ≤ ctorDepth v0 + Δ := by
                              have h1 := hs.pairDepthOffset?_sound hpo hgx hgy hkeq
                              simp only [Option.getD_some] at hGain
                              omega
                            obtain ⟨kg, hkb, hres⟩ :=
                              ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                                (fun h => by rw [hcm] at h; cases h)
                                (.inl ⟨hmyM, hltR, fun _ => by simp [hcm, hdep]⟩)
                            exact ⟨pfxVals ++ [vx, vy], kg, hkb, hevAs, hcfid ▸ hres⟩
                      · simp only [hltR, ↓reduceIte] at hchkCall
                        split at hchkCall
                        · rename_i hsame
                          simp only [Option.some.injEq, Prod.mk.injEq] at hchkCall
                          obtain ⟨rfl, _⟩ := hchkCall
                          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                            List.contains_iff_mem] at hsame
                          obtain ⟨heqRank, hltX | hltY⟩ := hsame
                          · obtain ⟨vx', hgx', hdep⟩ := hs.ltRoot x hltX
                            rw [hgx, Option.some.injEq] at hgx'; subst hgx'
                            obtain ⟨kg, hkb, hres⟩ :=
                              ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                                (fun h => by rw [hcm] at h; cases h)
                                (.inr ⟨heqRank, by simp [hmyM, hcm, hdep]⟩)
                            exact ⟨pfxVals ++ [vx, vy], kg, hkb, hevAs, hcfid ▸ hres⟩
                          · obtain ⟨vy', hgy', hdep⟩ := hs.ltRoot y hltY
                            rw [hgy, Option.some.injEq] at hgy'; subst hgy'
                            have hdep' : depthOf allowNatRec vx < depthOf allowNatRec v0 := by
                              rw [depthOf_eq_of_keyEq hkeq]; exact hdep
                            obtain ⟨kg, hkb, hres⟩ :=
                              ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                                (fun h => by rw [hcm] at h; cases h)
                                (.inr ⟨heqRank, by simp [hmyM, hcm, hdep']⟩)
                            exact ⟨pfxVals ++ [vx, vy], kg, hkb, hevAs, hcfid ▸ hres⟩
                        · cases hchkCall
                    · cases hchkCall
    · simp [hlen] at hchkCall

private theorem valOk_nat_of_isProjNatVal {P : Fir.Program} {cert : ShapeCert} {fsh : FunShapes}
    {ρ : Env} {x : Var} {c : CtorKey} {i : Nat} {vz : Fir.Val}
    (hwf : cert.WF) (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hr : Fir.evalRhs P ρ (.proj x c i) = .ok vz)
    (hpnat : isProjNatVal P cert fsh x c i = true) :
    ∃ n, vz = .lit (.nat n) := by
  unfold isProjNatVal at hpnat
  cases hps : Fir.Shape.projShape P cert fsh x c i with
  | none => simp [hps] at hpnat
  | some σ =>
    simp only [hps] at hpnat
    exact valOk_nat_of_isNatValShape hpnat
      (Fir.Proof.Shape.rhsSound hwf hEnvOk (Fir.Proof.Shape.projShape_ok hps) hr)

private theorem evalRhs_reflEq_argPair_cases {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {v0 : Fir.Val} {measDepth : Nat} {env : ReflEnv}
    {op : IxCC.Lam.Prim} {a1 a2 : Arg} {bt : CtorKey} {ci : Fir.CtorInfo}
    (_hEnvOk : EnvOk cert arrEnc fsh ρ) (hs : env.Satisfies allowNatRec P cert ρ v0 measDepth)
    (hop : (if allowNatRec then (op == .natBeq || op == .natBle) else isReflBoolPrim op) = true)
    (hpair : checkReflEqArgPair allowNatRec fsh env a1 a2 = true)
    (hbt : P.known.boolTrue = some bt) (hci : P.ctorInfo? bt = some ci) :
    Fir.evalRhs P ρ (.prim op [a1, a2]) = .ok (.ctor ci []) ∨
    Fir.evalRhs P ρ (.prim op [a1, a2]) = .stuck := by
  have hopCases : op = .natBeq ∨ op = .natBle := by
    cases allowNatRec <;> simp only [↓reduceIte, Bool.false_eq_true] at hop
    · cases op <;> simp [isReflBoolPrim] at hop <;> first | exact .inl rfl | exact .inr rfl
    · simp only [Bool.or_eq_true, beq_iff_eq] at hop; exact hop
  have hArgs : ∃ v1 v2, a1.eval ρ = some v1 ∧ a2.eval ρ = some v2 ∧ FirValKeyEq v1 v2 := by
    cases a1 with
    | erased => simp [checkReflEqArgPair] at hpair
    | lit l1 =>
      cases l1 with
      | str _ => simp [checkReflEqArgPair] at hpair
      | nat n1 =>
        cases a2 with
        | erased => simp [checkReflEqArgPair] at hpair
        | lit l2 =>
          cases l2 with
          | str _ => simp [checkReflEqArgPair] at hpair
          | nat n2 =>
            simp only [checkReflEqArgPair, beq_iff_eq] at hpair
            exact ⟨.lit (.nat n1), .lit (.nat n1), rfl, by simp [Fir.Arg.eval, hpair], .lit _⟩
        | var x =>
          simp only [checkReflEqArgPair] at hpair
          cases hfs : env.findSym? x with
          | none => simp [hfs] at hpair
          | some sv =>
            cases sv with
            | lit l =>
              cases l with
              | str _ => simp [hfs] at hpair
              | nat m =>
                simp only [hfs, beq_iff_eq] at hpair
                obtain ⟨vx, hgx, hrel⟩ := hs.findSym?_rel hfs
                cases hrel
                exact ⟨.lit (.nat m), .lit (.nat m), by simp [Fir.Arg.eval, hpair],
                  by simp [Fir.Arg.eval, hgx], .lit _⟩
            | var _ | erased | proj _ _ _ | ctor _ _ | prim _ _ => simp [hfs] at hpair
    | var x =>
      cases a2 with
      | erased => simp [checkReflEqArgPair] at hpair
      | lit l2 =>
        cases l2 with
        | str _ => simp [checkReflEqArgPair] at hpair
        | nat n2 =>
          simp only [checkReflEqArgPair] at hpair
          cases hfs : env.findSym? x with
          | none => simp [hfs] at hpair
          | some sv =>
            cases sv with
            | lit l =>
              cases l with
              | str _ => simp [hfs] at hpair
              | nat m =>
                simp only [hfs, beq_iff_eq] at hpair
                obtain ⟨vx, hgx, hrel⟩ := hs.findSym?_rel hfs
                cases hrel
                exact ⟨.lit (.nat m), .lit (.nat m), by simp [Fir.Arg.eval, hgx],
                  by simp [Fir.Arg.eval, hpair], .lit _⟩
            | var _ | erased | proj _ _ _ | ctor _ _ | prim _ _ => simp [hfs] at hpair
      | var y =>
        simp only [checkReflEqArgPair, Bool.and_eq_true] at hpair
        obtain ⟨vx, vy, hgx, hgy, hkeq⟩ := hs.isEqPair_sound hpair.1
        exact ⟨vx, vy, by simp [Fir.Arg.eval, hgx], by simp [Fir.Arg.eval, hgy], hkeq⟩
  obtain ⟨v1, v2, h1, h2, hkeq⟩ := hArgs
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp only [h1, h2, Option.bind_some, Option.map_some, Sem.Result.ofOption, Sem.Result.bind_ok]
  cases v1 with
  | lit l =>
    cases l with
    | nat n =>
      cases hkeq
      left
      simp only [Fir.primResult, Fir.natArgs]
      rcases hopCases with rfl | rfl
      · simp [FirFacts.sem_natBeq, Fir.boolVal, hbt, hci, Sem.Result.ofOption]
      · simp [FirFacts.sem_natBle, Fir.boolVal, hbt, hci, Sem.Result.ofOption]
    | str _ =>
      right
      rcases hopCases with rfl | rfl <;> simp [Fir.primResult, Fir.natArgs, Fir.arrResult]
  | erased | ctor _ _ =>
    right
    rcases hopCases with rfl | rfl <;> simp [Fir.primResult, Fir.natArgs, Fir.arrResult]

private theorem natBoundOfPrim_pair {op : Lam.Prim} {args : List Arg} {fact : NatBoundFact}
    (h : natBoundOfPrim op args = some fact) : ∃ a1 a2, args = [a1, a2] := by
  unfold natBoundOfPrim at h
  split at h <;> first | exact ⟨_, _, rfl⟩ | cases h

/-- The arm `findAlt` selects from a `caseNatBound` case is `CodeOk` under the enclosing shapes,
or it is an arm whose key matches the bound fact and is `CodeOk` under the narrowed shapes. -/
private theorem codeOk_of_findAlt_bound {P : Fir.Program} {cert : ShapeCert} {fs : FunShapes}
    {fact : NatBoundFact} {alts : List Alt} {d : Option Code} {k : CtorKey} {arm : Code}
    (halts : AltsOkBound P cert fs fact alts) (hd : OptOk P cert fs d)
    (hfa : findAlt alts d k = some arm) :
    CodeOk P cert fs arm ∨
      (fact.matchesKey P.known k = true ∧
        CodeOk P cert (fs.refineVar fact.var fact.bound) arm) := by
  induction alts with
  | nil =>
    simp only [findAlt] at hfa
    cases d with
    | none => cases hfa
    | some dc =>
      simp only [Option.some.injEq] at hfa; subst hfa
      cases hd with | present hdc => exact .inl hdc
  | cons a rest ih =>
    cases a with
    | mk key body =>
      cases halts with
      | cons hbody hrest =>
        simp only [findAlt] at hfa
        by_cases heq : key = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfa
          subst hfa
          by_cases hm : fact.matchesKey P.known key = true
          · simp only [hm, ↓reduceIte] at hbody; exact .inr ⟨hm, hbody⟩
          · simp only [hm] at hbody; exact .inl hbody
        · have hb : (key == k) = false := beq_false_of_ne heq
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfa
          exact ih hrest hfa

private theorem evalCode_refl_of_checkReflCodeAux_refine {allowNatRec myNatMeasure : Bool}
    {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand} {myRank Δ Kbound measDepth : Nat} {fsh : FunShapes} {retTrue : CtorKey}
    {v0 : Fir.Val} (hchk : Checked P cert)
    (ihCall : ∀ (c : PtrEqCand) (pfxVals : List Fir.Val) (w₁ w₂ : Fir.Val),
      c ∈ cands →
      pfxVals.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pfxVals ++ [w₁, w₂]) →
      FirValKeyEq w₁ w₂ →
      (c.natMeasure = true → ∃ n, pfxVals = [.lit (.nat n)]) →
      ((myNatMeasure = false ∧ c.sccRank < myRank ∧ (allowNatRec = false →
          (if c.natMeasure then match pfxVals with | [m] => valDepth m | _ => 0 else ctorDepth w₁)
            ≤ ctorDepth v0 + Δ)) ∨
       (c.sccRank = myRank ∧
          if myNatMeasure then
            c.natMeasure = true ∧
              (match pfxVals with | [m] => valDepth m | _ => 0) < measDepth
          else
            c.natMeasure = false ∧ depthOf allowNatRec w₁ < depthOf allowNatRec v0)) →
      ∃ k, (allowNatRec = false → k ≤ Kbound) ∧
        ((∃ ci, Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .ok (.ctor ci []) ∧
            ci.key = c.trueCtor) ∨
         Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .stuck)) :
    ∀ (fuel : Nat) (jps : JpEnv) (env : ReflEnv) (code : Code) (B : Nat × Nat) (ρ : Env) (J : List JEntry) {fsc : FunShapes},
      checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps env code = some B →
      B.1 ≤ Δ →
      B.2 ≤ Kbound →
      ShapesRefine cert fsc fsh →
      EnvOk cert arrEnc fsc ρ →
      CodeOk P cert fsc code →
      env.Satisfies allowNatRec P cert ρ v0 measDepth →
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps →
      ∃ k, (allowNatRec = false → k ≤ Kbound) ∧
        ((∃ ci, Fir.eval P k ρ J code = .ok (.ctor ci []) ∧ ci.key = retTrue) ∨
         Fir.eval P k ρ J code = .stuck) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihStrong =>
    cases fuel with
    | zero => intro _ _ _ _ _ _ _ h; simp [checkReflCodeAux] at h
    | succ fuel =>
      have ih := ihStrong fuel (Nat.lt_succ_self fuel)
      intro jps env code B ρ J fsc hrc hGainB hLeafB hR hEnvOkC hCodeOk hs hJsat
      have hEnvOk := hR.envOk hEnvOkC
      cases code with
      | trap => simp [checkReflCodeAux] at hrc
      | ret a =>
        cases a with
        | lit _ | erased => simp [checkReflCodeAux] at hrc
        | var z =>
          simp only [checkReflCodeAux] at hrc
          split at hrc
          · rename_i hfc
            simp only [beq_iff_eq] at hfc
            obtain ⟨c, hgz, hkey⟩ := hs.findKnownCtorConst?_sound hEnvOk hfc
            refine ⟨0, fun _ => Nat.zero_le _, .inl ⟨c, ?_, hkey⟩⟩
            rw [Fir.eval_ret]; simp [Fir.Arg.eval, hgz, Sem.Result.ofOption]
          · cases hrc
      | jp j ps isRec b k =>
        simp only [checkReflCodeAux] at hrc
        cases isRec with
        | true => simp at hrc
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrc
          cases hCodeOk with
          | jp hpsOk hbodyOk hkOk =>
            obtain ⟨clock, hkb, hres⟩ :=
              ih ((j, ps, b, env, []) :: jps) env k B ρ _ hrc hGainB hLeafB hR hEnvOkC hkOk hs
                (.cons hs hR hEnvOkC hpsOk hbodyOk (fun _ _ _ => rfl) hJsat hJsat)
            refine ⟨clock, hkb, ?_⟩
            rcases hres with ⟨ci, ev, hkey⟩ | hst
            · exact .inl ⟨ci, by rw [Fir.eval_jp]; exact ev, hkey⟩
            · exact .inr (by rw [Fir.eval_jp]; exact hst)
      | jmp j as =>
        simp only [checkReflCodeAux] at hrc
        cases hlu : lookupJpEnv j jps with
        | none => simp [hlu] at hrc
        | some res =>
          rcases res with ⟨⟨ps, b, env0, sh⟩, restJps⟩
          simp only [hlu] at hrc
          split at hrc
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq, nodupNat_iff] at hcond
            obtain ⟨⟨hlen, hnd⟩, hasBnd⟩ := hcond
            obtain ⟨ρ0, restJ, fse, hlJ, henv0, hR0, hEnvOk0, hParamsOk, hBodyOk, hAgree, hrest0⟩ :=
              lookupJpEnv_sound hJsat hlu
            cases hCodeOk with
            | jmp hargsOk =>
              obtain ⟨vs, hevAs, hvsLen⟩ := evalArgs_of_argBound hs hasBnd
              have hpsVs : ps.length = vs.length := hlen.trans hvsLen.symm
              have hvsOk : ValsOk cert arrEnc (fse.join j) vs := by
                rw [hR0.join j, ← hR.join j]
                exact Fir.Proof.Shape.argsSound hEnvOkC as (fsc.join j) vs hargsOk hevAs
              have hEnvOk' : EnvOk cert arrEnc fse (Fir.bindAll ρ0 ps vs) :=
                Fir.Proof.Shape.envOk_bindAll ps (fse.join j) vs ρ0 hEnvOk0 hParamsOk hvsOk
              have hs' := bindJpArgs_sat hEnvOk hs henv0 hAgree hnd hlen hevAs
              obtain ⟨clock, hkb, hres⟩ :=
                ih (shadowJpList ps restJps) (bindJpArgs fsh env ps as env0 sh) b B
                  (Fir.bindAll ρ0 ps vs) restJ
                  hrc hGainB hLeafB hR0 hEnvOk' hBodyOk hs' (hrest0.bindAll_vars hpsVs)
              refine ⟨clock, hkb, ?_⟩
              rcases hres with ⟨ci, ev, hkey⟩ | hst
              · refine .inl ⟨ci, ?_, hkey⟩
                rw [Fir.eval_jmp_of P clock ρ J hlJ hevAs]
                simp [Fir.jumpTo, hpsVs.symm, Fir.JEntry.after, ev]
              · refine .inr ?_
                rw [Fir.eval_jmp_of P clock ρ J hlJ hevAs]
                simp [Fir.jumpTo, hpsVs.symm, Fir.JEntry.after, hst]
          · cases hrc
      | tcall g as =>
        simp only [checkReflCodeAux] at hrc
        cases hcc : checkCandCallArgsAux allowNatRec myNatMeasure cands myRank env g as with
        | some res =>
          rcases res with ⟨tc, oGain⟩
          simp only [hcc] at hrc
          split at hrc
          · rename_i htcEq
            simp only [beq_iff_eq] at htcEq; subst htcEq
            simp only [Option.some.injEq] at hrc; subst hrc
            cases hCodeOk with
            | tcall hargsOk _ =>
              obtain ⟨vs, kg, hkb, hevAs, hres⟩ :=
                evalCandCallArgsAux_sound hEnvOkC hs hargsOk ihCall hcc hGainB
              refine ⟨kg, hkb, ?_⟩
              rcases hres with ⟨ci, hcall, hkc⟩ | hst
              · refine .inl ⟨ci, ?_, hkc⟩
                rw [Fir.eval_tcall, hevAs]; exact hcall
              · refine .inr ?_
                rw [Fir.eval_tcall, hevAs]; exact hst
          · cases hrc
        | none =>
          simp only [hcc] at hrc
          cases as with
          | nil => simp at hrc
          | cons a0 r0 =>
            cases r0 with
            | nil =>
              cases a0 with
              | lit _ | erased => simp at hrc
              | var x =>
                cases hfc : env.findKnownCtorConst? fsh x with
                | none => simp [hfc] at hrc
                | some tcx =>
                  simp only [hfc] at hrc
                  split at hrc
                  · rename_i hdec
                    simp only [Option.some.injEq] at hrc; subst hrc
                    obtain ⟨cx, hgx, hkx⟩ := hs.findKnownCtorConst?_sound hEnvOk hfc
                    obtain ⟨c', hevc, hkc'⟩ := evalCall_decide_true hdec hkx
                    refine ⟨1, fun _ => hLeafB, .inl ⟨c', ?_, hkc'⟩⟩
                    rw [Fir.eval_tcall, Fir.evalArgs_cons, Fir.evalArgs_nil]
                    simp [Fir.Arg.eval, hgx, Sem.Result.ofOption, hevc]
                  · cases hrc
            | cons a1 r1 =>
              cases r1 with
              | cons _ _ => simp at hrc
              | nil =>
                cases a0 with
                | lit _ | erased => simp at hrc
                | var x =>
                  cases a1 with
                  | lit _ | erased => simp at hrc
                  | var y =>
                    cases hfx : env.findKnownCtorConst? fsh x with
                    | none => simp [hfx] at hrc
                    | some tcx =>
                      cases hfy : env.findKnownCtorConst? fsh y with
                      | none => simp [hfx, hfy] at hrc
                      | some tcy =>
                        simp only [hfx, hfy] at hrc
                        split at hrc
                        · rename_i hcond
                          simp only [Option.some.injEq] at hrc; subst hrc
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          obtain ⟨⟨rfl, rfl⟩, hand⟩ := hcond
                          obtain ⟨cx, hgx, hkx⟩ := hs.findKnownCtorConst?_sound hEnvOk hfx
                          obtain ⟨cy, hgy, hky⟩ := hs.findKnownCtorConst?_sound hEnvOk hfy
                          obtain ⟨c', hevc, hkc'⟩ := evalCall_boolAnd_true hand hkx hky
                          refine ⟨1, fun _ => hLeafB, .inl ⟨c', ?_, hkc'⟩⟩
                          rw [Fir.eval_tcall, Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil]
                          simp [Fir.Arg.eval, hgx, hgy, Sem.Result.ofOption, hevc]
                        · cases hrc
      | case x alts d =>
        cases hCodeOk with
        | case haltsOk hdOk =>
          simp only [checkReflCodeAux] at hrc
          cases hfcc : env.findKnownCtorConst? fsh x with
          | some tc =>
            simp only [hfcc] at hrc
            cases hfa : findAlt alts d tc with
            | none => simp [hfa] at hrc
            | some arm =>
              simp only [hfa] at hrc
              obtain ⟨c, hgx, hkey⟩ := hs.findKnownCtorConst?_sound hEnvOk hfcc
              obtain ⟨clock, hkb, hres⟩ :=
                ih jps env arm B ρ J hrc hGainB hLeafB hR hEnvOkC
                  (codeOk_of_findAlt haltsOk hdOk hfa) hs hJsat
              refine ⟨clock, hkb, ?_⟩
              rcases hres with ⟨ci, ev, hkc⟩ | hst
              · refine .inl ⟨ci, ?_, hkc⟩
                rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor, hkey]
                rw [evalAlts_of_findAlt hfa]; exact ev
              · refine .inr ?_
                rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor, hkey]
                rw [evalAlts_of_findAlt hfa]; exact hst
          | none =>
            simp only [hfcc] at hrc
            cases hfeq : env.findEqKnownCtor? x with
            | some k =>
              simp only [hfeq] at hrc
              cases hfa : findAlt alts d k with
              | none => simp [hfa] at hrc
              | some arm =>
                simp only [hfa] at hrc
                obtain ⟨vx, fs, hgx, hasx⟩ := hs.findEqKnownCtor?_sound hfeq
                have hs' : ({ env with knownCtor := (x, k) :: env.knownCtor }).Satisfies
                    allowNatRec P cert ρ v0 measDepth :=
                  { hs with
                    knownCtor := fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨vx, fs, hgx, hasx⟩
                      · exact hs.knownCtor p hOld }
                obtain ⟨clock, hkb, hres⟩ :=
                  ih jps _ arm B ρ J hrc hGainB hLeafB hR hEnvOkC
                    (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                refine ⟨clock, hkb, ?_⟩
                rcases hres with ⟨ci, ev, hkc⟩ | hst
                · refine .inl ⟨ci, ?_, hkc⟩
                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                  rw [evalAlts_of_findAlt hfa]; exact ev
                · refine .inr ?_
                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                  rw [evalAlts_of_findAlt hfa]; exact hst
            | none =>
              simp only [hfeq] at hrc
              by_cases hbx : env.bound.contains x = true
              · simp only [hbx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrc
                obtain ⟨vx, hgx⟩ := hs.bound x (List.contains_iff_mem.mp hbx)
                cases hks : shapeCtorKeys? cert (fsh.var x) with
                | some ks =>
                  simp only [hks] at hrc
                  obtain ⟨ck, fs, hasx, hckMem⟩ := valOk_asCtor_mem_shapeCtorKeys (P := P) hks (hEnvOk x vx hgx)
                  obtain ⟨bx, harmCheck, hbx1, hbx2⟩ := checkAllBudget_mem hrc hckMem
                  cases hfa : findAlt alts d ck with
                  | none => simp [hfa] at harmCheck
                  | some arm =>
                    simp only [hfa] at harmCheck
                    have hs' : ({ env with knownCtor := (x, ck) :: env.knownCtor }).Satisfies
                        allowNatRec P cert ρ v0 measDepth :=
                      { hs with
                        knownCtor := fun p hp => by
                          rcases List.mem_cons.mp hp with rfl | hOld
                          · exact ⟨vx, fs, hgx, hasx⟩
                          · exact hs.knownCtor p hOld }
                    obtain ⟨clock, hkb, hres⟩ :=
                      ih jps _ arm bx ρ J harmCheck (hbx1.trans hGainB) (hbx2.trans hLeafB) hR hEnvOkC
                        (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                    refine ⟨clock, hkb, ?_⟩
                    rcases hres with ⟨ci, ev, hkc⟩ | hst
                    · refine .inl ⟨ci, ?_, hkc⟩
                      rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                      rw [evalAlts_of_findAlt hfa]; exact ev
                    · refine .inr ?_
                      rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                      rw [evalAlts_of_findAlt hfa]; exact hst
                | none =>
                  simp only [hks] at hrc
                  by_cases hfb : (!allowNatRec && d.isNone) = true
                  · simp only [hfb, ↓reduceIte] at hrc
                    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hfb
                    obtain ⟨_, rfl⟩ := hfb
                    cases hasx : vx.asCtor P.known with
                    | none =>
                      refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                      rw [Fir.eval_case, hgx]; simp [Sem.Result.ofOption, hasx]
                    | some px =>
                      rcases px with ⟨ck, fs⟩
                      cases hfa : findAlt alts none ck with
                      | none =>
                        refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                        rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                        exact evalAlts_of_findAlt_none hfa
                      | some arm =>
                        have hckMem : ck ∈ alts.map (·.key) := mem_keys_of_findAlt_none_some hfa
                        obtain ⟨bx, harmCheck, hbx1, hbx2⟩ := checkAllBudget_mem hrc hckMem
                        simp only [hfa] at harmCheck
                        have hs' : ({ env with knownCtor := (x, ck) :: env.knownCtor }).Satisfies
                            allowNatRec P cert ρ v0 measDepth :=
                          { hs with
                            knownCtor := fun p hp => by
                              rcases List.mem_cons.mp hp with rfl | hOld
                              · exact ⟨vx, fs, hgx, hasx⟩
                              · exact hs.knownCtor p hOld }
                        obtain ⟨clock, hkb, hres⟩ :=
                          ih jps _ arm bx ρ J harmCheck (hbx1.trans hGainB) (hbx2.trans hLeafB) hR hEnvOkC
                            (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                        refine ⟨clock, hkb, ?_⟩
                        rcases hres with ⟨ci, ev, hkc⟩ | hst
                        · refine .inl ⟨ci, ?_, hkc⟩
                          rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                          rw [evalAlts_of_findAlt hfa]; exact ev
                        · refine .inr ?_
                          rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                          rw [evalAlts_of_findAlt hfa]; exact hst
                  · have hfbF : (!allowNatRec && d.isNone) = false := Bool.eq_false_iff.mpr hfb
                    simp only [hfbF, Bool.false_eq_true, ↓reduceIte] at hrc
                    by_cases hnat : ((allowNatRec && env.isKnownNat fsh x) ||
                        (myNatMeasure && (env.leMeasure.contains x || env.ltMeasure.contains x))) = true
                    · simp only [hnat, ↓reduceIte] at hrc
                      have hvxNat : ∃ n, vx = .lit (.nat n) := by
                        simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hnat
                        rcases hnat with ⟨_, hkn⟩ | ⟨_, hle | hlt⟩
                        · exact isKnownNat_sound hEnvOk hs hgx hkn
                        · obtain ⟨n, hgx', _⟩ := hs.leMeasure x hle
                          rw [hgx, Option.some.injEq] at hgx'; exact ⟨n, hgx'⟩
                        · obtain ⟨n, hgx', _⟩ := hs.ltMeasure x hlt
                          rw [hgx, Option.some.injEq] at hgx'; exact ⟨n, hgx'⟩
                      cases hnz : P.known.natZero with
                      | none => simp [hnz] at hrc
                      | some kz =>
                        cases hns : P.known.natSucc with
                        | none => simp [hnz, hns] at hrc
                        | some ks =>
                          simp only [hnz, hns] at hrc
                          split at hrc
                          · rename_i bZ bS hZ hS
                            simp only [Option.some.injEq] at hrc; subst hrc
                            obtain ⟨n, rfl⟩ := hvxNat
                            cases n with
                            | zero =>
                              cases hfa : findAlt alts d kz with
                              | none => simp [hfa] at hZ
                              | some arm =>
                                simp only [hfa] at hZ
                                have hasx : (Fir.Val.lit (.nat 0)).asCtor P.known = some (kz, []) := by
                                  simp [Fir.Val.asCtor, hnz]
                                have hs' : ({ env with knownCtor := (x, kz) :: env.knownCtor }).Satisfies
                                    allowNatRec P cert ρ v0 measDepth :=
                                  { hs with
                                    knownCtor := fun p hp => by
                                      rcases List.mem_cons.mp hp with rfl | hOld
                                      · exact ⟨.lit (.nat 0), [], hgx, hasx⟩
                                      · exact hs.knownCtor p hOld }
                                obtain ⟨clock, hkb, hres⟩ :=
                                  ih jps _ arm bZ ρ J hZ
                                    ((Nat.le_max_left _ _).trans hGainB)
                                    ((Nat.le_max_left _ _).trans hLeafB)
                                    hR hEnvOkC (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                                refine ⟨clock, hkb, ?_⟩
                                rcases hres with ⟨ci, ev, hkc⟩ | hst
                                · refine .inl ⟨ci, ?_, hkc⟩
                                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                                  rw [evalAlts_of_findAlt hfa]; exact ev
                                · refine .inr ?_
                                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                                  rw [evalAlts_of_findAlt hfa]; exact hst
                            | succ m =>
                              cases hfa : findAlt alts d ks with
                              | none => simp [hfa] at hS
                              | some arm =>
                                simp only [hfa] at hS
                                have hasx : (Fir.Val.lit (.nat (m + 1))).asCtor P.known = some (ks, [.lit (.nat m)]) := by
                                  simp [Fir.Val.asCtor, hns]
                                have hs' : ({ env with knownCtor := (x, ks) :: env.knownCtor }).Satisfies
                                    allowNatRec P cert ρ v0 measDepth :=
                                  { hs with
                                    knownCtor := fun p hp => by
                                      rcases List.mem_cons.mp hp with rfl | hOld
                                      · exact ⟨.lit (.nat (m + 1)), [.lit (.nat m)], hgx, hasx⟩
                                      · exact hs.knownCtor p hOld }
                                obtain ⟨clock, hkb, hres⟩ :=
                                  ih jps _ arm bS ρ J hS
                                    ((Nat.le_max_right _ _).trans hGainB)
                                    ((Nat.le_max_right _ _).trans hLeafB)
                                    hR hEnvOkC (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                                refine ⟨clock, hkb, ?_⟩
                                rcases hres with ⟨ci, ev, hkc⟩ | hst
                                · refine .inl ⟨ci, ?_, hkc⟩
                                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                                  rw [evalAlts_of_findAlt hfa]; exact ev
                                · refine .inr ?_
                                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                                  rw [evalAlts_of_findAlt hfa]; exact hst
                          · cases hrc
                    · have hnf : ((allowNatRec && env.isKnownNat fsh x) ||
                          (myNatMeasure && (env.leMeasure.contains x || env.ltMeasure.contains x))) = false :=
                        Bool.eq_false_iff.mpr hnat
                      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hrc; cases hrc
              · simp only [Bool.eq_false_iff.mpr hbx, Bool.not_false, ↓reduceIte] at hrc; cases hrc
      | bind z rhs k =>
        cases hCodeOk with
        | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hrhs haltsB hd =>
          obtain ⟨a1, a2, rfl⟩ := natBoundOfPrim_pair hfact
          simp only [checkReflCodeAux] at hrc
          by_cases hcond : ((if allowNatRec then (op == .natBeq || op == .natBle) else isReflBoolPrim op) &&
              checkReflEqArgPair allowNatRec fsh env a1 a2) = true
          · simp only [hcond, ↓reduceIte] at hrc
            simp only [Bool.and_eq_true] at hcond
            cases hbt : P.known.boolTrue with
            | none => simp [hbt] at hrc
            | some bt =>
              simp only [hbt] at hrc
              cases hci : P.ctorInfo? bt with
              | none => simp [hci] at hrc
              | some ci =>
                simp only [hci, Option.isSome_some, ↓reduceIte] at hrc
                rcases evalRhs_reflEq_argPair_cases hEnvOk hs hcond.1 hcond.2 hbt hci with hr | hst
                · have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                    (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhs hr)
                  have hkey : ci.key = bt := ctorInfo?_key hci
                  have hKill := hs.killVar_sat (z := z) (v := .ctor ci [])
                  have hs' : ({ env.killVar z with
                      bound := z :: (env.killVar z).bound
                      ctorConst := (z, bt) :: (env.killVar z).ctorConst
                      depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                      allowNatRec P cert (ρ.insert z (.ctor ci [])) v0 measDepth :=
                    { hKill with
                      bound := fun w hw => by
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · exact ⟨.ctor ci [], Src.NatMap.get?_insert_self _ _ _⟩
                        · exact hKill.bound w hOld
                      ctorConst := fun p hp => by
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨ci, Src.NatMap.get?_insert_self _ _ _, hkey⟩
                        · exact hKill.ctorConst p hOld
                      depthOffsets := fun p hp => by
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨.ctor ci [], Src.NatMap.get?_insert_self _ _ _,
                            by simp [ctorDepth, ctorDepthList]⟩
                        · exact hKill.depthOffsets p hOld }
                  cases fuel with
                  | zero => simp [checkReflCodeAux] at hrc
                  | succ fuel' =>
                    simp only [checkReflCodeAux, ReflEnv.findKnownCtorConst?, ReflEnv.findCtorConst?,
                      List.find?_cons, beq_self_eq_true, Option.map_some] at hrc
                    cases hfa : findAlt alts d bt with
                    | none => simp [hfa] at hrc
                    | some arm =>
                      simp only [hfa] at hrc
                      have hasc : (Fir.Val.ctor ci []).asCtor P.known = some (bt, []) := by
                        simp [Fir.Val.asCtor, hkey]
                      obtain ⟨fsa, hRa, hEnvOka, harmOk⟩ : ∃ fsa, ShapesRefine cert fsa fsh ∧
                          EnvOk cert arrEnc fsa (ρ.insert z (.ctor ci [])) ∧ CodeOk P cert fsa arm := by
                        rcases codeOk_of_findAlt_bound haltsB hd hfa with h | ⟨hm, h⟩
                        · exact ⟨fsc, hR, hEnvOk', h⟩
                        · obtain ⟨n, hx, hlt⟩ := Fir.Proof.Shape.natBound_sound hfact hboolNe hr hasc hm
                          refine ⟨_, hR.refineVar fact.var fact.bound, ?_, h⟩
                          refine Fir.Proof.Shape.envOk_refineVar hEnvOk' ?_ hlt
                          rw [FirFacts.get?_insert_ne _ _ (Ne.symm hne)]
                          exact hx
                      obtain ⟨clock, hkb, hres⟩ :=
                        ihStrong fuel' (by omega) (shadowJp z jps) _ arm B (ρ.insert z (.ctor ci [])) J
                          hrc hGainB hLeafB hRa hEnvOka harmOk hs' (hJsat.insert_var z (.ctor ci []))
                      have hgz : (ρ.insert z (.ctor ci [])).get? z = some (.ctor ci []) :=
                        Src.NatMap.get?_insert_self _ _ _
                      refine ⟨clock, hkb, ?_⟩
                      rcases hres with ⟨ci', ev, hkc⟩ | hst'
                      · refine .inl ⟨ci', ?_, hkc⟩
                        rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                        rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                        rw [evalAlts_of_findAlt hfa]; exact ev
                      · refine .inr ?_
                        rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                        rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                        rw [evalAlts_of_findAlt hfa]; exact hst'
                · refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                  rw [Fir.eval_bind_prim, hst]; rfl
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hrc
            by_cases hsymCond : (!allowNatRec && symPrimSafe P env op [a1, a2] &&
                [a1, a2].all (argBound env)) = true
            · simp only [hsymCond, ↓reduceIte] at hrc
              simp only [Bool.and_eq_true] at hsymCond
              obtain ⟨⟨hallowF, hsafe⟩, hasBnd⟩ := hsymCond
              obtain ⟨vs, hevAs, _⟩ := evalArgs_of_argBound hs hasBnd
              rcases symPrimSafe_cases hs hsafe hevAs with ⟨v, hprimOk⟩ | hprimStuck
              · have hr : Fir.evalRhs P ρ (.prim op [a1, a2]) = .ok v := by
                  rw [Fir.evalRhs_prim, hevAs]; exact hprimOk
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                  (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhs hr)
                have hKill := hs.killVar_sat (z := z) (v := v)
                let env' : ReflEnv := {
                  env.killVar z with
                  bound := z :: (env.killVar z).bound
                  syms := match primSym? env z op [a1, a2] with
                    | some sv => (z, sv) :: (env.killVar z).syms
                    | none => (env.killVar z).syms }
                have hs' : env'.Satisfies allowNatRec P cert (ρ.insert z v) v0 measDepth :=
                  { hKill with
                    bound := fun w hw => by
                      rcases List.mem_cons.mp hw with rfl | hOld
                      · exact ⟨v, Src.NatMap.get?_insert_self _ _ _⟩
                      · exact hKill.bound w hOld
                    syms := fun p hp => by
                      dsimp only [env'] at hp
                      cases hps : primSym? env z op [a1, a2] with
                      | none => simp only [hps] at hp; exact hKill.syms p hp
                      | some sv =>
                        simp only [hps] at hp
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨v, Src.NatMap.get?_insert_self _ _ _,
                            primSym?_sound hs (symPrimSafe_isSymPrim hsafe) hevAs hprimOk hps⟩
                        · exact hKill.syms p hOld }
                have hArmOk : ∀ {ck : CtorKey} {fs : List Fir.Val} {arm : Code},
                    v.asCtor P.known = some (ck, fs) → findAlt alts d ck = some arm →
                    ∃ fsa, ShapesRefine cert fsa fsh ∧ EnvOk cert arrEnc fsa (ρ.insert z v) ∧
                      CodeOk P cert fsa arm := by
                  intro ck fs arm hasc hfa
                  rcases codeOk_of_findAlt_bound haltsB hd hfa with h | ⟨hm, h⟩
                  · exact ⟨fsc, hR, hEnvOk', h⟩
                  · obtain ⟨n, hx, hlt⟩ := Fir.Proof.Shape.natBound_sound hfact hboolNe hr hasc hm
                    refine ⟨_, hR.refineVar fact.var fact.bound, ?_, h⟩
                    refine Fir.Proof.Shape.envOk_refineVar hEnvOk' ?_ hlt
                    rw [FirFacts.get?_insert_ne _ _ (Ne.symm hne)]
                    exact hx
                have hgz : (ρ.insert z v).get? z = some v := Src.NatMap.get?_insert_self _ _ _
                cases fuel with
                | zero => simp [checkReflCodeAux] at hrc
                | succ fuel' =>
                  change checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue
                    (fuel' + 1) (shadowJp z jps) env' (.case z alts d) = some B at hrc
                  simp only [checkReflCodeAux] at hrc
                  cases hfcc : env'.findKnownCtorConst? fsh z with
                  | some tc =>
                    simp only [hfcc] at hrc
                    cases hfa : findAlt alts d tc with
                    | none => simp [hfa] at hrc
                    | some arm =>
                      simp only [hfa] at hrc
                      obtain ⟨c, hgz', hkey⟩ := hs'.findKnownCtorConst?_sound (hR.envOk hEnvOk') hfcc
                      rw [hgz, Option.some.injEq] at hgz'; subst hgz'
                      have hasc : (Fir.Val.ctor c []).asCtor P.known = some (tc, []) := by
                        simp [Fir.Val.asCtor, hkey]
                      obtain ⟨fsa, hRa, hEnvOka, harmOk⟩ := hArmOk hasc hfa
                      obtain ⟨clock, hkb, hres⟩ :=
                        ihStrong fuel' (by omega) (shadowJp z jps) env' arm B (ρ.insert z (.ctor c [])) J
                          hrc hGainB hLeafB hRa hEnvOka harmOk hs' (hJsat.insert_var z (.ctor c []))
                      refine ⟨clock, hkb, ?_⟩
                      rcases hres with ⟨ci', ev, hkc⟩ | hst'
                      · refine .inl ⟨ci', ?_, hkc⟩
                        rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                        rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                        rw [evalAlts_of_findAlt hfa]; exact ev
                      · refine .inr ?_
                        rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                        rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                        rw [evalAlts_of_findAlt hfa]; exact hst'
                  | none =>
                    simp only [hfcc] at hrc
                    cases hfeq : env'.findEqKnownCtor? z with
                    | some ck =>
                      simp only [hfeq] at hrc
                      cases hfa : findAlt alts d ck with
                      | none => simp [hfa] at hrc
                      | some arm =>
                        simp only [hfa] at hrc
                        obtain ⟨vz', fs, hgz', hasc⟩ := hs'.findEqKnownCtor?_sound hfeq
                        rw [hgz, Option.some.injEq] at hgz'; subst hgz'
                        have hs'' : ({ env' with knownCtor := (z, ck) :: env'.knownCtor }).Satisfies
                            allowNatRec P cert (ρ.insert z v) v0 measDepth :=
                          { hs' with
                            knownCtor := fun p hp => by
                              rcases List.mem_cons.mp hp with rfl | hOld
                              · exact ⟨v, fs, hgz, hasc⟩
                              · exact hs'.knownCtor p hOld }
                        obtain ⟨fsa, hRa, hEnvOka, harmOk⟩ := hArmOk hasc hfa
                        obtain ⟨clock, hkb, hres⟩ :=
                          ihStrong fuel' (by omega) (shadowJp z jps) _ arm B (ρ.insert z v) J
                            hrc hGainB hLeafB hRa hEnvOka harmOk hs'' (hJsat.insert_var z v)
                        refine ⟨clock, hkb, ?_⟩
                        rcases hres with ⟨ci', ev, hkc⟩ | hst'
                        · refine .inl ⟨ci', ?_, hkc⟩
                          rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                          rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                          rw [evalAlts_of_findAlt hfa]; exact ev
                        · refine .inr ?_
                          rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                          rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                          rw [evalAlts_of_findAlt hfa]; exact hst'
                    | none =>
                      simp only [hfeq] at hrc
                      have hbz : env'.bound.contains z = true := by simp [env']
                      simp only [hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrc
                      cases hks : shapeCtorKeys? cert (fsh.var z) with
                      | some ks =>
                        simp only [hks] at hrc
                        obtain ⟨ck, fs, hasc, hckMem⟩ :=
                          valOk_asCtor_mem_shapeCtorKeys (P := P) hks ((hR.envOk hEnvOk') z v hgz)
                        obtain ⟨bx, harmCheck, hbx1, hbx2⟩ := checkAllBudget_mem hrc hckMem
                        cases hfa : findAlt alts d ck with
                        | none => simp [hfa] at harmCheck
                        | some arm =>
                          simp only [hfa] at harmCheck
                          have hs'' : ({ env' with knownCtor := (z, ck) :: env'.knownCtor }).Satisfies
                              allowNatRec P cert (ρ.insert z v) v0 measDepth :=
                            { hs' with
                              knownCtor := fun p hp => by
                                rcases List.mem_cons.mp hp with rfl | hOld
                                · exact ⟨v, fs, hgz, hasc⟩
                                · exact hs'.knownCtor p hOld }
                          obtain ⟨fsa, hRa, hEnvOka, harmOk⟩ := hArmOk hasc hfa
                          obtain ⟨clock, hkb, hres⟩ :=
                            ihStrong fuel' (by omega) (shadowJp z jps) _ arm bx (ρ.insert z v) J
                              harmCheck (hbx1.trans hGainB) (hbx2.trans hLeafB)
                              hRa hEnvOka harmOk hs'' (hJsat.insert_var z v)
                          refine ⟨clock, hkb, ?_⟩
                          rcases hres with ⟨ci', ev, hkc⟩ | hst'
                          · refine .inl ⟨ci', ?_, hkc⟩
                            rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                            rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                            rw [evalAlts_of_findAlt hfa]; exact ev
                          · refine .inr ?_
                            rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                            rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                            rw [evalAlts_of_findAlt hfa]; exact hst'
                      | none =>
                        simp only [hks, hallowF, Bool.true_and] at hrc
                        cases d with
                        | none =>
                          simp only [Option.isNone_none, ↓reduceIte] at hrc
                          cases hasc : v.asCtor P.known with
                          | none =>
                            refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                            rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                            rw [Fir.eval_case, hgz]; simp [Sem.Result.ofOption, hasc]
                          | some pv =>
                            rcases pv with ⟨ck, fs⟩
                            cases hfa : findAlt alts none ck with
                            | none =>
                              refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                              rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                              rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                              exact evalAlts_of_findAlt_none hfa
                            | some arm =>
                              have hckMem : ck ∈ alts.map (·.key) := mem_keys_of_findAlt_none_some hfa
                              obtain ⟨bx, harmCheck, hbx1, hbx2⟩ := checkAllBudget_mem hrc hckMem
                              simp only [hfa] at harmCheck
                              have hs'' : ({ env' with knownCtor := (z, ck) :: env'.knownCtor }).Satisfies
                                  allowNatRec P cert (ρ.insert z v) v0 measDepth :=
                                { hs' with
                                  knownCtor := fun p hp => by
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · exact ⟨v, fs, hgz, hasc⟩
                                    · exact hs'.knownCtor p hOld }
                              obtain ⟨fsa, hRa, hEnvOka, harmOk⟩ := hArmOk hasc hfa
                              obtain ⟨clock, hkb, hres⟩ :=
                                ihStrong fuel' (by omega) (shadowJp z jps) _ arm bx (ρ.insert z v) J
                                  harmCheck (hbx1.trans hGainB) (hbx2.trans hLeafB)
                                  hRa hEnvOka harmOk hs'' (hJsat.insert_var z v)
                              refine ⟨clock, hkb, ?_⟩
                              rcases hres with ⟨ci', ev, hkc⟩ | hst'
                              · refine .inl ⟨ci', ?_, hkc⟩
                                rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                                rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                                rw [evalAlts_of_findAlt hfa]; exact ev
                              · refine .inr ?_
                                rw [Fir.eval_bind_prim, hr]; simp only [Sem.Result.bind_ok]
                                rw [Fir.eval_case, hgz]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc]
                                rw [evalAlts_of_findAlt hfa]; exact hst'
                        | some dc =>
                          have hallowFalse : allowNatRec = false := by
                            cases allowNatRec <;> simp at hallowF ⊢
                          have hnotLe : env'.leMeasure.contains z = false := by
                            cases hc : env'.leMeasure.contains z with
                            | false => rfl
                            | true =>
                              have hm := List.contains_iff_mem.mp hc
                              simp [env', ReflEnv.killVar] at hm
                          have hnotLt : env'.ltMeasure.contains z = false := by
                            cases hc : env'.ltMeasure.contains z with
                            | false => rfl
                            | true =>
                              have hm := List.contains_iff_mem.mp hc
                              simp [env', ReflEnv.killVar] at hm
                          simp only [hallowFalse, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
                            ↓reduceIte, Bool.false_and, hnotLe, hnotLt, Bool.or_self] at hrc
                          cases hrc
              · refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                simp [Fir.eval_bind_prim, Fir.evalRhs_prim, hevAs, Sem.Result.ofOption, hprimStuck, Sem.Result.bind]
            · simp only [Bool.eq_false_iff.mpr hsymCond, Bool.false_eq_true, ↓reduceIte] at hrc; cases hrc
        | bind hrhsOk hkOk =>
          cases rhs with
          | arg a =>
            cases a with
            | var u =>
              simp only [checkReflCodeAux] at hrc
              by_cases hbu : env.bound.contains u = true
              · simp only [hbu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrc
                obtain ⟨vu, hgu⟩ := hs.bound u (List.contains_iff_mem.mp hbu)
                have hr : Fir.evalRhs P ρ (.arg (.var u)) = .ok vu := by
                  rw [Fir.evalRhs_arg]; simp [Fir.Arg.eval, hgu, Sem.Result.ofOption]
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                  (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                obtain ⟨clock, hkb, hres⟩ :=
                  ih (shadowJp z jps) (bindAliasEnv env z u (isNatValShape (fsh.var u))) k B
                    (ρ.insert z vu) J hrc hGainB hLeafB hR hEnvOk' hkOk
                    (bindAliasEnv_sat hs hgu (fun h => valOk_nat_of_isNatValShape h (hEnvOk u vu hgu)))
                    (hJsat.insert_var z vu)
                refine ⟨clock, hkb, ?_⟩
                rcases hres with ⟨ci, ev, hkc⟩ | hst
                · exact .inl ⟨ci, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
                · exact .inr (by rw [Fir.eval_bind_arg, hr]; exact hst)
              · simp only [Bool.eq_false_iff.mpr hbu, Bool.not_false, ↓reduceIte] at hrc; cases hrc
            | lit l =>
              cases l with
              | nat n =>
                simp only [checkReflCodeAux] at hrc
                have hr : Fir.evalRhs P ρ (.arg (.lit (.nat n))) = .ok (.lit (.nat n)) := rfl
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                  (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                have hKill := hs.killVar_sat (z := z) (v := .lit (.nat n))
                have hs' : ({ env.killVar z with
                    bound := z :: (env.killVar z).bound
                    syms := (z, .lit (.nat n)) :: (env.killVar z).syms
                    natVars := z :: (env.killVar z).natVars
                    depthOffsets := (z, 0) :: (env.killVar z).depthOffsets }).Satisfies
                    allowNatRec P cert (ρ.insert z (.lit (.nat n))) v0 measDepth :=
                  { hKill with
                    bound := fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hOld
                      · exact ⟨.lit (.nat n), Src.NatMap.get?_insert_self _ _ _⟩
                      · exact hKill.bound x hOld
                    syms := fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨.lit (.nat n), Src.NatMap.get?_insert_self _ _ _, .lit (.nat n)⟩
                      · exact hKill.syms p hOld
                    natVars := fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hOld
                      · exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
                      · exact hKill.natVars x hOld
                    depthOffsets := fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨.lit (.nat n), Src.NatMap.get?_insert_self _ _ _, by simp [ctorDepth]⟩
                      · exact hKill.depthOffsets p hOld }
                obtain ⟨clock, hkb, hres⟩ :=
                  ih (shadowJp z jps) _ k B (ρ.insert z (.lit (.nat n))) J hrc hGainB hLeafB
                    hR hEnvOk' hkOk hs' (hJsat.insert_var z (.lit (.nat n)))
                refine ⟨clock, hkb, ?_⟩
                rcases hres with ⟨ci, ev, hkc⟩ | hst
                · exact .inl ⟨ci, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
                · exact .inr (by rw [Fir.eval_bind_arg, hr]; exact hst)
              | str s =>
                simp only [checkReflCodeAux] at hrc
                have hr : Fir.evalRhs P ρ (.arg (.lit (.str s))) = .ok (.lit (.str s)) := rfl
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                  (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                have hKill := hs.killVar_sat (z := z) (v := .lit (.str s))
                have hs' : ({ env.killVar z with
                    bound := z :: (env.killVar z).bound
                    syms := (z, .lit (.str s)) :: (env.killVar z).syms
                    depthOffsets := (z, 0) :: (env.killVar z).depthOffsets }).Satisfies
                    allowNatRec P cert (ρ.insert z (.lit (.str s))) v0 measDepth :=
                  { hKill with
                    bound := fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hOld
                      · exact ⟨.lit (.str s), Src.NatMap.get?_insert_self _ _ _⟩
                      · exact hKill.bound x hOld
                    syms := fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨.lit (.str s), Src.NatMap.get?_insert_self _ _ _, .lit (.str s)⟩
                      · exact hKill.syms p hOld
                    depthOffsets := fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨.lit (.str s), Src.NatMap.get?_insert_self _ _ _, by simp [ctorDepth]⟩
                      · exact hKill.depthOffsets p hOld }
                obtain ⟨clock, hkb, hres⟩ :=
                  ih (shadowJp z jps) _ k B (ρ.insert z (.lit (.str s))) J hrc hGainB hLeafB
                    hR hEnvOk' hkOk hs' (hJsat.insert_var z (.lit (.str s)))
                refine ⟨clock, hkb, ?_⟩
                rcases hres with ⟨ci, ev, hkc⟩ | hst
                · exact .inl ⟨ci, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
                · exact .inr (by rw [Fir.eval_bind_arg, hr]; exact hst)
            | erased =>
              simp only [checkReflCodeAux] at hrc
              have hr : Fir.evalRhs P ρ (.arg .erased) = .ok .erased := rfl
              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
              have hKill := hs.killVar_sat (z := z) (v := .erased)
              have hs' : ({ env.killVar z with
                  bound := z :: (env.killVar z).bound
                  syms := (z, .erased) :: (env.killVar z).syms
                  depthOffsets := (z, 0) :: (env.killVar z).depthOffsets }).Satisfies
                  allowNatRec P cert (ρ.insert z .erased) v0 measDepth :=
                { hKill with
                  bound := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hOld
                    · exact ⟨.erased, Src.NatMap.get?_insert_self _ _ _⟩
                    · exact hKill.bound x hOld
                  syms := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hOld
                    · exact ⟨.erased, Src.NatMap.get?_insert_self _ _ _, .erased⟩
                    · exact hKill.syms p hOld
                  depthOffsets := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hOld
                    · exact ⟨.erased, Src.NatMap.get?_insert_self _ _ _, by simp [ctorDepth]⟩
                    · exact hKill.depthOffsets p hOld }
              obtain ⟨clock, hkb, hres⟩ :=
                ih (shadowJp z jps) _ k B (ρ.insert z .erased) J hrc hGainB hLeafB
                  hR hEnvOk' hkOk hs' (hJsat.insert_var z .erased)
              refine ⟨clock, hkb, ?_⟩
              rcases hres with ⟨ci, ev, hkc⟩ | hst
              · exact .inl ⟨ci, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
              · exact .inr (by rw [Fir.eval_bind_arg, hr]; exact hst)
          | ctor ci as =>
            simp only [checkReflCodeAux] at hrc
            by_cases hbad : (as.length != ci.arity || !as.all (argBound env)) = true
            · simp [hbad] at hrc
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrc
              have hgood : as.length = ci.arity ∧ as.all (argBound env) = true := by
                cases h1 : (as.length != ci.arity) <;> cases h2 : as.all (argBound env) <;> simp_all
              obtain ⟨vs, hevAs, hvsLen⟩ := evalArgs_of_argBound hs hgood.2
              have hr : Fir.evalRhs P ρ (.ctor ci as) = .ok (.ctor ci vs) := by
                rw [Fir.evalRhs_ctor, hevAs]
                simp [Sem.Result.ofOption, hvsLen, hgood.1]
              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
              have hKill := hs.killVar_sat (z := z) (v := .ctor ci vs)
              let step := if ci.key == .arr then as.length + 1 else 1
              have hs' : ({ env.killVar z with
                  bound := z :: (env.killVar z).bound
                  knownCtor := (z, ci.key) :: (env.killVar z).knownCtor
                  ctorConst := if as.isEmpty then (z, ci.key) :: (env.killVar z).ctorConst
                               else (env.killVar z).ctorConst
                  syms := match ctorSym? env z ci.key as with
                          | some sv => (z, sv) :: (env.killVar z).syms
                          | none => (env.killVar z).syms
                  depthOffsets := match listMaxOpt (as.map env.argDepthOffset?) with
                          | some d => (z, d + step) :: (env.killVar z).depthOffsets
                          | none => (env.killVar z).depthOffsets }).Satisfies
                  allowNatRec P cert (ρ.insert z (.ctor ci vs)) v0 measDepth :=
                { hKill with
                  bound := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hOld
                    · exact ⟨.ctor ci vs, Src.NatMap.get?_insert_self _ _ _⟩
                    · exact hKill.bound x hOld
                  knownCtor := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hOld
                    · exact ⟨.ctor ci vs, vs, Src.NatMap.get?_insert_self _ _ _, rfl⟩
                    · exact hKill.knownCtor p hOld
                  ctorConst := fun p hp => by
                    dsimp only at hp
                    split at hp
                    · rename_i hemp
                      have hasNil : as = [] := List.isEmpty_iff.mp hemp
                      have hvsNil : vs = [] := List.eq_nil_of_length_eq_zero (by rw [hvsLen, hasNil]; rfl)
                      subst hvsNil
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨ci, Src.NatMap.get?_insert_self _ _ _, rfl⟩
                      · exact hKill.ctorConst p hOld
                    · exact hKill.ctorConst p hp
                  syms := fun p hp => by
                    dsimp only at hp
                    cases hcs : ctorSym? env z ci.key as with
                    | none => simp only [hcs] at hp; exact hKill.syms p hp
                    | some sv =>
                      simp only [hcs] at hp
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · exact ⟨.ctor ci vs, Src.NatMap.get?_insert_self _ _ _, ctorSym?_sound hs hevAs hcs⟩
                      · exact hKill.syms p hOld
                  depthOffsets := fun p hp => by
                    dsimp only at hp
                    cases hlm : listMaxOpt (as.map env.argDepthOffset?) with
                    | none => simp only [hlm] at hp; exact hKill.depthOffsets p hp
                    | some d =>
                      simp only [hlm] at hp
                      rcases List.mem_cons.mp hp with rfl | hOld
                      · have hdl := ctorDepthList_le_of_forall (listMaxOpt_args_sound hs hevAs hlm)
                        refine ⟨.ctor ci vs, Src.NatMap.get?_insert_self _ _ _, ?_⟩
                        simp only [ctorDepth, step, hvsLen]
                        cases (ci.key == .arr) <;> simp <;> omega
                      · exact hKill.depthOffsets p hOld }
              obtain ⟨clock, hkb, hres⟩ :=
                ih (shadowJp z jps) _ k B (ρ.insert z (.ctor ci vs)) J hrc hGainB hLeafB
                  hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor ci vs))
              refine ⟨clock, hkb, ?_⟩
              rcases hres with ⟨ci', ev, hkc⟩ | hst
              · exact .inl ⟨ci', by rw [Fir.eval_bind_ctor, hr]; exact ev, hkc⟩
              · exact .inr (by rw [Fir.eval_bind_ctor, hr]; exact hst)
          | proj x ck i =>
            simp only [checkReflCodeAux] at hrc
            let isMeasSucc := myNatMeasure && !allowNatRec &&
              P.known.natSucc == some ck && P.known.natZero != some ck && i == 0 &&
              (env.leMeasure.contains x || env.ltMeasure.contains x)
            let projOk := projInBoundsAux allowNatRec P cert fsh env x ck i ||
              (!allowNatRec && env.bound.contains x &&
                P.known.natSucc != some ck && P.known.natZero != some ck) ||
              isMeasSucc
            by_cases hpok : projOk = true
            · have hpokF : (!projOk) = false := by simp [hpok]
              change (if !projOk then none else _) = some B at hrc
              simp only [hpokF, Bool.false_eq_true, ↓reduceIte] at hrc
              have hprojCases :
                  (∃ vx fs vz, ρ.get? x = some vx ∧ vx.asCtor P.known = some (ck, fs) ∧
                    fs[i]? = some vz ∧ Fir.evalRhs P ρ (.proj x ck i) = .ok vz ∧
                    (isMeasSucc = true → ∃ n, vz = .lit (.nat n) ∧ n < measDepth) ∧
                    (isMeasSucc = false → depthOf allowNatRec vz < depthOf allowNatRec vx ∧
                      ctorDepth vz ≤ ctorDepth vx)) ∨
                  Fir.evalRhs P ρ (.proj x ck i) = .stuck := by
                cases hms : isMeasSucc with
                | true =>
                  have hms' := hms
                  simp only [isMeasSucc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
                    bne_iff_ne, Bool.or_eq_true, List.contains_iff_mem] at hms'
                  obtain ⟨⟨⟨⟨⟨_, _⟩, hns⟩, hnzNe⟩, rfl⟩, hxLe | hxLt⟩ := hms'
                  · obtain ⟨n, hgx, hnLe⟩ := hs.leMeasure x hxLe
                    cases n with
                    | zero =>
                      right
                      rw [Fir.evalRhs_proj, hgx]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.projVal, Fir.Val.asCtor]
                      cases hnz : P.known.natZero with
                      | none => rfl
                      | some kz =>
                        have hne' : kz ≠ ck := fun heq => hnzNe (heq ▸ hnz)
                        simp [hne']
                    | succ m =>
                      left
                      have hasx : (Fir.Val.lit (.nat (m + 1))).asCtor P.known = some (ck, [.lit (.nat m)]) := by
                        simp [Fir.Val.asCtor, hns]
                      refine ⟨.lit (.nat (m + 1)), [.lit (.nat m)], .lit (.nat m), hgx, hasx, rfl,
                        by rw [Fir.evalRhs_proj, hgx]; simp [Sem.Result.ofOption, Fir.projVal, hasx],
                        fun _ => ⟨m, rfl, by omega⟩, fun h => by cases h⟩
                  · obtain ⟨n, hgx, hnLt⟩ := hs.ltMeasure x hxLt
                    cases n with
                    | zero =>
                      right
                      rw [Fir.evalRhs_proj, hgx]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.projVal, Fir.Val.asCtor]
                      cases hnz : P.known.natZero with
                      | none => rfl
                      | some kz =>
                        have hne' : kz ≠ ck := fun heq => hnzNe (heq ▸ hnz)
                        simp [hne']
                    | succ m =>
                      left
                      have hasx : (Fir.Val.lit (.nat (m + 1))).asCtor P.known = some (ck, [.lit (.nat m)]) := by
                        simp [Fir.Val.asCtor, hns]
                      refine ⟨.lit (.nat (m + 1)), [.lit (.nat m)], .lit (.nat m), hgx, hasx, rfl,
                        by rw [Fir.evalRhs_proj, hgx]; simp [Sem.Result.ofOption, Fir.projVal, hasx],
                        fun _ => ⟨m, rfl, by omega⟩, fun h => by cases h⟩
                | false =>
                  simp only [projOk, hms, Bool.or_false, Bool.or_eq_true] at hpok
                  rcases hpok with hpb | hgen
                  · obtain ⟨vx, fs, vz, hgx, hasx, hfsi, hr, hstep, hCtorLe⟩ :=
                      projInBoundsAux_eval hchk.wf hEnvOk hs hpb
                    exact .inl ⟨vx, fs, vz, hgx, hasx, hfsi, hr, (fun h => by cases h),
                      fun _ => ⟨hstep, hCtorLe⟩⟩
                  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
                      bne_iff_ne] at hgen
                    obtain ⟨⟨⟨hallowF, hxMem⟩, hnsNe⟩, hnzNe⟩ := hgen
                    obtain ⟨vx, hgx⟩ := hs.bound x hxMem
                    cases hasx : vx.asCtor P.known with
                    | none =>
                      right; rw [Fir.evalRhs_proj, hgx]; simp [Sem.Result.ofOption, Fir.projVal, hasx]
                    | some px =>
                      rcases px with ⟨ck', fs⟩
                      by_cases hckEq : ck' = ck
                      · subst hckEq
                        cases hfsi : fs[i]? with
                        | none =>
                          right; rw [Fir.evalRhs_proj, hgx]; simp [Sem.Result.ofOption, Fir.projVal, hasx, hfsi]
                        | some vz =>
                          have hltCtor : ctorDepth vz < ctorDepth vx := by
                            cases vx with
                            | erased => simp [Fir.Val.asCtor] at hasx
                            | ctor c0 fs0 =>
                              simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasx
                              obtain ⟨_, rfl⟩ := hasx
                              exact ctorDepth_ctor_proj_lt hfsi
                            | lit l =>
                              cases l with
                              | str _ => simp [Fir.Val.asCtor] at hasx
                              | nat n =>
                                cases n with
                                | zero =>
                                  simp only [Fir.Val.asCtor] at hasx
                                  cases hnz : P.known.natZero with
                                  | none => simp [hnz] at hasx
                                  | some kz =>
                                    simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasx
                                    exact absurd (hasx.1 ▸ hnz) hnzNe
                                | succ m =>
                                  simp only [Fir.Val.asCtor] at hasx
                                  cases hns : P.known.natSucc with
                                  | none => simp [hns] at hasx
                                  | some ks =>
                                    simp only [hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasx
                                    exact absurd (hasx.1 ▸ hns) hnsNe
                          left
                          refine ⟨vx, fs, vz, hgx, hasx, hfsi,
                            by rw [Fir.evalRhs_proj, hgx]; simp [Sem.Result.ofOption, Fir.projVal, hasx, hfsi],
                            (fun h => by cases h),
                            fun _ => ⟨by simp [hallowF, depthOf, hltCtor], Nat.le_of_lt hltCtor⟩⟩
                      · right; rw [Fir.evalRhs_proj, hgx]; simp [Sem.Result.ofOption, Fir.projVal, hasx, hckEq]
              rcases hprojCases with ⟨vx, fs, vz, hgx, hasx, hfsi, hr, hMeasStep, hNormStep⟩ | hst
              · have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                  (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                have hKill := hs.killVar_sat (z := z) (v := vz)
                let isLt := !isMeasSucc && (env.ltRoot.contains x || env.leRoot.contains x)
                have hdepLt : isLt = true → depthOf allowNatRec vz < depthOf allowNatRec v0 := by
                  intro h
                  simp only [isLt, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
                    List.contains_iff_mem] at h
                  have hstep := (hNormStep h.1).1
                  rcases h.2 with hlt | hle
                  · obtain ⟨vx', hgx', hd⟩ := hs.ltRoot x hlt
                    rw [hgx, Option.some.injEq] at hgx'; subst hgx'; omega
                  · obtain ⟨vx', hgx', hd⟩ := hs.leRoot x hle
                    rw [hgx, Option.some.injEq] at hgx'; subst hgx'; omega
                have hs' : ({ env.killVar z with
                    bound := z :: (env.killVar z).bound
                    eqPairs := ((env.killVar z).projs.filterMap fun (p : Var × Var × CtorKey × Nat) =>
                        if p.2.2.1 == ck && p.2.2.2 == i && env.isEqPair x p.2.1 then some (z, p.1) else none) ++
                        (env.killVar z).eqPairs
                    leRoot := if isLt then z :: (env.killVar z).leRoot else (env.killVar z).leRoot
                    ltRoot := if isLt then z :: (env.killVar z).ltRoot else (env.killVar z).ltRoot
                    projs := if x != z then (z, x, ck, i) :: (env.killVar z).projs else (env.killVar z).projs
                    syms := match projSym? env z x ck i with
                            | some sv => (z, sv) :: (env.killVar z).syms
                            | none => (env.killVar z).syms
                    natVars := if isMeasSucc || isProjNatVal P cert fsh x ck i then z :: (env.killVar z).natVars
                               else (env.killVar z).natVars
                    depthOffsets :=
                      if isMeasSucc then (z, 0) :: (env.killVar z).depthOffsets
                      else if isLt && !allowNatRec then (z, 0) :: (env.killVar z).depthOffsets
                      else match env.findDepthOffset? x with
                        | some d => (z, if allowNatRec then d else d - 1) :: (env.killVar z).depthOffsets
                        | none => (env.killVar z).depthOffsets
                    leMeasure := if isMeasSucc then z :: (env.killVar z).leMeasure else (env.killVar z).leMeasure
                    ltMeasure := if isMeasSucc then z :: (env.killVar z).ltMeasure else (env.killVar z).ltMeasure }).Satisfies
                    allowNatRec P cert (ρ.insert z vz) v0 measDepth :=
                  { hKill with
                    bound := fun w hw => by
                      rcases List.mem_cons.mp hw with rfl | hOld
                      · exact ⟨vz, Src.NatMap.get?_insert_self _ _ _⟩
                      · exact hKill.bound w hOld
                    eqPairs := fun pair hpair => by
                      simp only [List.mem_append] at hpair
                      rcases hpair with hNew | hOld
                      · rw [List.mem_filterMap] at hNew
                        obtain ⟨p, hpMem, hpSome⟩ := hNew
                        have hpKill : p ∈ env.projs ∧ p.1 ≠ z ∧ p.2.1 ≠ z := by
                          simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hpMem
                          exact ⟨hpMem.1, hpMem.2.1, hpMem.2.2⟩
                        split at hpSome
                        · rename_i hcond
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          simp only [Option.some.injEq] at hpSome; subst hpSome
                          obtain ⟨vp1, vpx, fs', hg1, hgx', hasx', hfs'⟩ := hs.projs p hpKill.1
                          obtain ⟨vx1, vpx1, hgx1, hgx1', hkeq⟩ := hs.isEqPair_sound hcond.2
                          rw [hgx, Option.some.injEq] at hgx1; subst hgx1
                          rw [hgx', Option.some.injEq] at hgx1'; subst hgx1'
                          obtain ⟨fs2, has2, hfor⟩ := hkeq.asCtor_eq hasx
                          rw [hasx', Option.some.injEq, Prod.mk.injEq] at has2
                          obtain ⟨_, hfsEq⟩ := has2; subst hfsEq
                          have hkeqZ : FirValKeyEq vz vp1 :=
                            forall₂_getElem?_some hfor hfsi (hcond.1.2 ▸ hfs')
                          exact ⟨vz, vp1, Src.NatMap.get?_insert_self _ _ _,
                            by rw [FirFacts.get?_insert_ne ρ vz hpKill.2.1.symm]; exact hg1, hkeqZ⟩
                        · cases hpSome
                      · exact hKill.eqPairs pair hOld
                    leRoot := fun w hw => by
                      dsimp only at hw
                      split at hw
                      · rename_i hlt
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, Nat.le_of_lt (hdepLt hlt)⟩
                        · exact hKill.leRoot w hOld
                      · exact hKill.leRoot w hw
                    ltRoot := fun w hw => by
                      dsimp only at hw
                      split at hw
                      · rename_i hlt
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, hdepLt hlt⟩
                        · exact hKill.ltRoot w hOld
                      · exact hKill.ltRoot w hw
                    projs := fun p hp => by
                      dsimp only at hp
                      split at hp
                      · rename_i hxz
                        have hne : x ≠ z := bne_iff_ne.mp hxz
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨vz, vx, fs, Src.NatMap.get?_insert_self _ _ _,
                            by rw [FirFacts.get?_insert_ne ρ vz hne.symm]; exact hgx, hasx, hfsi⟩
                        · exact hKill.projs p hOld
                      · exact hKill.projs p hp
                    syms := fun p hp => by
                      dsimp only at hp
                      cases hps : projSym? env z x ck i with
                      | none => simp only [hps] at hp; exact hKill.syms p hp
                      | some sv =>
                        simp only [hps] at hp
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, projSym?_sound hs hgx hasx hfsi hps⟩
                        · exact hKill.syms p hOld
                    natVars := fun w hw => by
                      dsimp only at hw
                      split at hw
                      · rename_i hpnat
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · simp only [Bool.or_eq_true] at hpnat
                          rcases hpnat with hmsT | hpnatT
                          · obtain ⟨n, rfl, _⟩ := hMeasStep hmsT
                            exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
                          · obtain ⟨n, hvzEq⟩ := valOk_nat_of_isProjNatVal hchk.wf hEnvOk hr hpnatT
                            rw [hvzEq]; exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
                        · exact hKill.natVars w hOld
                      · exact hKill.natVars w hw
                    depthOffsets := fun p hp => by
                      dsimp only at hp
                      split at hp
                      · rename_i hmsT
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · obtain ⟨n, rfl, _⟩ := hMeasStep hmsT
                          exact ⟨.lit (.nat n), Src.NatMap.get?_insert_self _ _ _, by simp [ctorDepth]⟩
                        · exact hKill.depthOffsets p hOld
                      · rename_i hmsNot
                        have hmsF : isMeasSucc = false := Bool.eq_false_iff.mpr hmsNot
                        split at hp
                        · rename_i hltNoNat
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hltNoNat
                          rcases List.mem_cons.mp hp with rfl | hOld
                          · have hdl := hdepLt hltNoNat.1
                            simp only [hltNoNat.2, depthOf, Bool.false_eq_true, ↓reduceIte] at hdl
                            exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                          · exact hKill.depthOffsets p hOld
                        · cases hfx : env.findDepthOffset? x with
                          | none => simp only [hfx] at hp; exact hKill.depthOffsets p hp
                          | some dx =>
                            simp only [hfx] at hp
                            rcases List.mem_cons.mp hp with rfl | hOld
                            · obtain ⟨vx', hgx', hdepx⟩ := hs.findDepthOffset?_sound hfx
                              rw [hgx, Option.some.injEq] at hgx'; subst hgx'
                              obtain ⟨hstep, hCtorLe⟩ := hNormStep hmsF
                              cases allowNatRec with
                              | true =>
                                exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, hCtorLe.trans hdepx⟩
                              | false =>
                                simp only [depthOf, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                                exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                            · exact hKill.depthOffsets p hOld
                    leMeasure := fun w hw => by
                      dsimp only at hw
                      split at hw
                      · rename_i hmsT
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · obtain ⟨n, rfl, hnLt⟩ := hMeasStep hmsT
                          exact ⟨n, Src.NatMap.get?_insert_self _ _ _, Nat.le_of_lt hnLt⟩
                        · exact hKill.leMeasure w hOld
                      · exact hKill.leMeasure w hw
                    ltMeasure := fun w hw => by
                      dsimp only at hw
                      split at hw
                      · rename_i hmsT
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · obtain ⟨n, rfl, hnLt⟩ := hMeasStep hmsT
                          exact ⟨n, Src.NatMap.get?_insert_self _ _ _, hnLt⟩
                        · exact hKill.ltMeasure w hOld
                      · exact hKill.ltMeasure w hw }
                obtain ⟨clock, hkb, hres⟩ :=
                  ih (shadowJp z jps) _ k B (ρ.insert z vz) J hrc hGainB hLeafB
                    hR hEnvOk' hkOk hs' (hJsat.insert_var z vz)
                refine ⟨clock, hkb, ?_⟩
                rcases hres with ⟨ci, ev, hkc⟩ | hst'
                · exact .inl ⟨ci, by rw [Fir.eval_bind_proj, hr]; exact ev, hkc⟩
                · exact .inr (by rw [Fir.eval_bind_proj, hr]; exact hst')
              · refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                rw [Fir.eval_bind_proj, hst]; rfl
            · have hpf : projOk = false := Bool.eq_false_iff.mpr hpok
              change (if !projOk then none else _) = some B at hrc
              simp [hpf] at hrc
          | prim op as =>
            have hSymFallback :
                (!allowNatRec && symPrimSafe P env op as && as.all (argBound env)) = true →
                checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel
                  (shadowJp z jps)
                  { env.killVar z with
                    bound := z :: (env.killVar z).bound
                    syms := match primSym? env z op as with
                      | some sv => (z, sv) :: (env.killVar z).syms
                      | none => (env.killVar z).syms } k = some B →
                ∃ clock, (allowNatRec = false → clock ≤ Kbound) ∧
                  ((∃ ci, Fir.eval P clock ρ J (.bind z (.prim op as) k) = .ok (.ctor ci []) ∧
                      ci.key = retTrue) ∨
                   Fir.eval P clock ρ J (.bind z (.prim op as) k) = .stuck) := by
              intro hcond hkrc
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨_, hsafe⟩, hasBnd⟩ := hcond
              obtain ⟨vs, hevAs, _⟩ := evalArgs_of_argBound hs hasBnd
              rcases symPrimSafe_cases hs hsafe hevAs with ⟨v, hprimOk⟩ | hprimStuck
              · have hr : Fir.evalRhs P ρ (.prim op as) = .ok v := by
                  rw [Fir.evalRhs_prim, hevAs]; exact hprimOk
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                  (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                have hKill := hs.killVar_sat (z := z) (v := v)
                have hs' : ({ env.killVar z with
                    bound := z :: (env.killVar z).bound
                    syms := match primSym? env z op as with
                      | some sv => (z, sv) :: (env.killVar z).syms
                      | none => (env.killVar z).syms }).Satisfies
                    allowNatRec P cert (ρ.insert z v) v0 measDepth :=
                  { hKill with
                    bound := fun w hw => by
                      rcases List.mem_cons.mp hw with rfl | hOld
                      · exact ⟨v, Src.NatMap.get?_insert_self _ _ _⟩
                      · exact hKill.bound w hOld
                    syms := fun p hp => by
                      dsimp only at hp
                      cases hps : primSym? env z op as with
                      | none => simp only [hps] at hp; exact hKill.syms p hp
                      | some sv =>
                        simp only [hps] at hp
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨v, Src.NatMap.get?_insert_self _ _ _,
                            primSym?_sound hs (symPrimSafe_isSymPrim hsafe) hevAs hprimOk hps⟩
                        · exact hKill.syms p hOld }
                obtain ⟨clock, hkb, hres⟩ :=
                  ih (shadowJp z jps) _ k B (ρ.insert z v) J hkrc hGainB hLeafB
                    hR hEnvOk' hkOk hs' (hJsat.insert_var z v)
                refine ⟨clock, hkb, ?_⟩
                rcases hres with ⟨ci, ev, hkc⟩ | hst
                · exact .inl ⟨ci, by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                · exact .inr (by rw [Fir.eval_bind_prim, hr]; exact hst)
              · refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                simp [Fir.eval_bind_prim, Fir.evalRhs_prim, hevAs, Sem.Result.ofOption, hprimStuck, Sem.Result.bind]
            cases as with
            | nil =>
              simp only [checkReflCodeAux] at hrc
              split at hrc
              · rename_i hcond; exact hSymFallback hcond hrc
              · cases hrc
            | cons a0 r0 =>
              cases r0 with
              | nil =>
                cases a0 with
                | lit _ | erased =>
                  simp only [checkReflCodeAux] at hrc
                  split at hrc
                  · rename_i hcond; exact hSymFallback hcond hrc
                  · cases hrc
                | var u =>
                  cases op with
                  | word w wop =>
                    cases wop with
                    | toNat =>
                      simp only [checkReflCodeAux] at hrc
                      split at hrc
                      · rename_i hcond
                        simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
                        obtain ⟨vu, hgu⟩ := hs.bound u hcond.1
                        rcases evalRhs_wordToNat_cases (P := P) (w := w) hgu with ⟨n, rfl, _, hr⟩ | hst
                        · have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                            (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                          obtain ⟨clock, hkb, hres⟩ :=
                            ih (shadowJp z jps) (bindAliasEnv env z u true) k B
                              (ρ.insert z (.lit (.nat n))) J hrc hGainB hLeafB
                              hR hEnvOk' hkOk (bindAliasEnv_sat hs hgu (fun _ => ⟨n, rfl⟩))
                              (hJsat.insert_var z (.lit (.nat n)))
                          refine ⟨clock, hkb, ?_⟩
                          rcases hres with ⟨ci, ev, hkc⟩ | hst'
                          · exact .inl ⟨ci, by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                          · exact .inr (by rw [Fir.eval_bind_prim, hr]; exact hst')
                        · refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                          rw [Fir.eval_bind_prim, hst]; rfl
                      · cases hrc
                    | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
                    | complement | neg | decEq | decLt | decLe | ofNat | convert _
                    | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
                    | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
                      simp only [checkReflCodeAux] at hrc
                      split at hrc
                      · rename_i hcond; exact hSymFallback hcond hrc
                      · cases hrc
                  | arr aop =>
                    cases aop with
                    | toList =>
                      simp only [checkReflCodeAux] at hrc
                      split at hrc
                      · rename_i hcond
                        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
                        obtain ⟨⟨hallowF, huMem⟩, hlcSome⟩ := hcond
                        cases hlc : Fir.listCtors P.ctors P.known with
                        | none => simp [hlc] at hlcSome
                        | some p =>
                          rcases p with ⟨nilC, consC⟩
                          obtain ⟨_, _, _, hconsNe, _, _⟩ := Fir.listCtors_spec hlc
                          obtain ⟨vu, hgu⟩ := hs.bound u huMem
                          cases hau : vu.asArr with
                          | none =>
                            refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                            rw [Fir.eval_bind_prim, evalRhs_arrToList_stuck hgu hau]; rfl
                          | some xs =>
                            let lv := Fir.Val.ofList nilC consC xs
                            have hr := evalRhs_arrToList_ok hgu hau hlc
                            have hprimOk : Fir.primResult P (.arr .toList) [vu] = .ok lv := by
                              rw [Fir.primResult_arr]; simp [IxCC.Src.ArrOp.eval, Fir.modelOf, hau, hlc, lv]
                            have hevAs : Fir.evalArgs ρ [.var u] = some [vu] := by
                              rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hgu]
                            have hdepLe : ctorDepth lv ≤ ctorDepth vu := ctorDepth_ofList_le_arr hconsNe hau
                            have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                              (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                            have hKill := hs.killVar_sat (z := z) (v := lv)
                            have hs' : ({ env.killVar z with
                                bound := z :: (env.killVar z).bound
                                leRoot := if env.leRoot.contains u then z :: (env.killVar z).leRoot
                                          else (env.killVar z).leRoot
                                ltRoot := if env.ltRoot.contains u then z :: (env.killVar z).ltRoot
                                          else (env.killVar z).ltRoot
                                syms := match primSym? env z (.arr .toList) [.var u] with
                                  | some sv => (z, sv) :: (env.killVar z).syms
                                  | none => (env.killVar z).syms
                                depthOffsets := match env.findDepthOffset? u with
                                  | some d => (z, d) :: (env.killVar z).depthOffsets
                                  | none => (env.killVar z).depthOffsets }).Satisfies
                                allowNatRec P cert (ρ.insert z lv) v0 measDepth :=
                              { hKill with
                                bound := fun w hw => by
                                  rcases List.mem_cons.mp hw with rfl | hOld
                                  · exact ⟨lv, Src.NatMap.get?_insert_self _ _ _⟩
                                  · exact hKill.bound w hOld
                                leRoot := fun w hw => by
                                  dsimp only at hw
                                  split at hw
                                  · rename_i hle
                                    rcases List.mem_cons.mp hw with rfl | hOld
                                    · obtain ⟨vu', hgu', hdu⟩ := hs.leRoot u (List.contains_iff_mem.mp hle)
                                      rw [hgu, Option.some.injEq] at hgu'; subst hgu'
                                      exact ⟨lv, Src.NatMap.get?_insert_self _ _ _, by
                                        simp only [hallowF, depthOf, Bool.false_eq_true, ↓reduceIte] at hdu ⊢
                                        omega⟩
                                    · exact hKill.leRoot w hOld
                                  · exact hKill.leRoot w hw
                                ltRoot := fun w hw => by
                                  dsimp only at hw
                                  split at hw
                                  · rename_i hlt
                                    rcases List.mem_cons.mp hw with rfl | hOld
                                    · obtain ⟨vu', hgu', hdu⟩ := hs.ltRoot u (List.contains_iff_mem.mp hlt)
                                      rw [hgu, Option.some.injEq] at hgu'; subst hgu'
                                      exact ⟨lv, Src.NatMap.get?_insert_self _ _ _, by
                                        simp only [hallowF, depthOf, Bool.false_eq_true, ↓reduceIte] at hdu ⊢
                                        omega⟩
                                    · exact hKill.ltRoot w hOld
                                  · exact hKill.ltRoot w hw
                                syms := fun p hp => by
                                  dsimp only at hp
                                  cases hps : primSym? env z (.arr .toList) [.var u] with
                                  | none => simp only [hps] at hp; exact hKill.syms p hp
                                  | some sv =>
                                    simp only [hps] at hp
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · exact ⟨lv, Src.NatMap.get?_insert_self _ _ _,
                                        primSym?_sound hs rfl hevAs hprimOk hps⟩
                                    · exact hKill.syms p hOld
                                depthOffsets := fun p hp => by
                                  dsimp only at hp
                                  cases hfu : env.findDepthOffset? u with
                                  | none => simp only [hfu] at hp; exact hKill.depthOffsets p hp
                                  | some d =>
                                    simp only [hfu] at hp
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · obtain ⟨vu', hgu', hdu⟩ := hs.findDepthOffset?_sound hfu
                                      rw [hgu, Option.some.injEq] at hgu'; subst hgu'
                                      exact ⟨lv, Src.NatMap.get?_insert_self _ _ _, hdepLe.trans hdu⟩
                                    · exact hKill.depthOffsets p hOld }
                            obtain ⟨clock, hkb, hres⟩ :=
                              ih (shadowJp z jps) _ k B (ρ.insert z lv) J hrc hGainB hLeafB
                                hR hEnvOk' hkOk hs' (hJsat.insert_var z lv)
                            refine ⟨clock, hkb, ?_⟩
                            rcases hres with ⟨ci, ev, hkc⟩ | hst'
                            · exact .inl ⟨ci, by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                            · exact .inr (by rw [Fir.eval_bind_prim, hr]; exact hst')
                      · cases hrc
                    | size =>
                      simp only [checkReflCodeAux] at hrc
                      split at hrc
                      · rename_i hcond
                        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
                        obtain ⟨hallowF, huMem⟩ := hcond
                        obtain ⟨vu, hgu⟩ := hs.bound u huMem
                        cases hau : vu.asArr with
                        | none =>
                          refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                          rw [Fir.eval_bind_prim, evalRhs_arrSize_stuck hgu hau]; rfl
                        | some xs =>
                          have hr := evalRhs_arrSize_ok (P := P) hgu hau
                          have hprimOk : Fir.primResult P (.arr .size) [vu] = .ok (.lit (.nat xs.length)) := by
                            rw [Fir.primResult_arr]; simp [IxCC.Src.ArrOp.eval, Fir.modelOf, hau]
                          have hevAs : Fir.evalArgs ρ [.var u] = some [vu] := by
                            rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hgu]
                          have hszLt : xs.length < ctorDepth vu := arrSize_lt_ctorDepth hau
                          have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                            (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                          have hKill := hs.killVar_sat (z := z) (v := .lit (.nat xs.length))
                          have hs' : ({ env.killVar z with
                              bound := z :: (env.killVar z).bound
                              syms := match primSym? env z (.arr .size) [.var u] with
                                | some sv => (z, sv) :: (env.killVar z).syms
                                | none => (env.killVar z).syms
                              natVars := z :: (env.killVar z).natVars
                              depthOffsets := (z, 0) :: (env.killVar z).depthOffsets
                              sizeOffsets :=
                                if env.leRoot.contains u || env.ltRoot.contains u then
                                  (z, 0) :: (env.killVar z).sizeOffsets
                                else match env.findDepthOffset? u with
                                  | some d => (z, d) :: (env.killVar z).sizeOffsets
                                  | none => (env.killVar z).sizeOffsets }).Satisfies
                              allowNatRec P cert (ρ.insert z (.lit (.nat xs.length))) v0 measDepth :=
                            { hKill with
                              bound := fun w hw => by
                                rcases List.mem_cons.mp hw with rfl | hOld
                                · exact ⟨.lit (.nat xs.length), Src.NatMap.get?_insert_self _ _ _⟩
                                · exact hKill.bound w hOld
                              syms := fun p hp => by
                                dsimp only at hp
                                cases hps : primSym? env z (.arr .size) [.var u] with
                                | none => simp only [hps] at hp; exact hKill.syms p hp
                                | some sv =>
                                  simp only [hps] at hp
                                  rcases List.mem_cons.mp hp with rfl | hOld
                                  · exact ⟨.lit (.nat xs.length), Src.NatMap.get?_insert_self _ _ _,
                                      primSym?_sound hs rfl hevAs hprimOk hps⟩
                                  · exact hKill.syms p hOld
                              natVars := fun w hw => by
                                rcases List.mem_cons.mp hw with rfl | hOld
                                · exact ⟨xs.length, Src.NatMap.get?_insert_self _ _ _⟩
                                · exact hKill.natVars w hOld
                              depthOffsets := fun p hp => by
                                rcases List.mem_cons.mp hp with rfl | hOld
                                · exact ⟨.lit (.nat xs.length), Src.NatMap.get?_insert_self _ _ _,
                                    by simp [ctorDepth]⟩
                                · exact hKill.depthOffsets p hOld
                              sizeOffsets := fun p hp => by
                                dsimp only at hp
                                split at hp
                                · rename_i hroot
                                  rcases List.mem_cons.mp hp with rfl | hOld
                                  · simp only [Bool.or_eq_true, List.contains_iff_mem] at hroot
                                    rcases hroot with hle | hlt
                                    · obtain ⟨vu', hgu', hdu⟩ := hs.leRoot u hle
                                      rw [hgu, Option.some.injEq] at hgu'; subst hgu'
                                      simp only [hallowF, depthOf, Bool.false_eq_true, ↓reduceIte] at hdu
                                      exact ⟨xs.length, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                                    · obtain ⟨vu', hgu', hdu⟩ := hs.ltRoot u hlt
                                      rw [hgu, Option.some.injEq] at hgu'; subst hgu'
                                      simp only [hallowF, depthOf, Bool.false_eq_true, ↓reduceIte] at hdu
                                      exact ⟨xs.length, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                                  · exact hKill.sizeOffsets p hOld
                                · cases hfu : env.findDepthOffset? u with
                                  | none => simp only [hfu] at hp; exact hKill.sizeOffsets p hp
                                  | some d =>
                                    simp only [hfu] at hp
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · obtain ⟨vu', hgu', hdu⟩ := hs.findDepthOffset?_sound hfu
                                      rw [hgu, Option.some.injEq] at hgu'; subst hgu'
                                      exact ⟨xs.length, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                                    · exact hKill.sizeOffsets p hOld }
                          obtain ⟨clock, hkb, hres⟩ :=
                            ih (shadowJp z jps) _ k B (ρ.insert z (.lit (.nat xs.length))) J hrc hGainB hLeafB
                              hR hEnvOk' hkOk hs' (hJsat.insert_var z (.lit (.nat xs.length)))
                          refine ⟨clock, hkb, ?_⟩
                          rcases hres with ⟨ci, ev, hkc⟩ | hst'
                          · exact .inl ⟨ci, by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                          · exact .inr (by rw [Fir.eval_bind_prim, hr]; exact hst')
                      · cases hrc
                    | empty | replicate | get | set | push | pop | append | extract | copySlice
                    | ofList | toLimbs | ofLimbs =>
                      simp only [checkReflCodeAux] at hrc
                      split at hrc
                      · rename_i hcond; exact hSymFallback hcond hrc
                      · cases hrc
                  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
                  | natLand | natLor | natXor | natShl | natShr | natPred | natBlt =>
                    simp only [checkReflCodeAux] at hrc
                    split at hrc
                    · rename_i hcond; exact hSymFallback hcond hrc
                    · cases hrc
              | cons a1 r1 =>
                cases r1 with
                | cons _ _ =>
                  simp only [checkReflCodeAux] at hrc
                  split at hrc
                  · rename_i hcond; exact hSymFallback hcond hrc
                  · cases hrc
                | nil =>
                  simp only [checkReflCodeAux] at hrc
                  by_cases hcond : ((if allowNatRec then (op == .natBeq || op == .natBle) else isReflBoolPrim op) &&
                      checkReflEqArgPair allowNatRec fsh env a0 a1) = true
                  · simp only [hcond, ↓reduceIte] at hrc
                    simp only [Bool.and_eq_true] at hcond
                    cases hbt : P.known.boolTrue with
                    | none => simp [hbt] at hrc
                    | some bt =>
                      simp only [hbt] at hrc
                      cases hci : P.ctorInfo? bt with
                      | none => simp [hci] at hrc
                      | some ci =>
                        simp only [hci, Option.isSome_some, ↓reduceIte] at hrc
                        rcases evalRhs_reflEq_argPair_cases hEnvOk hs hcond.1 hcond.2 hbt hci with hr | hst
                        · have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                            (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                          have hKill := hs.killVar_sat (z := z) (v := .ctor ci [])
                          have hs' : ({ env.killVar z with
                              bound := z :: (env.killVar z).bound
                              ctorConst := (z, bt) :: (env.killVar z).ctorConst
                              depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                              allowNatRec P cert (ρ.insert z (.ctor ci [])) v0 measDepth :=
                            { hKill with
                              bound := fun w hw => by
                                rcases List.mem_cons.mp hw with rfl | hOld
                                · exact ⟨.ctor ci [], Src.NatMap.get?_insert_self _ _ _⟩
                                · exact hKill.bound w hOld
                              ctorConst := fun p hp => by
                                rcases List.mem_cons.mp hp with rfl | hOld
                                · exact ⟨ci, Src.NatMap.get?_insert_self _ _ _, ctorInfo?_key hci⟩
                                · exact hKill.ctorConst p hOld
                              depthOffsets := fun p hp => by
                                rcases List.mem_cons.mp hp with rfl | hOld
                                · exact ⟨.ctor ci [], Src.NatMap.get?_insert_self _ _ _,
                                    by simp [ctorDepth, ctorDepthList]⟩
                                · exact hKill.depthOffsets p hOld }
                          obtain ⟨clock, hkb, hres⟩ :=
                            ih (shadowJp z jps) _ k B (ρ.insert z (.ctor ci [])) J hrc hGainB hLeafB
                              hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor ci []))
                          refine ⟨clock, hkb, ?_⟩
                          rcases hres with ⟨ci', ev, hkc⟩ | hst'
                          · exact .inl ⟨ci', by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                          · exact .inr (by rw [Fir.eval_bind_prim, hr]; exact hst')
                        · refine ⟨0, fun _ => Nat.zero_le _, .inr ?_⟩
                          rw [Fir.eval_bind_prim, hst]; rfl
                  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hrc
                    by_cases hsymCond : (!allowNatRec && symPrimSafe P env op [a0, a1] &&
                        [a0, a1].all (argBound env)) = true
                    · simp only [hsymCond, ↓reduceIte] at hrc
                      exact hSymFallback hsymCond hrc
                    · simp only [Bool.eq_false_iff.mpr hsymCond, Bool.false_eq_true, ↓reduceIte] at hrc; cases hrc
          | call g as =>
            simp only [checkReflCodeAux] at hrc
            cases hcc : checkCandCallArgsAux allowNatRec myNatMeasure cands myRank env g as with
            | some res =>
              rcases res with ⟨tc, oGain⟩
              simp only [hcc] at hrc
              cases hkRes : checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel
                  (shadowJp z jps)
                  { env.killVar z with
                    bound := z :: (env.killVar z).bound
                    ctorConst := (z, tc) :: (env.killVar z).ctorConst
                    depthOffsets := (z, 1) :: (env.killVar z).depthOffsets } k with
              | none => simp [hkRes] at hrc
              | some bRest =>
                simp only [hkRes, Option.map_some, Option.some.injEq] at hrc; subst hrc
                obtain ⟨hargsOk, hretOk⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hrhsOk
                obtain ⟨vs, kg, hkgB, hevAs, hcallRes⟩ :=
                  evalCandCallArgsAux_sound hEnvOkC hs hargsOk ihCall hcc
                    ((Nat.le_max_left _ _).trans hGainB)
                rcases hcallRes with ⟨c', hcallg, hkc'⟩ | hcallStuck
                · have hvsOk : ValsOk cert arrEnc (cert.fn g).params vs :=
                    Fir.Proof.Shape.argsSound hEnvOkC as _ vs hargsOk hevAs
                  have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                    (hretOk (.ctor c' []) (evalCall_valOk hchk hvsOk hcallg))
                  have hKill := hs.killVar_sat (z := z) (v := .ctor c' [])
                  have hs' : ({ env.killVar z with
                      bound := z :: (env.killVar z).bound
                      ctorConst := (z, tc) :: (env.killVar z).ctorConst
                      depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                      allowNatRec P cert (ρ.insert z (.ctor c' [])) v0 measDepth :=
                    { hKill with
                      bound := fun w hw => by
                        rcases List.mem_cons.mp hw with rfl | hOld
                        · exact ⟨.ctor c' [], Src.NatMap.get?_insert_self _ _ _⟩
                        · exact hKill.bound w hOld
                      ctorConst := fun p hp => by
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨c', Src.NatMap.get?_insert_self _ _ _, hkc'⟩
                        · exact hKill.ctorConst p hOld
                      depthOffsets := fun p hp => by
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨.ctor c' [], Src.NatMap.get?_insert_self _ _ _,
                            by simp [ctorDepth, ctorDepthList]⟩
                        · exact hKill.depthOffsets p hOld }
                  obtain ⟨krest, hkrB, hresK⟩ :=
                    ih (shadowJp z jps) _ k bRest (ρ.insert z (.ctor c' [])) J hkRes
                      ((Nat.le_max_right _ _).trans hGainB)
                      ((Nat.le_max_right _ _).trans hLeafB)
                      hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor c' []))
                  refine ⟨max kg krest,
                    fun hf => Nat.max_le.mpr ⟨hkgB hf, hkrB hf⟩, ?_⟩
                  rcases hresK with ⟨ci, ev, hkc⟩ | hstK
                  · refine .inl ⟨ci, ?_, hkc⟩
                    rw [Fir.eval_bindCall, hevAs]
                    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                    rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                    exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
                  · refine .inr ?_
                    rw [Fir.eval_bindCall, hevAs]
                    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                    rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                    exact FirFacts.eval_stuck_mono P hstK (Nat.le_max_right _ _)
                · refine ⟨kg, hkgB, .inr ?_⟩
                  rw [Fir.eval_bindCall, hevAs]
                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hcallStuck]; rfl
            | none =>
              simp only [hcc] at hrc
              cases as with
              | nil => simp at hrc
              | cons a0 r0 =>
                cases r0 with
                | nil =>
                  cases a0 with
                  | lit _ | erased => simp at hrc
                  | var x =>
                    cases hdec : findDecideOut? P fsh retTrue g env x with
                    | some outTrue =>
                      simp only [hdec] at hrc
                      cases hkRes : checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel
                          (shadowJp z jps)
                          { env.killVar z with
                            bound := z :: (env.killVar z).bound
                            ctorConst := (z, outTrue) :: (env.killVar z).ctorConst
                            depthOffsets := (z, 1) :: (env.killVar z).depthOffsets } k with
                      | none => simp [hkRes] at hrc
                      | some bRest =>
                        simp only [hkRes, Option.map_some, Option.some.injEq] at hrc; subst hrc
                        obtain ⟨cx, c', hgx, hcallg, hkc'⟩ := findDecideOut?_sound hEnvOk hs hdec
                        obtain ⟨hargsOk, hretOk⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hrhsOk
                        have hevA : Fir.evalArgs ρ [.var x] = some [.ctor cx []] := by
                          rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hgx]
                        have hvsOk : ValsOk cert arrEnc (cert.fn g).params [.ctor cx []] :=
                          Fir.Proof.Shape.argsSound hEnvOkC [.var x] _ [.ctor cx []] hargsOk hevA
                        have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                          (hretOk (.ctor c' []) (evalCall_valOk hchk hvsOk hcallg))
                        have hKill := hs.killVar_sat (z := z) (v := .ctor c' [])
                        have hs' : ({ env.killVar z with
                            bound := z :: (env.killVar z).bound
                            ctorConst := (z, outTrue) :: (env.killVar z).ctorConst
                            depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                            allowNatRec P cert (ρ.insert z (.ctor c' [])) v0 measDepth :=
                          { hKill with
                            bound := fun w hw => by
                              rcases List.mem_cons.mp hw with rfl | hOld
                              · exact ⟨.ctor c' [], Src.NatMap.get?_insert_self _ _ _⟩
                              · exact hKill.bound w hOld
                            ctorConst := fun p hp => by
                              rcases List.mem_cons.mp hp with rfl | hOld
                              · exact ⟨c', Src.NatMap.get?_insert_self _ _ _, hkc'⟩
                              · exact hKill.ctorConst p hOld
                            depthOffsets := fun p hp => by
                              rcases List.mem_cons.mp hp with rfl | hOld
                              · exact ⟨.ctor c' [], Src.NatMap.get?_insert_self _ _ _,
                                  by simp [ctorDepth, ctorDepthList]⟩
                              · exact hKill.depthOffsets p hOld }
                        obtain ⟨krest, hkrB, hresK⟩ :=
                          ih (shadowJp z jps) _ k bRest (ρ.insert z (.ctor c' [])) J hkRes
                            ((Nat.le_max_right _ _).trans hGainB)
                            ((Nat.le_max_right _ _).trans hLeafB)
                            hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor c' []))
                        refine ⟨max 1 krest,
                          fun hf => Nat.max_le.mpr ⟨(Nat.le_max_left _ _).trans hLeafB, hkrB hf⟩, ?_⟩
                        rcases hresK with ⟨ci, ev, hkc⟩ | hstK
                        · refine .inl ⟨ci, ?_, hkc⟩
                          rw [Fir.eval_bindCall, hevA]
                          simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                          rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                          exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
                        · refine .inr ?_
                          rw [Fir.eval_bindCall, hevA]
                          simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                          rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                          exact FirFacts.eval_stuck_mono P hstK (Nat.le_max_right _ _)
                    | none =>
                      simp only [hdec] at hrc
                      split at hrc
                      · rename_i hbx
                        have hxMem : x ∈ env.bound := List.contains_iff_mem.mp hbx
                        cases hpuStat : checkPureUnaryFunStats P cert g with
                        | none => simp [hpuStat] at hrc
                        | some bg =>
                          rcases bg with ⟨uClk, uGain⟩
                          simp only [hpuStat] at hrc
                          let zOff : Option Nat :=
                            if isNatValShape (cert.fn g).ret then some 0
                            else if isEnumShape (cert.fn g).ret then some 1
                            else (env.findDepthOffset? x).map (· + uGain)
                          obtain ⟨bRest, hkRes, hBeq⟩ := Option.map_eq_some_iff.mp hrc
                          subst hBeq
                          have hpu : checkPureUnaryFun P cert g = true := by
                            simp [checkPureUnaryFun, hpuStat]
                          obtain ⟨vx, hgx⟩ := hs.bound x hxMem
                          obtain ⟨hargsOk, hretOk⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hrhsOk
                          have hevA : Fir.evalArgs ρ [.var x] = some [vx] := by
                            rw [Fir.evalArgs_cons, Fir.evalArgs_nil]; simp [Fir.Arg.eval, hgx]
                          have hvsOk : ValsOk cert arrEnc (cert.fn g).params [vx] :=
                            Fir.Proof.Shape.argsSound hEnvOkC [.var x] _ [vx] hargsOk hevA
                          obtain ⟨kg, hkgClk, hpuRes⟩ :=
                            evalCall_pureUnary_keyEq_bounded hchk hpuStat hvsOk (FirValKeyEq.refl vx)
                          rcases hpuRes with ⟨vz, _, hvzDep, hcallg, _, _⟩ | ⟨hcallStuck, _⟩
                          · have hvzValOk : ValOk cert arrEnc (cert.fn g).ret vz :=
                              evalCall_valOk hchk hvsOk hcallg
                            have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC (hretOk vz hvzValOk)
                            have hKill := hs.killVar_sat (z := z) (v := vz)
                            have hs' : ({ env.killVar z with
                                bound := z :: (env.killVar z).bound
                                eqPairs := ((env.killVar z).pureCalls.filterMap fun (p : Var × FunId × Var) =>
                                    if p.2.1 == g && env.isEqPair x p.2.2 then some (z, p.1) else none) ++
                                    (env.killVar z).eqPairs
                                pureCalls := if x != z then (z, g, x) :: (env.killVar z).pureCalls
                                             else (env.killVar z).pureCalls
                                natVars := if isNatValShape (cert.fn g).ret then z :: (env.killVar z).natVars
                                           else (env.killVar z).natVars
                                depthOffsets := match zOff with
                                  | some d => (z, d) :: (env.killVar z).depthOffsets
                                  | none => (env.killVar z).depthOffsets }).Satisfies
                                allowNatRec P cert (ρ.insert z vz) v0 measDepth :=
                              { hKill with
                                bound := fun w hw => by
                                  rcases List.mem_cons.mp hw with rfl | hOld
                                  · exact ⟨vz, Src.NatMap.get?_insert_self _ _ _⟩
                                  · exact hKill.bound w hOld
                                eqPairs := fun pair hpair => by
                                  simp only [List.mem_append] at hpair
                                  rcases hpair with hNew | hOld
                                  · rw [List.mem_filterMap] at hNew
                                    obtain ⟨p, hpMem, hpSome⟩ := hNew
                                    have hpKill : p ∈ env.pureCalls ∧ p.1 ≠ z ∧ p.2.2 ≠ z := by
                                      simp only [ReflEnv.killVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hpMem
                                      exact ⟨hpMem.1, hpMem.2.1, hpMem.2.2⟩
                                    split at hpSome
                                    · rename_i hcond
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                      simp only [Option.some.injEq] at hpSome; subst hpSome
                                      obtain ⟨vp1, vpx, kp, hg1, hgx', hcallp, _⟩ := hs.pureCalls p hpKill.1
                                      obtain ⟨vx1, vpx1, hgx1, hgx1', hkeq⟩ := hs.isEqPair_sound hcond.2
                                      rw [hgx, Option.some.injEq] at hgx1; subst hgx1
                                      rw [hgx', Option.some.injEq] at hgx1'; subst hgx1'
                                      obtain ⟨k2, hpu2⟩ := evalCall_pureUnary_keyEq hchk hpu hvsOk hkeq
                                      rcases hpu2 with ⟨r1, r2, hc1, hc2, hrEq⟩ | ⟨hs1, _⟩
                                      · have hEq1 : vz = r1 := by
                                          have hm1 := FirFacts.evalCall_mono P hcallg (Nat.le_max_left kg k2)
                                          have hm2 := FirFacts.evalCall_mono P hc1 (Nat.le_max_right kg k2)
                                          rw [hm1] at hm2; exact Sem.Result.ok.inj hm2
                                        have hEq2 : vp1 = r2 := by
                                          have hm1 := FirFacts.evalCall_mono P (hcond.1 ▸ hcallp) (Nat.le_max_left kp k2)
                                          have hm2 := FirFacts.evalCall_mono P hc2 (Nat.le_max_right kp k2)
                                          rw [hm1] at hm2; exact Sem.Result.ok.inj hm2
                                        exact ⟨vz, vp1, Src.NatMap.get?_insert_self _ _ _,
                                          by rw [FirFacts.get?_insert_ne ρ vz hpKill.2.1.symm]; exact hg1,
                                          by rw [hEq1, hEq2]; exact hrEq⟩
                                      · exfalso
                                        have hm1 := FirFacts.evalCall_mono P hcallg (Nat.le_max_left kg k2)
                                        have hm2 := FirFacts.evalCall_stuck_mono P hs1 (Nat.le_max_right kg k2)
                                        rw [hm1] at hm2; cases hm2
                                    · cases hpSome
                                  · exact hKill.eqPairs pair hOld
                                pureCalls := fun p hp => by
                                  dsimp only at hp
                                  split at hp
                                  · rename_i hxz
                                    have hne : x ≠ z := bne_iff_ne.mp hxz
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · exact ⟨vz, vx, kg, Src.NatMap.get?_insert_self _ _ _,
                                        by rw [FirFacts.get?_insert_ne ρ vz hne.symm]; exact hgx, hcallg, hpu⟩
                                    · exact hKill.pureCalls p hOld
                                  · exact hKill.pureCalls p hp
                                natVars := fun w hw => by
                                  dsimp only at hw
                                  split at hw
                                  · rename_i hgnat
                                    rcases List.mem_cons.mp hw with rfl | hOld
                                    · obtain ⟨n, hvzEq⟩ := valOk_nat_of_isNatValShape hgnat hvzValOk
                                      rw [hvzEq]; exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
                                    · exact hKill.natVars w hOld
                                  · exact hKill.natVars w hw
                                depthOffsets := fun p hp => by
                                  dsimp only at hp
                                  cases hzo : zOff with
                                  | none => simp only [hzo] at hp; exact hKill.depthOffsets p hp
                                  | some dz =>
                                    simp only [hzo] at hp
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · dsimp only [zOff] at hzo
                                      split at hzo
                                      · rename_i hgnat
                                        simp only [Option.some.injEq] at hzo; subst hzo
                                        obtain ⟨n, hvzEq⟩ := valOk_nat_of_isNatValShape hgnat hvzValOk
                                        exact ⟨vz, Src.NatMap.get?_insert_self _ _ _,
                                          by rw [hvzEq]; simp [ctorDepth]⟩
                                      · split at hzo
                                        · rename_i hgenum
                                          simp only [Option.some.injEq] at hzo; subst hzo
                                          have h1 := valOk_enum_ctorDepth hgenum hvzValOk
                                          exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                                        · cases hfx : env.findDepthOffset? x with
                                          | none => simp [hfx] at hzo
                                          | some dx =>
                                            simp only [hfx, Option.map_some, Option.some.injEq] at hzo
                                            subst hzo
                                            obtain ⟨vx', hgx', hdepx⟩ := hs.findDepthOffset?_sound hfx
                                            rw [hgx, Option.some.injEq] at hgx'; subst hgx'
                                            exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                                    · exact hKill.depthOffsets p hOld }
                            obtain ⟨krest, hkrB, hresK⟩ :=
                              ih (shadowJp z jps) _ k bRest (ρ.insert z vz) J hkRes
                                ((Nat.le_max_right _ _).trans hGainB)
                                ((Nat.le_max_right _ _).trans hLeafB)
                                hR hEnvOk' hkOk hs' (hJsat.insert_var z vz)
                            refine ⟨max kg krest,
                              fun hf => Nat.max_le.mpr
                                ⟨hkgClk.trans ((Nat.le_max_left _ _).trans hLeafB), hkrB hf⟩, ?_⟩
                            rcases hresK with ⟨ci, ev, hkc⟩ | hstK
                            · refine .inl ⟨ci, ?_, hkc⟩
                              rw [Fir.eval_bindCall, hevA]
                              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                              rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                              exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
                            · refine .inr ?_
                              rw [Fir.eval_bindCall, hevA]
                              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                              rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                              exact FirFacts.eval_stuck_mono P hstK (Nat.le_max_right _ _)
                          · refine ⟨kg, fun _ => hkgClk.trans ((Nat.le_max_left _ _).trans hLeafB),
                              .inr ?_⟩
                            rw [Fir.eval_bindCall, hevA]
                            simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hcallStuck]; rfl
                      · cases hrc
                | cons a1 r1 =>
                  cases r1 with
                  | cons _ _ => simp at hrc
                  | nil =>
                    cases a0 with
                    | lit _ | erased => simp at hrc
                    | var x =>
                      cases a1 with
                      | lit _ | erased => simp at hrc
                      | var y =>
                        obtain ⟨hargsOk, hretOk⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hrhsOk
                        cases hfx : env.findKnownCtorConst? fsh x with
                        | none => simp [hfx] at hrc
                        | some tcx =>
                          cases hfy : env.findKnownCtorConst? fsh y with
                          | none => simp [hfx, hfy] at hrc
                          | some tcy =>
                            simp only [hfx, hfy] at hrc
                            split at hrc
                            · rename_i hcond
                              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                              obtain ⟨rfl, hand⟩ := hcond
                              cases hkRes : checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel
                                  (shadowJp z jps)
                                  { env.killVar z with
                                    bound := z :: (env.killVar z).bound
                                    ctorConst := (z, tcx) :: (env.killVar z).ctorConst
                                    depthOffsets := (z, 1) :: (env.killVar z).depthOffsets } k with
                              | none => simp [hkRes] at hrc
                              | some bRest =>
                                simp only [hkRes, Option.map_some, Option.some.injEq] at hrc
                                subst hrc
                                obtain ⟨cx, hgx, hkx⟩ := hs.findKnownCtorConst?_sound hEnvOk hfx
                                obtain ⟨cy, hgy, hky⟩ := hs.findKnownCtorConst?_sound hEnvOk hfy
                                have hevAs : Fir.evalArgs ρ [.var x, .var y] = some [.ctor cx [], .ctor cy []] := by
                                  rw [Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil]
                                  simp [Fir.Arg.eval, hgx, hgy]
                                have hvsOk : ValsOk cert arrEnc (cert.fn g).params [.ctor cx [], .ctor cy []] :=
                                  Fir.Proof.Shape.argsSound hEnvOkC [.var x, .var y] _ _ hargsOk hevAs
                                obtain ⟨c', hcallg, hkc'⟩ := evalCall_boolAnd_true hand hkx hky
                                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                                  (hretOk (.ctor c' []) (evalCall_valOk hchk hvsOk hcallg))
                                have hKill := hs.killVar_sat (z := z) (v := .ctor c' [])
                                have hs' : ({ env.killVar z with
                                    bound := z :: (env.killVar z).bound
                                    ctorConst := (z, tcx) :: (env.killVar z).ctorConst
                                    depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                                    allowNatRec P cert (ρ.insert z (.ctor c' [])) v0 measDepth :=
                                  { hKill with
                                    bound := fun w hw => by
                                      rcases List.mem_cons.mp hw with rfl | hOld
                                      · exact ⟨.ctor c' [], Src.NatMap.get?_insert_self _ _ _⟩
                                      · exact hKill.bound w hOld
                                    ctorConst := fun p hp => by
                                      rcases List.mem_cons.mp hp with rfl | hOld
                                      · exact ⟨c', Src.NatMap.get?_insert_self _ _ _, hkc'⟩
                                      · exact hKill.ctorConst p hOld
                                    depthOffsets := fun p hp => by
                                      rcases List.mem_cons.mp hp with rfl | hOld
                                      · exact ⟨.ctor c' [], Src.NatMap.get?_insert_self _ _ _,
                                          by simp [ctorDepth, ctorDepthList]⟩
                                      · exact hKill.depthOffsets p hOld }
                                obtain ⟨krest, hkrB, hresK⟩ :=
                                  ih (shadowJp z jps) _ k bRest (ρ.insert z (.ctor c' [])) J hkRes
                                    ((Nat.le_max_right _ _).trans hGainB)
                                    ((Nat.le_max_right _ _).trans hLeafB)
                                    hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor c' []))
                                refine ⟨max 1 krest,
                                  fun hf => Nat.max_le.mpr ⟨(Nat.le_max_left _ _).trans hLeafB, hkrB hf⟩, ?_⟩
                                rcases hresK with ⟨ci, ev, hkc⟩ | hstK
                                · refine .inl ⟨ci, ?_, hkc⟩
                                  rw [Fir.eval_bindCall, hevAs]
                                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                                  rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                                  exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
                                · refine .inr ?_
                                  rw [Fir.eval_bindCall, hevAs]
                                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                                  rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                                  exact FirFacts.eval_stuck_mono P hstK (Nat.le_max_right _ _)
                            · cases hrc

private theorem evalCode_refl_of_checkReflCodeAux {allowNatRec myNatMeasure : Bool}
    {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand} {myRank Δ Kbound measDepth : Nat} {fsh : FunShapes} {retTrue : CtorKey}
    {v0 : Fir.Val} (hchk : Checked P cert)
    (ihCall : ∀ (c : PtrEqCand) (pfxVals : List Fir.Val) (w₁ w₂ : Fir.Val),
      c ∈ cands →
      pfxVals.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pfxVals ++ [w₁, w₂]) →
      FirValKeyEq w₁ w₂ →
      (c.natMeasure = true → ∃ n, pfxVals = [.lit (.nat n)]) →
      ((myNatMeasure = false ∧ c.sccRank < myRank ∧ (allowNatRec = false →
          (if c.natMeasure then match pfxVals with | [m] => valDepth m | _ => 0 else ctorDepth w₁)
            ≤ ctorDepth v0 + Δ)) ∨
       (c.sccRank = myRank ∧
          if myNatMeasure then
            c.natMeasure = true ∧
              (match pfxVals with | [m] => valDepth m | _ => 0) < measDepth
          else
            c.natMeasure = false ∧ depthOf allowNatRec w₁ < depthOf allowNatRec v0)) →
      ∃ k, (allowNatRec = false → k ≤ Kbound) ∧
        ((∃ ci, Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .ok (.ctor ci []) ∧
            ci.key = c.trueCtor) ∨
         Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .stuck)) :
    ∀ (fuel : Nat) (jps : JpEnv) (env : ReflEnv) (code : Code) (B : Nat × Nat) (ρ : Env) (J : List JEntry),
      checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps env code = some B →
      B.1 ≤ Δ →
      B.2 ≤ Kbound →
      EnvOk cert arrEnc fsh ρ →
      CodeOk P cert fsh code →
      env.Satisfies allowNatRec P cert ρ v0 measDepth →
      JpEnvSat allowNatRec P cert fsh v0 measDepth ρ J jps →
      ∃ k, (allowNatRec = false → k ≤ Kbound) ∧
        ((∃ ci, Fir.eval P k ρ J code = .ok (.ctor ci []) ∧ ci.key = retTrue) ∨
         Fir.eval P k ρ J code = .stuck) :=
  fun fuel jps env code B ρ J hrc hGainB hLeafB hEnvOk hCodeOk hs hJsat =>
    evalCode_refl_of_checkReflCodeAux_refine hchk ihCall fuel jps env code B ρ J hrc hGainB
      hLeafB ShapesRefine.rfl' hEnvOk hCodeOk hs hJsat

private theorem initDepthOffsets_sat {cert : ShapeCert} {fsh : FunShapes}
    {ρ0 : Env} {pvars : List Var} {prefixLen : Nat} {pa pb : Var} {w₁ w₂ : Fir.Val}
    (hEnvOk : EnvOk cert arrEnc fsh ρ0)
    (hBound : ∀ x ∈ pvars, ∃ vx, ρ0.get? x = some vx)
    (hga : ρ0.get? pa = some w₁) (hgb : ρ0.get? pb = some w₂) (hweq : FirValKeyEq w₁ w₂) :
    ∀ p ∈ initDepthOffsets fsh pvars prefixLen pa pb,
      ∃ vx, ρ0.get? p.1 = some vx ∧ ctorDepth vx ≤ ctorDepth w₁ + p.2 := by
  intro pair hpair
  simp only [initDepthOffsets, List.mem_cons] at hpair
  rcases hpair with rfl | rfl | hPfx
  · exact ⟨w₁, hga, Nat.le_refl _⟩
  · exact ⟨w₂, hgb, by rw [← ctorDepth_eq_of_keyEq hweq]; exact Nat.le_refl _⟩
  · rw [List.mem_filterMap] at hPfx
    obtain ⟨p, hpTake, hpSome⟩ := hPfx
    have hpMem : p ∈ pvars := List.mem_of_mem_take hpTake
    obtain ⟨vp, hgp⟩ := hBound p hpMem
    have hvpOk : ValOk cert arrEnc (fsh.var p) vp := hEnvOk p vp hgp
    split at hpSome
    · rename_i hZero
      simp only [Option.some.injEq] at hpSome; subst hpSome
      simp only [Bool.or_eq_true, beq_iff_eq] at hZero
      rcases hZero with hNat | hIrr
      · obtain ⟨n, rfl⟩ := valOk_nat_of_isNatValShape hNat hvpOk
        exact ⟨.lit (.nat n), hgp, by simp [ctorDepth]⟩
      · rw [hIrr] at hvpOk; cases hvpOk
        exact ⟨.erased, hgp, by simp [ctorDepth]⟩
    · split at hpSome
      · rename_i hEnum
        simp only [Option.some.injEq] at hpSome; subst hpSome
        have h1 := valOk_enum_ctorDepth hEnum hvpOk
        exact ⟨vp, hgp, by omega⟩
      · cases hpSome

private theorem maxCandRank_foldl_ge (m : Nat) :
    ∀ (cs : List PtrEqCand), m ≤ cs.foldl (fun acc c => Nat.max acc c.sccRank) m
  | [] => Nat.le_refl _
  | c :: rest => (Nat.le_max_left m c.sccRank).trans (maxCandRank_foldl_ge _ rest)

private theorem maxCandRank_mem_le_foldl :
    ∀ {cs : List PtrEqCand} {m : Nat} {c : PtrEqCand},
      c ∈ cs → c.sccRank ≤ cs.foldl (fun acc x => Nat.max acc x.sccRank) m
  | [], _, _, h => by cases h
  | x :: rest, m, c, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact (Nat.le_max_right m c.sccRank).trans (maxCandRank_foldl_ge _ rest)
    · exact maxCandRank_mem_le_foldl htl

theorem le_maxCandRank {cands : List PtrEqCand} {c : PtrEqCand} (hmem : c ∈ cands) :
    c.sccRank ≤ maxCandRank cands :=
  maxCandRank_mem_le_foldl hmem

private theorem maxCandRank_foldl_lt :
    ∀ {cs : List PtrEqCand} {m B : Nat},
      m < B → (∀ c ∈ cs, c.sccRank < B) →
      cs.foldl (fun acc c => Nat.max acc c.sccRank) m < B
  | [], _, _, hm, _ => hm
  | c :: rest, m, B, hm, hall => by
    simp only [List.foldl_cons]
    have hc : c.sccRank < B := hall c List.mem_cons_self
    have hm' : Nat.max m c.sccRank < B := by
      simp only [Nat.max_def]
      split <;> omega
    exact maxCandRank_foldl_lt hm' (fun x hx => hall x (List.mem_cons_of_mem c hx))

theorem maxCandRank_lt_length {cands : List PtrEqCand}
    (hne : cands ≠ []) (hall : ∀ c ∈ cands, c.sccRank < cands.length) :
    maxCandRank cands < cands.length := by
  have hpos : 0 < cands.length := by
    cases cands with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  exact maxCandRank_foldl_lt hpos hall

/-- **Master Certified Reflexivity Theorem**: if `checkReflEqProgram P cert cands = true`
and `cand ∈ cands`, then calling `cand.fid` on `pfxVals ++ [v₁, v₂]` (with
`pfxVals.length = cand.prefixLen` and any `FirValKeyEq`-equivalent shape-valid pair
`v₁, v₂`) terminates with a 0-ary constructor whose key equals `cand.trueCtor`, or is `.stuck`. -/
theorem evalCall_refl_of_checkReflEq {P : Fir.Program} {cert : ShapeCert} {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgram P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k, (∃ ci, Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
        ci.key = cand.trueCtor) ∨
      Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .stuck := by
  suffices aux : ∀ (rank : Nat) (depth : Nat) (c : PtrEqCand) (pvs : List Fir.Val) (w₁ w₂ : Fir.Val),
      c.sccRank = rank → valDepth w₁ = depth → c ∈ cands →
      pvs.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pvs ++ [w₁, w₂]) → FirValKeyEq w₁ w₂ →
      ∃ k, (∃ ci, Fir.evalCall P k c.fid (pvs ++ [w₁, w₂]) = .ok (.ctor ci []) ∧
          ci.key = c.trueCtor) ∨
        Fir.evalCall P k c.fid (pvs ++ [w₁, w₂]) = .stuck by
    exact aux cand.sccRank (valDepth v₁) cand pfxVals v₁ v₂ rfl rfl hmem hpfx hvs heq
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ihDepth =>
      intro c pvs w₁ w₂ hrank hdepth hcmem hpvsLen hwvs hweq
      have hcfun : checkReflFun P cert cands c = true :=
        (List.all_eq_true.mp hrefl) c hcmem
      unfold checkReflFun at hcfun
      cases hcfAux : checkReflFunAux true P cert cands c with
      | none => simp [hcfAux] at hcfun
      | some bc =>
        unfold checkReflFunAux at hcfAux
        cases hfun : P.fun? c.fid with
        | none => simp [hfun] at hcfAux
        | some fd =>
          simp only [hfun] at hcfAux
          split at hcfAux
          · rename_i hhdr
            simp only [Bool.and_eq_true, Bool.true_or, and_true, Bool.not_true, Bool.false_and,
              Bool.or_false, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, nodupNat_iff] at hhdr
            obtain ⟨⟨⟨_, hparamsLen⟩, hpvarsNd⟩, hnoMeas⟩ := hhdr
            let pvars := fd.params.map Prod.fst
            cases hdrop : (fd.params.map Prod.fst).drop c.prefixLen with
            | nil => simp [hdrop] at hcfAux
            | cons pa r0 =>
              cases r0 with
              | nil => simp [hdrop] at hcfAux
              | cons pb r1 =>
                cases r1 with
                | cons _ _ => simp [hdrop] at hcfAux
                | nil =>
                  simp only [hdrop, hnoMeas, Bool.false_eq_true, ↓reduceIte] at hcfAux
                  obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs c.fid fd hfun
                  let allVals := pvs ++ [w₁, w₂]
                  let ρ0 : Env := Fir.bindAll .leaf pvars allVals
                  have hpvarsLen : pvars.length = c.prefixLen + 2 := by
                    simp only [pvars, List.length_map, hparamsLen]
                  have hallLen : pvars.length = allVals.length := by
                    simp only [allVals, List.length_append, List.length_cons, List.length_nil,
                      hpvarsLen, hpvsLen]
                  have hEnvOk : EnvOk cert arrEnc (cert.fn c.fid) ρ0 :=
                    Fir.Proof.Shape.envOk_bindAll pvars _ allVals .leaf
                      (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hpsOk hwvs
                  have hpvarsZip : pvars.zip allVals =
                      (pvars.take c.prefixLen).zip pvs ++ [(pa, w₁), (pb, w₂)] := by
                    have htakeLen : (pvars.take c.prefixLen).length = pvs.length := by
                      rw [List.length_take, hpvarsLen, hpvsLen]; omega
                    have hpvarsSplit : pvars = pvars.take c.prefixLen ++ [pa, pb] := by
                      have hdrop' : pvars.drop c.prefixLen = [pa, pb] := hdrop
                      rw [← hdrop', List.take_append_drop]
                    calc pvars.zip allVals
                        = (pvars.take c.prefixLen ++ [pa, pb]).zip (pvs ++ [w₁, w₂]) := by
                            rw [← hpvarsSplit]
                      _ = (pvars.take c.prefixLen).zip pvs ++ [pa, pb].zip [w₁, w₂] :=
                            List.zip_append htakeLen
                      _ = (pvars.take c.prefixLen).zip pvs ++ [(pa, w₁), (pb, w₂)] := rfl
                  have hga : ρ0.get? pa = some w₁ :=
                    bindAll_get?_mem_core hpvarsNd hallLen (by rw [hpvarsZip]; simp)
                  have hgb : ρ0.get? pb = some w₂ :=
                    bindAll_get?_mem_core hpvarsNd hallLen (by rw [hpvarsZip]; simp)
                  have hBoundInit : ∀ x ∈ pvars, ∃ vx, ρ0.get? x = some vx := fun x hx => by
                    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
                    have hiV : i < allVals.length := hallLen ▸ hi
                    have hmemZip : (pvars[i], allVals[i]) ∈ pvars.zip allVals :=
                      mem_zip_of_getElem hi hiV
                    exact ⟨allVals[i], bindAll_get?_mem_core hpvarsNd hallLen hmemZip⟩
                  have hInitSat : ({
                      bound := pvars
                      eqPairs := [(pa, pb)]
                      leRoot := [pa, pb]
                      depthOffsets := initDepthOffsets (cert.fn c.fid) pvars c.prefixLen pa pb
                      leMeasure := [] } : ReflEnv).Satisfies
                      true P cert ρ0 w₁ 0 :=
                    { bound := hBoundInit
                      eqPairs := fun p hp => by
                        simp only [List.mem_singleton] at hp; subst hp
                        exact ⟨w₁, w₂, hga, hgb, hweq⟩
                      leRoot := fun x hx => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl
                        · exact ⟨w₁, hga, Nat.le_refl _⟩
                        · exact ⟨w₂, hgb, Nat.le_of_eq (depthOf_eq_of_keyEq hweq).symm⟩
                      ltRoot := fun _ h => by cases h
                      knownCtor := fun _ h => by cases h
                      projs := fun _ h => by cases h
                      ctorConst := fun _ h => by cases h
                      pureCalls := fun _ h => by cases h
                      syms := fun _ h => by cases h
                      natVars := fun _ h => by cases h
                      depthOffsets := initDepthOffsets_sat hEnvOk hBoundInit hga hgb hweq
                      sizeOffsets := fun _ h => by cases h
                      leMeasure := fun _ h => by cases h
                      ltMeasure := fun _ h => by cases h }
                  have ihCall : ∀ (c' : PtrEqCand) (pvs' : List Fir.Val) (u₁ u₂ : Fir.Val),
                      c' ∈ cands →
                      pvs'.length = c'.prefixLen →
                      ValsOk cert arrEnc (cert.fn c'.fid).params (pvs' ++ [u₁, u₂]) →
                      FirValKeyEq u₁ u₂ →
                      (c'.natMeasure = true → ∃ n, pvs' = [.lit (.nat n)]) →
                      ((false = false ∧ c'.sccRank < c.sccRank ∧ (true = false →
                          (if c'.natMeasure then match pvs' with | [m] => valDepth m | _ => 0 else ctorDepth u₁)
                            ≤ ctorDepth w₁ + bc.1)) ∨
                       (c'.sccRank = c.sccRank ∧
                          if false then
                            c'.natMeasure = true ∧
                              (match pvs' with | [m] => valDepth m | _ => 0) < 0
                          else
                            c'.natMeasure = false ∧ depthOf true u₁ < depthOf true w₁)) →
                      ∃ k, (true = false → k ≤ bc.2) ∧
                        ((∃ ci, Fir.evalCall P k c'.fid (pvs' ++ [u₁, u₂]) = .ok (.ctor ci []) ∧
                            ci.key = c'.trueCtor) ∨
                         Fir.evalCall P k c'.fid (pvs' ++ [u₁, u₂]) = .stuck) := by
                    intro c' pvs' u₁ u₂ hc'mem hpvs' huws hueq _ hord
                    rcases hord with ⟨_, hltR, _⟩ | ⟨heqR, _, hltD⟩
                    · obtain ⟨k, hres⟩ :=
                        ihRank c'.sccRank (hrank ▸ hltR) (valDepth u₁) c' pvs' u₁ u₂ rfl rfl hc'mem hpvs' huws hueq
                      exact ⟨k, (fun h => by cases h), hres⟩
                    · simp only [depthOf, ↓reduceIte] at hltD
                      obtain ⟨k, hres⟩ :=
                        ihDepth (valDepth u₁) (hdepth ▸ hltD) c' pvs' u₁ u₂ (heqR.trans hrank) rfl hc'mem hpvs' huws hueq
                      exact ⟨k, (fun h => by cases h), hres⟩
                  obtain ⟨k, _, hres⟩ :=
                    evalCode_refl_of_checkReflCodeAux (allowNatRec := true) (myNatMeasure := false)
                      (Δ := bc.1) (Kbound := bc.2) (measDepth := 0)
                      hchk ihCall _ [] _ fd.body bc ρ0 []
                      hcfAux (Nat.le_refl _) (Nat.le_refl _) hEnvOk hbodyOk hInitSat .nil
                  have hlenCall : (pvs ++ [w₁, w₂]).length = fd.params.length := by
                    simp only [List.length_append, List.length_cons, List.length_nil,
                      hpvsLen, hparamsLen]
                  refine ⟨k + 1, ?_⟩
                  rcases hres with ⟨ci, hev, hkey⟩ | hst
                  · refine .inl ⟨ci, ?_, hkey⟩
                    rw [Fir.evalCall_of P (k + 1) hfun]
                    simp only [Fir.callFun, hlenCall, ↓reduceIte, Sem.later]
                    exact hev
                  · refine .inr ?_
                    rw [Fir.evalCall_of P (k + 1) hfun]
                    simp only [Fir.callFun, hlenCall, ↓reduceIte, Sem.later]
                    exact hst
          · cases hcfAux

/-- **Exact Rank-Indexed Clocked Certified Reflexivity Theorem**:
if `checkReflEqProgramCtorBounded P cert cands = true` and `cand ∈ cands`, then calling
`cand.fid` on `pfxVals ++ [v₁, v₂]` either terminates with `cand.trueCtor` or is `.stuck`
within Fir call depth
`measure + ((ptrStatsOf P cert cands).1 + 1) * cand.sccRank + (ptrStatsOf P cert cands).2 + 1`. -/
theorem evalCall_refl_of_checkReflEq_clocked_exact {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    (hnoMeas : cand.natMeasure = false)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k,
      k ≤ ctorDepth v₁ + ((ptrStatsOf P cert cands).1 + 1) * cand.sccRank +
          (ptrStatsOf P cert cands).2 + 1 ∧
      ((∃ ci, Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
          ci.key = cand.trueCtor) ∨
       Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .stuck) := by
  have hallSome : cands.all (fun c => (checkReflFunAux false P cert cands c).isSome) = true := hrefl
  obtain ⟨Btot, hBtot⟩ := checkAllBudget_of_all_isSome hallSome
  have hStatsEq : ptrStatsOf P cert cands = Btot := by simp [ptrStatsOf, hBtot]
  rw [hStatsEq]
  let Δ := Btot.1
  let L := Btot.2
  suffices aux : ∀ (rank : Nat) (depth : Nat) (c : PtrEqCand) (pvs : List Fir.Val) (w₁ w₂ : Fir.Val),
      c.sccRank = rank →
      (if c.natMeasure then match pvs with | [m] => valDepth m | _ => 0 else ctorDepth w₁) = depth →
      c ∈ cands →
      pvs.length = c.prefixLen →
      (c.natMeasure = true → ∃ n, pvs = [.lit (.nat n)]) →
      ValsOk cert arrEnc (cert.fn c.fid).params (pvs ++ [w₁, w₂]) → FirValKeyEq w₁ w₂ →
      ∃ k, k ≤ depth + (Δ + 1) * rank + L + 1 ∧
        ((∃ ci, Fir.evalCall P k c.fid (pvs ++ [w₁, w₂]) = .ok (.ctor ci []) ∧
            ci.key = c.trueCtor) ∨
         Fir.evalCall P k c.fid (pvs ++ [w₁, w₂]) = .stuck) by
    exact aux cand.sccRank (ctorDepth v₁) cand pfxVals v₁ v₂ rfl (by simp [hnoMeas]) hmem hpfx
      (fun h => by rw [hnoMeas] at h; cases h) hvs heq
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ihDepth =>
      intro c pvs w₁ w₂ hrank hdepth hcmem hpvsLen hmeasPfx hwvs hweq
      obtain ⟨bc, hcfAux, hbc1, hbc2⟩ := checkAllBudget_mem hBtot hcmem
      unfold checkReflFunAux at hcfAux
      cases hfun : P.fun? c.fid with
      | none => simp [hfun] at hcfAux
      | some fd =>
        simp only [hfun] at hcfAux
        split at hcfAux
        · rename_i hhdr
          simp only [Bool.and_eq_true, Bool.false_or, decide_eq_true_eq, beq_iff_eq,
            nodupNat_iff] at hhdr
          obtain ⟨⟨⟨⟨_, hparamsLen⟩, hpvarsNd⟩, _⟩, hmeasHdr⟩ := hhdr
          let pvars := fd.params.map Prod.fst
          cases hdrop : (fd.params.map Prod.fst).drop c.prefixLen with
          | nil => simp [hdrop] at hcfAux
          | cons pa r0 =>
            cases r0 with
            | nil => simp [hdrop] at hcfAux
            | cons pb r1 =>
              cases r1 with
              | cons _ _ => simp [hdrop] at hcfAux
              | nil =>
                simp only [hdrop] at hcfAux
                obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs c.fid fd hfun
                let allVals := pvs ++ [w₁, w₂]
                let ρ0 : Env := Fir.bindAll .leaf pvars allVals
                have hpvarsLen : pvars.length = c.prefixLen + 2 := by
                  simp only [pvars, List.length_map, hparamsLen]
                have hallLen : pvars.length = allVals.length := by
                  simp only [allVals, List.length_append, List.length_cons, List.length_nil,
                    hpvarsLen, hpvsLen]
                have hEnvOk : EnvOk cert arrEnc (cert.fn c.fid) ρ0 :=
                  Fir.Proof.Shape.envOk_bindAll pvars _ allVals .leaf
                    (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hpsOk hwvs
                have hpvarsZip : pvars.zip allVals =
                    (pvars.take c.prefixLen).zip pvs ++ [(pa, w₁), (pb, w₂)] := by
                  have htakeLen : (pvars.take c.prefixLen).length = pvs.length := by
                    rw [List.length_take, hpvarsLen, hpvsLen]; omega
                  have hpvarsSplit : pvars = pvars.take c.prefixLen ++ [pa, pb] := by
                    have hdrop' : pvars.drop c.prefixLen = [pa, pb] := hdrop
                    rw [← hdrop', List.take_append_drop]
                  calc pvars.zip allVals
                      = (pvars.take c.prefixLen ++ [pa, pb]).zip (pvs ++ [w₁, w₂]) := by
                          rw [← hpvarsSplit]
                    _ = (pvars.take c.prefixLen).zip pvs ++ [pa, pb].zip [w₁, w₂] :=
                          List.zip_append htakeLen
                    _ = (pvars.take c.prefixLen).zip pvs ++ [(pa, w₁), (pb, w₂)] := rfl
                have hga : ρ0.get? pa = some w₁ :=
                  bindAll_get?_mem_core hpvarsNd hallLen (by rw [hpvarsZip]; simp)
                have hgb : ρ0.get? pb = some w₂ :=
                  bindAll_get?_mem_core hpvarsNd hallLen (by rw [hpvarsZip]; simp)
                have hBoundInit : ∀ x ∈ pvars, ∃ vx, ρ0.get? x = some vx := fun x hx => by
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
                  have hiV : i < allVals.length := hallLen ▸ hi
                  have hmemZip : (pvars[i], allVals[i]) ∈ pvars.zip allVals :=
                    mem_zip_of_getElem hi hiV
                  exact ⟨allVals[i], bindAll_get?_mem_core hpvarsNd hallLen hmemZip⟩
                have hInitSat : ({
                    bound := pvars
                    eqPairs := [(pa, pb)]
                    leRoot := if c.natMeasure then [] else [pa, pb]
                    depthOffsets := if c.natMeasure then [] else initDepthOffsets (cert.fn c.fid) pvars c.prefixLen pa pb
                    leMeasure := if c.natMeasure then pvars.take 1 else [] } : ReflEnv).Satisfies
                    false P cert ρ0 w₁ depth :=
                  { bound := hBoundInit
                    eqPairs := fun p hp => by
                      simp only [List.mem_singleton] at hp; subst hp
                      exact ⟨w₁, w₂, hga, hgb, hweq⟩
                    leRoot := fun x hx => by
                      dsimp only at hx
                      cases hcm : c.natMeasure with
                      | true => simp [hcm] at hx
                      | false =>
                        simp only [hcm, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                          List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl
                        · exact ⟨w₁, hga, Nat.le_refl _⟩
                        · exact ⟨w₂, hgb, Nat.le_of_eq (depthOf_eq_of_keyEq hweq).symm⟩
                    ltRoot := fun _ h => by cases h
                    knownCtor := fun _ h => by cases h
                    projs := fun _ h => by cases h
                    ctorConst := fun _ h => by cases h
                    pureCalls := fun _ h => by cases h
                    syms := fun _ h => by cases h
                    natVars := fun _ h => by cases h
                    depthOffsets := fun p hp => by
                      dsimp only at hp
                      cases hcm : c.natMeasure with
                      | true => simp [hcm] at hp
                      | false =>
                        simp only [hcm, Bool.false_eq_true, ↓reduceIte] at hp
                        exact initDepthOffsets_sat hEnvOk hBoundInit hga hgb hweq p hp
                    sizeOffsets := fun _ h => by cases h
                    leMeasure := fun x hx => by
                      dsimp only at hx
                      cases hcm : c.natMeasure with
                      | false => simp [hcm] at hx
                      | true =>
                        simp only [hcm, ↓reduceIte] at hx
                        obtain ⟨n, hpvsEq⟩ := hmeasPfx hcm
                        subst hpvsEq
                        simp only [hcm, ↓reduceIte, valDepth] at hdepth
                        have hpfx1 : c.prefixLen = 1 := by simpa using hpvsLen.symm
                        cases hpv : pvars with
                        | nil => simp [hpv] at hpvarsLen
                        | cons p0 pr =>
                          rw [hpv] at hx
                          simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hx
                          subst x
                          have hmem0 : (p0, Fir.Val.lit (.nat n)) ∈ pvars.zip allVals := by
                            rw [hpvarsZip, hpfx1, hpv]
                            simp
                          exact ⟨n, bindAll_get?_mem_core hpvarsNd hallLen hmem0, Nat.le_of_eq hdepth⟩
                    ltMeasure := fun _ h => by cases h }
                let Kbound := depth + (Δ + 1) * rank + L
                have ihCall : ∀ (c' : PtrEqCand) (pvs' : List Fir.Val) (u₁ u₂ : Fir.Val),
                    c' ∈ cands →
                    pvs'.length = c'.prefixLen →
                    ValsOk cert arrEnc (cert.fn c'.fid).params (pvs' ++ [u₁, u₂]) →
                    FirValKeyEq u₁ u₂ →
                    (c'.natMeasure = true → ∃ n, pvs' = [.lit (.nat n)]) →
                    ((c.natMeasure = false ∧ c'.sccRank < c.sccRank ∧ (false = false →
                        (if c'.natMeasure then match pvs' with | [m] => valDepth m | _ => 0 else ctorDepth u₁)
                          ≤ ctorDepth w₁ + Δ)) ∨
                     (c'.sccRank = c.sccRank ∧
                        if c.natMeasure then
                          c'.natMeasure = true ∧
                            (match pvs' with | [m] => valDepth m | _ => 0) < depth
                        else
                          c'.natMeasure = false ∧ depthOf false u₁ < depthOf false w₁)) →
                    ∃ k, (false = false → k ≤ Kbound) ∧
                      ((∃ ci, Fir.evalCall P k c'.fid (pvs' ++ [u₁, u₂]) = .ok (.ctor ci []) ∧
                          ci.key = c'.trueCtor) ∨
                       Fir.evalCall P k c'.fid (pvs' ++ [u₁, u₂]) = .stuck) := by
                  intro c' pvs' u₁ u₂ hc'mem hpvs' huws hueq hmeas' hord
                  rcases hord with ⟨hcNoMeas, hltR, hdepU⟩ | ⟨heqR, hsameOrd⟩
                  · have hltR' : c'.sccRank < rank := hrank ▸ hltR
                    obtain ⟨k, hk, hres⟩ :=
                      ihRank c'.sccRank hltR' _
                        c' pvs' u₁ u₂ rfl rfl hc'mem hpvs' hmeas' huws hueq
                    have hdu := hdepU rfl
                    simp only [hcNoMeas, Bool.false_eq_true, ↓reduceIte] at hdepth
                    rw [hdepth] at hdu
                    have hmul : (Δ + 1) * (c'.sccRank + 1) ≤ (Δ + 1) * rank :=
                      Nat.mul_le_mul_left (Δ + 1) hltR'
                    have hmulExp : (Δ + 1) * (c'.sccRank + 1) = (Δ + 1) * c'.sccRank + (Δ + 1) :=
                      Nat.mul_succ (Δ + 1) c'.sccRank
                    exact ⟨k, fun _ => by omega, hres⟩
                  · cases hcm : c.natMeasure with
                    | true =>
                      simp only [hcm, ↓reduceIte] at hsameOrd
                      obtain ⟨hc'M, hltD'⟩ := hsameOrd
                      let d' := match pvs' with | [m] => valDepth m | _ => 0
                      obtain ⟨k, hk, hres⟩ :=
                        ihDepth d' hltD' c' pvs' u₁ u₂ (heqR.trans hrank) (by simp [hc'M, d'])
                          hc'mem hpvs' hmeas' huws hueq
                      exact ⟨k, fun _ => by omega, hres⟩
                    | false =>
                      simp only [hcm, Bool.false_eq_true, ↓reduceIte, depthOf] at hsameOrd hdepth
                      obtain ⟨hc'M, hltD⟩ := hsameOrd
                      have hltD' : ctorDepth u₁ < depth := hdepth ▸ hltD
                      obtain ⟨k, hk, hres⟩ :=
                        ihDepth (ctorDepth u₁) hltD' c' pvs' u₁ u₂ (heqR.trans hrank) (by simp [hc'M])
                          hc'mem hpvs' hmeas' huws hueq
                      exact ⟨k, fun _ => by omega, hres⟩
                have hbc2K : bc.2 ≤ Kbound := by omega
                obtain ⟨k, hkb, hres⟩ :=
                  evalCode_refl_of_checkReflCodeAux (allowNatRec := false) (myNatMeasure := c.natMeasure)
                    (Δ := Δ) (Kbound := Kbound) (measDepth := depth)
                    hchk ihCall _ [] _ fd.body bc ρ0 []
                    hcfAux hbc1 hbc2K hEnvOk hbodyOk hInitSat .nil
                have hlenCall : (pvs ++ [w₁, w₂]).length = fd.params.length := by
                  simp only [List.length_append, List.length_cons, List.length_nil,
                    hpvsLen, hparamsLen]
                refine ⟨k + 1, Nat.add_le_add_right (hkb rfl) 1, ?_⟩
                rcases hres with ⟨ci, hev, hkey⟩ | hst
                · refine .inl ⟨ci, ?_, hkey⟩
                  rw [Fir.evalCall_of P (k + 1) hfun]
                  simp only [Fir.callFun, hlenCall, ↓reduceIte, Sem.later]
                  exact hev
                · refine .inr ?_
                  rw [Fir.evalCall_of P (k + 1) hfun]
                  simp only [Fir.callFun, hlenCall, ↓reduceIte, Sem.later]
                  exact hst
        · cases hcfAux

/-- **Master Clocked Certified Reflexivity Theorem (`S3-5`)**:
if `checkReflEqProgramCtorBounded P cert cands = true` and `cand ∈ cands` (with
`cand.natMeasure = false`), then calling `cand.fid` on `pfxVals ++ [v₁, v₂]` either terminates
with `cand.trueCtor` or is `.stuck` within the statically computable linear Fir clock budget
`ptrSlopeOf P cert cands * ctorDepth v₁ + ptrSlackOf P cert cands`
(with `ptrSlopeOf = 1`, zero exponential blowup on trees/ADTs!). -/
theorem evalCall_refl_of_checkReflEq_clocked {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    (hnoMeas : cand.natMeasure = false)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k,
      k ≤ ptrSlopeOf P cert cands * ctorDepth v₁ + ptrSlackOf P cert cands ∧
      ((∃ ci, Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
          ci.key = cand.trueCtor) ∨
       Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .stuck) := by
  have hne : cands.isEmpty = false := by
    cases cands with
    | nil => cases hmem
    | cons _ _ => rfl
  obtain ⟨k, hk, hres⟩ :=
    evalCall_refl_of_checkReflEq_clocked_exact hchk hrefl hmem hnoMeas hpfx hvs heq
  have hrankLe : cand.sccRank ≤ maxCandRank cands := le_maxCandRank hmem
  have hmul : ((ptrStatsOf P cert cands).1 + 1) * cand.sccRank ≤
      ((ptrStatsOf P cert cands).1 + 1) * maxCandRank cands :=
    Nat.mul_le_mul_left _ hrankLe
  refine ⟨k, ?_, hres⟩
  simp only [ptrSlopeOf, ptrSlackOf, hne, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
  omega

/-- Strict `(cands.length + 1)` linear clock corollary: whenever `checkReflEqProgramCtorBounded`
passes with zero lower-SCC constructor-depth gain (`(ptrStatsOf P cert cands).1 = 0`) and
at most 1-level leaf calls (`(ptrStatsOf P cert cands).2 ≤ 1`), every certified candidate
satisfies the universal bound `k ≤ (cands.length + 1) * ctorDepth v₁ + (cands.length + 1)`
(and in fact `k ≤ ctorDepth v₁ + (cands.length + 1)`). -/
theorem evalCall_refl_of_checkReflEq_clocked_simple {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    (hgain : (ptrStatsOf P cert cands).1 = 0)
    (hleaf : (ptrStatsOf P cert cands).2 ≤ 1)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    (hnoMeas : cand.natMeasure = false)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k,
      k ≤ (cands.length + 1) * ctorDepth v₁ + (cands.length + 1) ∧
      ((∃ ci, Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
          ci.key = cand.trueCtor) ∨
       Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .stuck) := by
  have hne : cands ≠ [] := by intro h; subst h; cases hmem
  have hallRank : ∀ c ∈ cands, c.sccRank < cands.length := by
    intro c hc
    have hcf : checkReflFunCtorBounded P cert cands c = true :=
      (List.all_eq_true.mp hrefl) c hc
    unfold checkReflFunCtorBounded checkReflFunAux at hcf
    cases hfun : P.fun? c.fid with
    | none => simp [hfun] at hcf
    | some fd =>
      simp only [hfun] at hcf
      split at hcf
      · rename_i hhdr
        simp only [Bool.and_eq_true, Bool.false_or, decide_eq_true_eq] at hhdr
        exact hhdr.1.2
      · simp at hcf
  have hmaxLt : maxCandRank cands < cands.length := maxCandRank_lt_length hne hallRank
  have hneB : cands.isEmpty = false := by
    cases cands with
    | nil => cases hmem
    | cons _ _ => rfl
  obtain ⟨k, hk, hres⟩ :=
    evalCall_refl_of_checkReflEq_clocked hchk hrefl hmem hnoMeas hpfx hvs heq
  simp only [ptrSlopeOf, ptrSlackOf, hneB, Bool.false_eq_true, ↓reduceIte, Nat.one_mul,
    hgain, Nat.zero_add] at hk
  have hmul : ctorDepth v₁ ≤ (cands.length + 1) * ctorDepth v₁ :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ⟨k, by omega, hres⟩


/-! ## 6. Constructor Table Consistency (`FirValCtorsOk` & `evalCall_refl_exact`) -/

/-- Every non-array constructor inside a FIR value matches `F.ctorInfo?` verbatim. -/
inductive FirValCtorsOk (F : Fir.Program) : Fir.Val → Prop where
  | lit (l : IxCC.Lam.Lit) : FirValCtorsOk F (.lit l)
  | erased : FirValCtorsOk F .erased
  | ctor {ci : Fir.CtorInfo} {fs : List Fir.Val}
      (hci : ci.key = .arr ∨ F.ctorInfo? ci.key = some ci)
      (hfs : ∀ f ∈ fs, FirValCtorsOk F f) :
      FirValCtorsOk F (.ctor ci fs)

def FirEnvCtorsOk (F : Fir.Program) (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → FirValCtorsOk F v

def FirJCtorsOk (F : Fir.Program) (J : List JEntry) : Prop :=
  ∀ je ∈ J, codeCtorsTableOk F je.body = true ∧ FirEnvCtorsOk F je.env

private theorem firEnvCtorsOk_leaf (F : Fir.Program) : FirEnvCtorsOk F .leaf :=
  fun _ _ h => by simp [Src.NatMap.get?] at h

private theorem firEnvCtorsOk_insert {F : Fir.Program} {ρ : Env} {x : Var} {v : Fir.Val}
    (hρ : FirEnvCtorsOk F ρ) (hv : FirValCtorsOk F v) :
    FirEnvCtorsOk F (ρ.insert x v) := by
  intro y u hy
  by_cases hyx : y = x
  · subst hyx
    rw [Src.NatMap.get?_insert_self] at hy
    cases hy; exact hv
  · rw [FirFacts.get?_insert_ne _ _ (Ne.symm hyx)] at hy
    exact hρ y u hy

private theorem firEnvCtorsOk_bindAll {F : Fir.Program} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ : Env},
      FirEnvCtorsOk F ρ → (∀ v ∈ vs, FirValCtorsOk F v) →
      FirEnvCtorsOk F (Fir.bindAll ρ ps vs)
  | [], _, _, hρ, _ => hρ
  | _ :: _, [], _, hρ, _ => hρ
  | p :: ps, v :: vs, ρ, hρ, hvs =>
    firEnvCtorsOk_bindAll (ps := ps) (vs := vs) (ρ := ρ.insert p v)
      (firEnvCtorsOk_insert hρ (hvs v List.mem_cons_self))
      (fun u hu => hvs u (List.mem_cons_of_mem v hu))

private theorem arg_ctorsTableOk {F : Fir.Program} {ρ : Env} (hρ : FirEnvCtorsOk F ρ)
    {a : Arg} {v : Fir.Val} (ha : a.eval ρ = some v) : FirValCtorsOk F v := by
  cases a with
  | var x => exact hρ x v ha
  | lit l => simp only [Arg.eval, Option.some.injEq] at ha; subst ha; exact .lit l
  | erased => simp only [Arg.eval, Option.some.injEq] at ha; subst ha; exact .erased

private theorem args_ctorsTableOk {F : Fir.Program} {ρ : Env} (hρ : FirEnvCtorsOk F ρ) :
    ∀ {as : List Arg} {vs : List Fir.Val},
      Fir.evalArgs ρ as = some vs → ∀ v ∈ vs, FirValCtorsOk F v
  | [], _, h, v, hv => by
    simp only [Fir.evalArgs, Option.some.injEq] at h; subst h; cases hv
  | a :: as, _, h, v, hv => by
    simp only [Fir.evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v0 =>
      cases has : Fir.evalArgs ρ as with
      | none => simp [ha, has] at h
      | some vs0 =>
        simp only [ha, has, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp hv with rfl | htl
        · exact arg_ctorsTableOk hρ ha
        · exact args_ctorsTableOk hρ has v htl

private theorem ofList_ctorsTableOk {F : Fir.Program} {nilC consC : Fir.CtorInfo}
    (hN : F.ctorInfo? nilC.key = some nilC) (hC : F.ctorInfo? consC.key = some consC) :
    ∀ {xs : List Fir.Val}, (∀ x ∈ xs, FirValCtorsOk F x) →
      FirValCtorsOk F (Fir.Val.ofList nilC consC xs)
  | [], _ => .ctor (.inr hN) (fun _ h => by cases h)
  | x :: xs, hxs =>
    .ctor (.inr hC) (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hxs y List.mem_cons_self
      · exact ofList_ctorsTableOk hN hC (fun z hz => hxs z (List.mem_cons_of_mem _ hz)))

private theorem asList_ctorsTableOk {F : Fir.Program} {nilC consC : Fir.CtorInfo} :
    ∀ {v : Fir.Val} {xs : List Fir.Val},
      FirValCtorsOk F v → Fir.Val.asList nilC consC v = some xs →
      ∀ x ∈ xs, FirValCtorsOk F x
  | .ctor c [], xs, _, has => by
    simp only [Fir.Val.asList] at has
    split at has
    · simp only [Option.some.injEq] at has; subst has; intro _ h; cases h
    · cases has
  | .ctor c [hd, tl], xs, hv, has => by
    simp only [Fir.Val.asList] at has
    split at has
    · cases htl : Fir.Val.asList nilC consC tl with
      | none => simp [htl] at has
      | some rest =>
        simp only [htl, Option.map_some, Option.some.injEq] at has; subst has
        cases hv with | ctor _ hfs =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hfs x List.mem_cons_self
        · exact asList_ctorsTableOk (hfs tl (List.mem_cons_of_mem _ List.mem_cons_self)) htl x hmem
    · cases has
  | .ctor c [_], _, _, has => by simp [Fir.Val.asList] at has
  | .ctor c (_ :: _ :: _ :: _), _, _, has => by simp [Fir.Val.asList] at has
  | .lit _, _, _, has => by simp [Fir.Val.asList] at has
  | .erased, _, _, has => by simp [Fir.Val.asList] at has

private theorem mem_of_mem_dropLast {α : Type} :
    ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, x, h => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest)] at h
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_of_mem_dropLast htl)

private theorem extractList_mem {α : Type} {xs : List α} {s e : Nat} {x : α}
    (hx : x ∈ IxCC.Src.ArraySpec.extractList xs s e) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

private theorem copySliceList_mem {α : Type} {src dst : List α} {sOff dOff len : Nat} {x : α}
    (hx : x ∈ IxCC.Src.ArraySpec.copySliceList src sOff dst dOff len) :
    x ∈ src ∨ x ∈ dst := by
  unfold IxCC.Src.ArraySpec.copySliceList at hx
  simp only [List.mem_append] at hx
  rcases hx with (h1 | h2) | h3
  · exact .inr (extractList_mem h1)
  · exact .inl (extractList_mem h2)
  · exact .inr (extractList_mem h3)

private theorem asArr_ctorsTableOk {F : Fir.Program} {v : Fir.Val} {xs : List Fir.Val}
    (hv : FirValCtorsOk F v) (has : v.asArr = some xs) :
    ∀ x ∈ xs, FirValCtorsOk F x := by
  cases hv with
  | lit _ | erased => simp [Fir.Val.asArr] at has
  | ctor _ hfs =>
    simp only [Fir.Val.asArr] at has
    split at has
    · simp only [Option.some.injEq] at has; subst has; exact hfs
    · cases has

private theorem arrOp_ctorsTableOk {F : Fir.Program} {op : IxCC.Src.ArrOp}
    {vs : List Fir.Val} {r : Fir.Val}
    (hvs : ∀ v ∈ vs, FirValCtorsOk F v)
    (hev : op.eval (Fir.modelOf (Fir.listCtors F.ctors F.known)) vs = .ok r) :
    FirValCtorsOk F r := by
  cases op with
  | empty =>
    cases vs with
    | cons c rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases h : c.asNat with
        | none => simp [h] at hev
        | some _ =>
          simp only [h, Sem.Result.ok.injEq] at hev; subst hev
          exact .ctor (.inl rfl) (fun _ hm => by cases hm)
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | replicate =>
    cases vs with
    | cons n rest =>
      cases rest with
      | cons v rest2 =>
        cases rest2 with
        | nil =>
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
          cases h : n.asNat with
          | none => simp [h] at hev
          | some k =>
            simp only [h, Sem.Result.ok.injEq] at hev; subst hev
            refine .ctor (.inl rfl) (fun x hx => ?_)
            rw [(List.mem_replicate.mp hx).2]
            exact hvs v (List.mem_cons_of_mem _ List.mem_cons_self)
        | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | size =>
    cases vs with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases h : a.asArr with
        | none => simp [h] at hev
        | some xs =>
          simp only [h, Sem.Result.ok.injEq] at hev; subst hev
          exact .lit _
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | get =>
    cases vs with
    | cons a rest =>
      cases rest with
      | cons idx rest2 =>
        cases rest2 with
        | nil =>
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
          cases ha : a.asArr with
          | none => simp [ha] at hev
          | some xs =>
            cases hi : idx.asNat with
            | none => simp [ha, hi] at hev
            | some i =>
              simp only [ha, hi] at hev
              cases hg : xs[i]? with
              | none => simp [hg] at hev
              | some v =>
                simp only [hg, Sem.Result.ok.injEq] at hev; subst hev
                exact asArr_ctorsTableOk (hvs a List.mem_cons_self) ha v (List.mem_of_getElem? hg)
        | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | set =>
    cases vs with
    | cons a rest =>
      cases rest with
      | cons idx rest2 =>
        cases rest2 with
        | cons val rest3 =>
          cases rest3 with
          | nil =>
            simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
            cases ha : a.asArr with
            | none => simp [ha] at hev
            | some xs =>
              cases hi : idx.asNat with
              | none => simp [ha, hi] at hev
              | some i =>
                simp only [ha, hi] at hev
                split at hev
                · simp only [Sem.Result.ok.injEq] at hev; subst hev
                  have hxs := asArr_ctorsTableOk (hvs a List.mem_cons_self) ha
                  have hval := hvs val (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  refine .ctor (.inl rfl) (fun x hx => ?_)
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                  rw [List.getElem_set]
                  split
                  · exact hval
                  · exact hxs _ (List.getElem_mem (by simpa using hj))
                · cases hev
          | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
        | nil => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | push =>
    cases vs with
    | cons a rest =>
      cases rest with
      | cons val rest2 =>
        cases rest2 with
        | nil =>
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
          cases ha : a.asArr with
          | none => simp [ha] at hev
          | some xs =>
            simp only [ha, Sem.Result.ok.injEq] at hev; subst hev
            have hxs := asArr_ctorsTableOk (hvs a List.mem_cons_self) ha
            have hval := hvs val (List.mem_cons_of_mem _ List.mem_cons_self)
            refine .ctor (.inl rfl) (fun x hx => ?_)
            rcases List.mem_append.mp hx with h1 | h2
            · exact hxs x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hval
        | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | pop =>
    cases vs with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases ha : a.asArr with
        | none => simp [ha] at hev
        | some xs =>
          simp only [ha, Sem.Result.ok.injEq] at hev; subst hev
          have hxs := asArr_ctorsTableOk (hvs a List.mem_cons_self) ha
          exact .ctor (.inl rfl) (fun x hx => hxs x (mem_of_mem_dropLast hx))
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | append =>
    cases vs with
    | cons a rest =>
      cases rest with
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
          cases ha : a.asArr with
          | none => simp [ha] at hev
          | some xs =>
            cases hb : b.asArr with
            | none => simp [ha, hb] at hev
            | some ys =>
              simp only [ha, hb, Sem.Result.ok.injEq] at hev; subst hev
              have hxs := asArr_ctorsTableOk (hvs a List.mem_cons_self) ha
              have hys := asArr_ctorsTableOk (hvs b (List.mem_cons_of_mem _ List.mem_cons_self)) hb
              refine .ctor (.inl rfl) (fun x hx => ?_)
              rcases List.mem_append.mp hx with h1 | h2
              · exact hxs x h1
              · exact hys x h2
        | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | extract =>
    cases vs with
    | cons a rest =>
      cases rest with
      | cons s rest2 =>
        cases rest2 with
        | cons e rest3 =>
          cases rest3 with
          | nil =>
            simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
            cases ha : a.asArr with
            | none => simp [ha] at hev
            | some xs =>
              cases hs : s.asNat with
              | none => simp [ha, hs] at hev
              | some sn =>
                cases he : e.asNat with
                | none => simp [ha, hs, he] at hev
                | some en =>
                  simp only [ha, hs, he, Sem.Result.ok.injEq] at hev; subst hev
                  have hxs := asArr_ctorsTableOk (hvs a List.mem_cons_self) ha
                  exact .ctor (.inl rfl) (fun x hx => hxs x (extractList_mem hx))
          | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
        | nil => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | copySlice =>
    cases vs with
    | cons src rest1 =>
      cases rest1 with
      | cons sOff rest2 =>
        cases rest2 with
        | cons dst rest3 =>
          cases rest3 with
          | cons dOff rest4 =>
            cases rest4 with
            | cons len rest5 =>
              cases rest5 with
              | nil =>
                simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
                cases hsrc : src.asArr with
                | none => simp [hsrc] at hev
                | some xs =>
                  cases hso : sOff.asNat with
                  | none => simp [hsrc, hso] at hev
                  | some sn =>
                    cases hdst : dst.asArr with
                    | none => simp [hsrc, hso, hdst] at hev
                    | some ys =>
                      cases hdo : dOff.asNat with
                      | none => simp [hsrc, hso, hdst, hdo] at hev
                      | some dn =>
                        cases hln : len.asNat with
                        | none => simp [hsrc, hso, hdst, hdo, hln] at hev
                        | some ln =>
                          simp only [hsrc, hso, hdst, hdo, hln, Sem.Result.ok.injEq] at hev; subst hev
                          have hxs := asArr_ctorsTableOk (hvs src List.mem_cons_self) hsrc
                          have hys := asArr_ctorsTableOk
                            (hvs dst (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdst
                          refine .ctor (.inl rfl) (fun x hx => ?_)
                          rcases copySliceList_mem hx with h1 | h2
                          · exact hxs x h1
                          · exact hys x h2
              | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
            | nil => simp [IxCC.Src.ArrOp.eval] at hev
          | nil => simp [IxCC.Src.ArrOp.eval] at hev
        | nil => simp [IxCC.Src.ArrOp.eval] at hev
      | nil => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | ofList =>
    cases vs with
    | cons l rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases hlc : Fir.listCtors F.ctors F.known with
        | none => simp [hlc] at hev
        | some p =>
          rcases p with ⟨nilC, consC⟩
          simp only [hlc] at hev
          cases hl : Fir.Val.asList nilC consC l with
          | none => simp [hl] at hev
          | some xs =>
            simp only [hl, Sem.Result.ok.injEq] at hev; subst hev
            exact .ctor (.inl rfl) (asList_ctorsTableOk (hvs l List.mem_cons_self) hl)
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | toList =>
    cases vs with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases ha : a.asArr with
        | none => simp [ha] at hev
        | some xs =>
          simp only [ha, Sem.Result.ok.injEq] at hev; subst hev
          cases hlc : Fir.listCtors F.ctors F.known with
          | none => exact .erased
          | some p =>
            rcases p with ⟨nilC, consC⟩
            obtain ⟨_, _, _, _, hN, hC⟩ := Fir.listCtors_spec hlc
            exact ofList_ctorsTableOk hN hC (asArr_ctorsTableOk (hvs a List.mem_cons_self) ha)
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | toLimbs =>
    cases vs with
    | cons n rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases hn : n.asNat with
        | none => simp [hn] at hev
        | some k =>
          simp only [hn, Sem.Result.ok.injEq] at hev; subst hev
          refine .ctor (.inl rfl) (fun x hx => ?_)
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          exact .lit _
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev
  | ofLimbs =>
    cases vs with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [IxCC.Src.ArrOp.eval, Fir.modelOf] at hev
        cases ha : a.asArr with
        | none => simp [ha] at hev
        | some xs =>
          simp only [ha] at hev
          cases hl : IxCC.Src.ArrOp.limbVals Fir.Val.asNat xs with
          | none => simp [hl] at hev
          | some _ =>
            simp only [hl, Sem.Result.ok.injEq] at hev; subst hev
            exact .lit _
      | cons _ _ => simp [IxCC.Src.ArrOp.eval] at hev
    | nil => simp [IxCC.Src.ArrOp.eval] at hev

private theorem primResult_ctorsTableOk {F : Fir.Program} {p : IxCC.Lam.Prim}
    {vs : List Fir.Val} {r : Fir.Val}
    (hvs : ∀ v ∈ vs, FirValCtorsOk F v)
    (hev : Fir.primResult F p vs = .ok r) : FirValCtorsOk F r := by
  unfold Fir.primResult at hev
  split at hev
  · split at hev
    · cases hev; exact .lit _
    · rename_i b _
      unfold Fir.boolVal at hev
      cases hk : (if b then F.known.boolTrue else F.known.boolFalse) with
      | none => simp [hk, Sem.Result.ofOption] at hev
      | some k =>
        simp only [hk] at hev
        cases hci : F.ctorInfo? k with
        | none => simp [hci, Sem.Result.ofOption] at hev
        | some ci =>
          simp only [hci, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev
          subst hev
          have hkey := ctorInfo?_key hci
          exact .ctor (.inr (hkey ▸ hci)) (fun _ hm => by cases hm)
    · cases p with
      | arr op => exact arrOp_ctorsTableOk hvs hev
      | _ => simp [Fir.arrResult] at hev
  · cases p with
    | arr op => exact arrOp_ctorsTableOk hvs hev
    | _ => simp [Fir.arrResult] at hev

private theorem codeCtorsTableOk_of_fun? {F : Fir.Program}
    (hprog : programCtorsTableOk F = true) {g : FunId} {fd : Fir.Fun}
    (hg : F.fun? g = some fd) : codeCtorsTableOk F fd.body = true :=
  List.all_eq_true.mp hprog (g, fd) (Src.NatMap.mem_toList hg)

private theorem codeCtorsTableOk_evalAlts {F : Fir.Program} {clock : Nat} {ρ : Env}
    {J : List JEntry} {k : CtorKey} {alts : List Alt} {d : Option Code} {r : Fir.Val}
    (ha : altsCtorsTableOk F alts = true) (hd : optCtorsTableOk F d = true)
    (hev : Fir.evalAlts F clock ρ J k alts d = .ok r) :
    ∃ b, codeCtorsTableOk F b = true ∧ b.size < Code.altsSize alts + Code.optSize d + 2 ∧
      Fir.eval F clock ρ J b = .ok r := by
  induction alts with
  | nil =>
    rw [Fir.evalAlts_nil] at hev
    cases d with
    | none => cases hev
    | some dc =>
      refine ⟨dc, hd, ?_, hev⟩
      simp [Code.altsSize, Code.optSize]
  | cons a rest ih =>
    cases a with | mk k' b =>
    simp only [altsCtorsTableOk, Bool.and_eq_true] at ha
    rw [Fir.evalAlts_cons] at hev
    split at hev
    · refine ⟨b, ha.1, ?_, hev⟩
      simp [Code.altsSize]
      omega
    · obtain ⟨b', hb', hsz, hev'⟩ := ih ha.2 hev
      refine ⟨b', hb', ?_, hev'⟩
      simp only [Code.altsSize] at hsz ⊢
      omega

private theorem lookupJ_mem {j : JoinId} :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      Fir.lookupJ j J = some (e, rest) → e ∈ J ∧ ∀ x ∈ rest, x ∈ J
  | [], _, _, h => by simp [Fir.lookupJ] at h
  | a :: as, e, rest, h => by
    simp only [Fir.lookupJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, h2⟩ := lookupJ_mem h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

private theorem eval_ctorsTableOk_aux (F : Fir.Program) (hprog : programCtorsTableOk F = true) :
    ∀ (k : Nat) (w : Nat) (ρ : Env) (J : List JEntry) (c : Code) (r : Fir.Val),
      c.size + Fir.jweight J ≤ w →
      codeCtorsTableOk F c = true →
      FirEnvCtorsOk F ρ →
      FirJCtorsOk F J →
      Fir.eval F k ρ J c = .ok r →
      FirValCtorsOk F r := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro ρ J c r hle hc hρ hJ hev
      cases c with
      | trap => rw [Fir.eval_trap] at hev; cases hev
      | ret a =>
        rw [Fir.eval_ret] at hev
        cases ha : a.eval ρ with
        | none => simp [ha, Sem.Result.ofOption] at hev
        | some v =>
          simp only [ha, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev; subst hev
          exact arg_ctorsTableOk hρ ha
      | bind x rhs cont =>
        have hlt : cont.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
        cases rhs with
        | arg a =>
          simp only [codeCtorsTableOk] at hc
          rw [Fir.eval_bind_arg] at hev
          cases ha : a.eval ρ with
          | none => simp [ha, Fir.evalRhs, Sem.Result.ofOption, Sem.Result.bind] at hev
          | some v =>
            simp only [Fir.evalRhs, ha, Sem.Result.ofOption, Sem.Result.bind_ok] at hev
            exact ihw _ hlt _ J cont r (Nat.le_refl _) hc
              (firEnvCtorsOk_insert hρ (arg_ctorsTableOk hρ ha)) hJ hev
        | ctor ci as =>
          simp only [codeCtorsTableOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          rw [Fir.eval_bind_ctor] at hev
          simp only [Fir.evalRhs] at hev
          cases has : Fir.evalArgs ρ as with
          | none => simp [has, Sem.Result.bind] at hev
          | some vs =>
            simp only [has] at hev
            split at hev
            · simp only [Sem.Result.bind_ok] at hev
              have hv : FirValCtorsOk F (.ctor ci vs) :=
                .ctor hc.1 (args_ctorsTableOk hρ has)
              exact ihw _ hlt _ J cont r (Nat.le_refl _) hc.2 (firEnvCtorsOk_insert hρ hv) hJ hev
            · simp [Sem.Result.bind] at hev
        | proj y ck i =>
          simp only [codeCtorsTableOk] at hc
          rw [Fir.eval_bind_proj] at hev
          simp only [Fir.evalRhs] at hev
          cases hy : ρ.get? y with
          | none => simp [hy, Sem.Result.bind] at hev
          | some vy =>
            simp only [hy] at hev
            cases has : vy.asCtor F.known with
            | none => simp [has, Sem.Result.bind] at hev
            | some pair =>
              rcases pair with ⟨k', fs⟩
              simp only [has] at hev
              split at hev
              · cases hfi : fs[i]? with
                | none => simp [hfi, Sem.Result.ofOption, Sem.Result.bind] at hev
                | some fi =>
                  simp only [hfi, Sem.Result.ofOption, Sem.Result.bind_ok] at hev
                  have hfiOk : FirValCtorsOk F fi := by
                    have hvy := hρ y vy hy
                    cases vy with
                    | ctor c0 fs0 =>
                      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
                      obtain ⟨_, rfl⟩ := has
                      cases hvy with | ctor _ hfs0 => exact hfs0 fi (List.mem_of_getElem? hfi)
                    | lit l =>
                      cases l with
                      | nat n =>
                        cases n with
                        | zero =>
                          simp only [Fir.Val.asCtor] at has
                          cases hnz : F.known.natZero with
                          | none => simp [hnz] at has
                          | some kz =>
                            simp [hnz] at has
                            obtain ⟨_, rfl⟩ := has; simp at hfi
                        | succ m =>
                          simp only [Fir.Val.asCtor] at has
                          cases hns : F.known.natSucc with
                          | none => simp [hns] at has
                          | some ks =>
                            simp [hns] at has
                            obtain ⟨_, rfl⟩ := has
                            have hmem := List.mem_of_getElem? hfi
                            simp only [List.mem_singleton] at hmem; subst hmem; exact .lit _
                      | str _ => simp [Fir.Val.asCtor] at has
                    | erased => simp [Fir.Val.asCtor] at has
                  exact ihw _ hlt _ J cont r (Nat.le_refl _) hc (firEnvCtorsOk_insert hρ hfiOk) hJ hev
              · simp [Sem.Result.bind] at hev
        | prim op as =>
          simp only [codeCtorsTableOk] at hc
          rw [Fir.eval_bind_prim] at hev
          simp only [Fir.evalRhs] at hev
          cases has : Fir.evalArgs ρ as with
          | none => simp [has, Sem.Result.bind] at hev
          | some vs =>
            simp only [has] at hev
            cases hp : Fir.primResult F op vs with
            | ok v =>
              simp only [hp, Sem.Result.bind_ok] at hev
              exact ihw _ hlt _ J cont r (Nat.le_refl _) hc
                (firEnvCtorsOk_insert hρ (primResult_ctorsTableOk (args_ctorsTableOk hρ has) hp))
                hJ hev
            | trap | timeout | stuck | resource _ => simp [hp, Sem.Result.bind] at hev
        | call g as =>
          simp only [codeCtorsTableOk] at hc
          rw [Fir.eval_bindCall] at hev
          cases has : Fir.evalArgs ρ as with
          | none => simp [has, Sem.Result.ofOption, Sem.Result.bind] at hev
          | some vs =>
            simp only [has, Sem.Result.ofOption, Sem.Result.bind_ok] at hev
            cases hcall : Fir.evalCall F k g vs with
            | ok v =>
              simp only [hcall, Sem.Result.bind_ok] at hev
              rw [Fir.evalCall_eq] at hcall
              cases hg : F.fun? g with
              | none => simp [hg, Sem.Result.ofOption, Sem.Result.bind] at hcall
              | some gfd =>
                simp only [hg, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun] at hcall
                split at hcall
                · cases k with
                  | zero => simp [Sem.later] at hcall
                  | succ k' =>
                    simp only [Sem.later] at hcall
                    have hvOk := ihk k' (Nat.lt_succ_self k') (gfd.body.size + Fir.jweight [])
                      (Fir.bindAll .leaf (gfd.params.map Prod.fst) vs) [] gfd.body v (Nat.le_refl _)
                      (codeCtorsTableOk_of_fun? hprog hg)
                      (firEnvCtorsOk_bindAll (firEnvCtorsOk_leaf F) (args_ctorsTableOk hρ has))
                      (fun _ hm => by cases hm) hcall
                    exact ihw _ hlt _ J cont r (Nat.le_refl _) hc (firEnvCtorsOk_insert hρ hvOk) hJ hev
                · cases hcall
            | trap | timeout | stuck | resource _ => simp [hcall, Sem.Result.bind] at hev
      | jp j ps isRec b cont =>
        simp only [codeCtorsTableOk, Bool.and_eq_true] at hc
        rw [Fir.eval_jp] at hev
        let je : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
        have hlt : cont.size + Fir.jweight (je :: J) < w := by
          simp only [Code.size] at hle
          simp only [Fir.jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte, je]
          omega
        have hJ' : FirJCtorsOk F (je :: J) := fun e he => by
          rcases List.mem_cons.mp he with rfl | htl
          · exact ⟨hc.1, hρ⟩
          · exact hJ e htl
        exact ihw _ hlt ρ (je :: J) cont r (Nat.le_refl _) hc.2 hρ hJ' hev
      | jmp j as =>
        rw [Fir.eval_jmp] at hev
        cases hlu : Fir.lookupJ j J with
        | none => simp [hlu, Sem.Result.ofOption, Sem.Result.bind] at hev
        | some pair =>
          rcases pair with ⟨e, rest⟩
          simp only [hlu, Sem.Result.ofOption, Sem.Result.bind_ok] at hev
          cases has : Fir.evalArgs ρ as with
          | none => simp [has, Sem.Result.bind] at hev
          | some vs =>
            simp only [has, Sem.Result.bind_ok, Fir.jumpTo] at hev
            split at hev
            · obtain ⟨heMem, hrestMem⟩ := lookupJ_mem hlu
              obtain ⟨heCode, heEnv⟩ := hJ e heMem
              have hJafter : FirJCtorsOk F (e.after rest) := fun e' he' => by
                unfold JEntry.after at he'
                split at he'
                · rcases List.mem_cons.mp he' with rfl | htl
                  · exact hJ e heMem
                  · exact hJ e' (hrestMem e' htl)
                · exact hJ e' (hrestMem e' he')
              have hρ' := firEnvCtorsOk_bindAll (ps := e.params) heEnv (args_ctorsTableOk hρ has)
              cases hch : e.charged with
              | true =>
                simp only [hch, ↓reduceIte] at hev
                cases k with
                | zero => simp [Sem.later] at hev
                | succ k' =>
                  simp only [Sem.later] at hev
                  exact ihk k' (Nat.lt_succ_self k') (e.body.size + Fir.jweight (e.after rest))
                    _ _ e.body r (Nat.le_refl _) heCode hρ' hJafter hev
              | false =>
                simp only [hch, Bool.false_eq_true, ↓reduceIte] at hev
                have hjm := Fir.jump_measure hlu hch
                have hlt : e.body.size + Fir.jweight (e.after rest) < w := by
                  simp only [Code.size] at hle hjm
                  omega
                exact ihw _ hlt _ _ e.body r (Nat.le_refl _) heCode hρ' hJafter hev
            · cases hev
      | case x alts d =>
        simp only [codeCtorsTableOk, Bool.and_eq_true] at hc
        rw [Fir.eval_case] at hev
        cases hx : ρ.get? x with
        | none => simp [hx, Sem.Result.ofOption, Sem.Result.bind] at hev
        | some vx =>
          simp only [hx, Sem.Result.ofOption, Sem.Result.bind_ok] at hev
          cases has : vx.asCtor F.known with
          | none => simp [has] at hev
          | some pair =>
            rcases pair with ⟨ck, _⟩
            simp only [has] at hev
            obtain ⟨b, hbCode, hbSz, hbEv⟩ := codeCtorsTableOk_evalAlts hc.1 hc.2 hev
            have hlt : b.size + Fir.jweight J < w := by
              simp only [Code.size] at hle
              omega
            exact ihw _ hlt ρ J b r (Nat.le_refl _) hbCode hρ hJ hbEv
      | tcall g as =>
        rw [Fir.eval_tcall] at hev
        cases has : Fir.evalArgs ρ as with
        | none => simp [has, Sem.Result.ofOption, Sem.Result.bind] at hev
        | some vs =>
          simp only [has, Sem.Result.ofOption, Sem.Result.bind_ok] at hev
          rw [Fir.evalCall_eq] at hev
          cases hg : F.fun? g with
          | none => simp [hg, Sem.Result.ofOption, Sem.Result.bind] at hev
          | some gfd =>
            simp only [hg, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun] at hev
            split at hev
            · cases k with
              | zero => simp [Sem.later] at hev
              | succ k' =>
                simp only [Sem.later] at hev
                exact ihk k' (Nat.lt_succ_self k') (gfd.body.size + Fir.jweight [])
                  (Fir.bindAll .leaf (gfd.params.map Prod.fst) vs) [] gfd.body r (Nat.le_refl _)
                  (codeCtorsTableOk_of_fun? hprog hg)
                  (firEnvCtorsOk_bindAll (firEnvCtorsOk_leaf F) (args_ctorsTableOk hρ has))
                  (fun _ hm => by cases hm) hev
            · cases hev

/-- If `programCtorsTableOk F = true` and every argument satisfies `FirValCtorsOk F`,
then any value returned by `Fir.evalCall F k f args` satisfies `FirValCtorsOk F`. -/
theorem evalCall_ctorsTableOk {F : Fir.Program} (hprog : programCtorsTableOk F = true)
    {k : Nat} {f : FunId} {args : List Fir.Val} {r : Fir.Val}
    (hargs : ∀ v ∈ args, FirValCtorsOk F v)
    (hev : Fir.evalCall F k f args = .ok r) :
    FirValCtorsOk F r := by
  rw [Fir.evalCall_eq] at hev
  cases hf : F.fun? f with
  | none => simp [hf, Sem.Result.ofOption, Sem.Result.bind] at hev
  | some fd =>
    simp only [hf, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun] at hev
    split at hev
    · cases k with
      | zero => simp [Sem.later] at hev
      | succ k' =>
        simp only [Sem.later] at hev
        exact eval_ctorsTableOk_aux F hprog k' (fd.body.size + Fir.jweight [])
          (Fir.bindAll .leaf (fd.params.map Prod.fst) args) [] fd.body r (Nat.le_refl _)
          (codeCtorsTableOk_of_fun? hprog hf)
          (firEnvCtorsOk_bindAll (firEnvCtorsOk_leaf F) hargs)
          (fun _ hm => by cases hm) hev
    · cases hev

/-- **Exact Clock-Bounded Certified Reflexivity Theorem**: combines
`evalCall_refl_of_checkReflEq_clocked` with `evalCall_ctorsTableOk` so the returned
`CtorInfo` is literally `trueInfo` from `P.ctorInfo? cand.trueCtor = some trueInfo`,
or the call is `.stuck`. -/
theorem evalCall_refl_exact {P : Fir.Program} {cert : ShapeCert} {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hctors : programCtorsTableOk P = true)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    (hnoMeas : cand.natMeasure = false)
    {trueInfo : Fir.CtorInfo} (htrue : P.ctorInfo? cand.trueCtor = some trueInfo)
    (hneArr : cand.trueCtor ≠ .arr)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (hvsOk : ∀ v ∈ pfxVals ++ [v₁, v₂], FirValCtorsOk P v)
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k, k ≤ ptrSlopeOf P cert cands * ctorDepth v₁ + ptrSlackOf P cert cands ∧
      (Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor trueInfo []) ∨
       Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .stuck) := by
  obtain ⟨k, hle, hres⟩ :=
    evalCall_refl_of_checkReflEq_clocked hchk hrefl hmem hnoMeas hpfx hvs heq
  refine ⟨k, hle, ?_⟩
  rcases hres with ⟨ci, hev, hkey⟩ | hst
  · have hok := evalCall_ctorsTableOk hctors hvsOk hev
    cases hok with | ctor hci _ =>
    rcases hci with harr | htbl
    · exact absurd (hkey.symm.trans harr) hneArr
    · rw [hkey, htrue] at htbl
      cases htbl
      exact .inl hev
  · exact .inr hst

end IxCC.Cfg.Rc.PtrEq
