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

theorem get?_insert_ne {α : Type} (m : IxCC.Src.NatMap α) {k k' : Nat} (x : α) (hne : k ≠ k') :
    (m.insert k x).get? k' = m.get? k' :=
  IxCC.Src.NatMap.get?_insert_ne m x (Ne.symm hne)

@[simp] theorem sem_natBeq (a b : Nat) :
    IxCC.Lam.Prim.sem .natBeq [a, b] = some (.bool (a == b)) := rfl

@[simp] theorem sem_natBle (a b : Nat) :
    IxCC.Lam.Prim.sem .natBle [a, b] = some (.bool (decide (a ≤ b))) := rfl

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

/-- Structural constructor depth of a `Fir.Val` (counting `.ctor` layers only; `.lit _` and
`.erased` have depth `0` since `natBeq`/`natBle` compare literals in O(1) Fir steps).
Matches `BigNatWholeProof.firValCtorDepth` verbatim. -/
def ctorDepth : Fir.Val → Nat
  | .erased => 0
  | .lit _ => 0
  | .ctor _ fs => 1 + ctorDepthList fs

def ctorDepthList : List Fir.Val → Nat
  | [] => 0
  | v :: vs => Nat.max (ctorDepth v) (ctorDepthList vs)

end

theorem ctorDepth_eq_of_keyEq {v₁ v₂ : Fir.Val} (h : FirValKeyEq v₁ v₂) :
    ctorDepth v₁ = ctorDepth v₂ := by
  induction h using FirValKeyEq.rec
    (motive_2 := fun xs ys _ => ctorDepthList xs = ctorDepthList ys) with
  | erased => rfl
  | lit _ => rfl
  | ctor _ _ ih => simp [ctorDepth, ih]
  | nil => rfl
  | cons _ _ ih1 ih2 => simp [ctorDepthList, ih1, ih2]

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
      ∃ k r₁ r₂, k ≤ B.1 ∧ ctorDepth r₁ ≤ D + B.2 ∧
        Fir.eval P k ρ₁ J₁ c = .ok r₁ ∧ Fir.eval P k ρ₂ J₂ c = .ok r₂ ∧ FirValKeyEq r₁ r₂ := by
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
        refine ⟨0, v₁, v₂, Nat.le_refl _, by omega, ?_, ?_, hkeq⟩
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
          obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hkeq⟩ :=
            ih fsh ((j, ps, b, bnd, kc) :: ujps) bnd kc k D B ρ₁ ρ₂ _ _ hpu hEnvOk hkOk hbnd hkc
              (.cons hbnd hkc hEnvOk hpsOk hbodyOk hujps)
          exact ⟨clock, r₁, r₂, hclk, hdep, by rw [Fir.eval_jp]; exact ev1,
            by rw [Fir.eval_jp]; exact ev2, hkeq⟩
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
            obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hkeq⟩ :=
              ih fsh restUjps _ _ b D B (Fir.bindAll ρ₁0 ps vs₁) (Fir.bindAll ρ₂0 ps vs₂) restJ₁ restJ₂
                hpu hEnvOk' hBodyOk hbnd' hkc' hrestU
            refine ⟨clock, r₁, r₂, hclk, hdep, ?_, ?_, hkeq⟩
            · rw [Fir.eval_jmp_of P clock ρ₁ J₁ hlJ1 hev1]
              simp [Fir.jumpTo, hpsVs1.symm, Fir.JEntry.after, ev1]
            · rw [Fir.eval_jmp_of P clock ρ₂ J₂ hlJ2 hev2]
              simp [Fir.jumpTo, hpsVs2.symm, Fir.JEntry.after, ev2]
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
              obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hkeq⟩ :=
                ih fsh ujps bnd kc arm D B ρ₁ ρ₂ J₁ J₂ hpu hEnvOk
                  (codeOk_of_findAlt haltsOk hdOk hfa) hbnd hkc hujps
              refine ⟨clock, r₁, r₂, hclk, hdep, ?_, ?_, hkeq⟩
              · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                rw [evalAlts_of_findAlt hfa]; exact ev1
              · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                rw [evalAlts_of_findAlt hfa]; exact ev2
          | none =>
            simp only [hfk] at hpu
            cases hks : shapeCtorKeys? cert (fsh.var x) with
            | none => simp [hks] at hpu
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
                obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hkeq⟩ :=
                  ih fsh ujps bnd ((x, ck) :: kc) arm D bx ρ₁ ρ₂ J₁ J₂ harmCheck hEnvOk
                    (codeOk_of_findAlt haltsOk hdOk hfa) hbnd hkc' hujps
                refine ⟨clock, r₁, r₂, hclk.trans hbx1, by omega, ?_, ?_, hkeq⟩
                · rw [Fir.eval_case, hg1]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                  rw [evalAlts_of_findAlt hfa]; exact ev1
                · rw [Fir.eval_case, hg2]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                  rw [evalAlts_of_findAlt hfa]; exact ev2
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
                        obtain ⟨kh, r₁, r₂, hclkH, hdepH, evh1, evh2, hkeq⟩ :=
                          ih (cert.fn h) [] [hp] [] hfd.body D (clkH, gainH)
                            (Fir.bindAll .leaf [hp] [vx₁]) (Fir.bindAll .leaf [hp] [vx₂]) [] []
                            hstat hEnvH hhbodyOk hbndH (fun _ hm => by cases hm) .nil
                        refine ⟨kh + 1, r₁, r₂, Nat.add_le_add_right hclkH 1, hdepH, ?_, ?_, hkeq⟩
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
            obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hretEq⟩ :=
              ih fsh ujps _ _ k D B (ρ₁.insert z v₁) (ρ₂.insert z v₂) J₁ J₂ hpu hEnvOk' hkOk
                (hInsertBnd D (Nat.le_refl D) z v₁ v₂ hkeq hdv) (hInsertKc z v₁) hujps
            exact ⟨clock, r₁, r₂, hclk, hdep,
              by rw [Fir.eval_bind_arg, hr1]; exact ev1,
              by rw [Fir.eval_bind_arg, hr2]; exact ev2, hretEq⟩
          · cases hpu
        | ctor ci as =>
          simp only [checkPureUnaryStats] at hpu
          split at hpu
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨har, hasBnd⟩ := hcond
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
              have hCtorDep : ctorDepth (.ctor ci vs₁) ≤ D + 1 := by
                have hdl := ctorDepthList_le_of_forall hds
                simp only [ctorDepth]; omega
              obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hretEq⟩ :=
                ih fsh ujps _ _ k (D + 1) (clkK, gainK)
                  (ρ₁.insert z (.ctor ci vs₁)) (ρ₂.insert z (.ctor ci vs₂)) J₁ J₂
                  hkstat hEnvOk' hkOk
                  (hInsertBnd (D + 1) (Nat.le_succ D) z _ _ (.ctor rfl hfor) hCtorDep)
                  hkc' (hujps.weaken_D (Nat.le_succ D))
              exact ⟨clock, r₁, r₂, hclk, by omega,
                by rw [Fir.eval_bind_ctor, hr1]; exact ev1,
                by rw [Fir.eval_bind_ctor, hr2]; exact ev2, hretEq⟩
          · cases hpu
        | proj x ck i =>
          simp only [checkPureUnaryStats] at hpu
          split at hpu
          · rename_i hpb
            have hBound1 : ∀ y ∈ bnd, ∃ vy, ρ₁.get? y = some vy := fun y hy => by
              obtain ⟨v₁, _, g1, _, _, _⟩ := hbnd y hy; exact ⟨v₁, g1⟩
            obtain ⟨vx₁, fs₁, vz₁, hg1, has1, hfs1, hr1⟩ :=
              projInBoundsCore_eval hchk.wf hEnvOk hBound1 hkc hpb
            have hxIn : x ∈ bnd := by
              unfold projInBoundsCore projInBoundsCoreAux at hpb
              cases hbx : bnd.contains x with
              | false => simp only [hbx, Bool.not_false, ↓reduceIte] at hpb; cases hpb
              | true => exact List.contains_iff_mem.mp hbx
            obtain ⟨vx₁', vx₂, hg1', hg2, hxEq, hdvx⟩ := hbnd x hxIn
            rw [hg1, Option.some.injEq] at hg1'; subst hg1'
            obtain ⟨fs₂, has2, hfor⟩ := hxEq.asCtor_eq has1
            have hi1 : i < fs₁.length := by
              cases hlt : decide (i < fs₁.length) with
              | true => exact decide_eq_true_eq.mp hlt
              | false =>
                have hge : fs₁.length ≤ i := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hlt)
                rw [List.getElem?_eq_none hge] at hfs1; cases hfs1
            have hi2 : i < fs₂.length := hfor.length_eq ▸ hi1
            have hfs2 : fs₂[i]? = some fs₂[i] := List.getElem?_eq_getElem hi2
            have hvzEq : FirValKeyEq vz₁ fs₂[i] := forall₂_getElem?_some hfor hfs1 hfs2
            have hr2 : Fir.evalRhs P ρ₂ (.proj x ck i) = .ok fs₂[i] := by
              rw [Fir.evalRhs_proj, hg2]
              simp [Sem.Result.ofOption, Fir.projVal, has2, hfs2]
            have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
              (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
            have hdvz : ctorDepth vz₁ ≤ D := (ctorDepth_proj_le has1 hfs1).trans hdvx
            obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hretEq⟩ :=
              ih fsh ujps _ _ k D B (ρ₁.insert z vz₁) (ρ₂.insert z fs₂[i]) J₁ J₂ hpu hEnvOk' hkOk
                (hInsertBnd D (Nat.le_refl D) z vz₁ fs₂[i] hvzEq hdvz) (hInsertKc z vz₁) hujps
            exact ⟨clock, r₁, r₂, hclk, hdep,
              by rw [Fir.eval_bind_proj, hr1]; exact ev1,
              by rw [Fir.eval_bind_proj, hr2]; exact ev2, hretEq⟩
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
                    · rename_i hcond
                      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
                      obtain ⟨huMem, hwu⟩ := hcond
                      obtain ⟨vu₁, vu₂, hg1, hg2, huEq, _⟩ := hbnd u huMem
                      obtain ⟨n, rfl, hlt⟩ := valOk_wordBound hwu (hEnvOk u vu₁ hg1)
                      cases huEq
                      have hr1 := evalRhs_wordToNat (P := P) hg1 hlt
                      have hr2 := evalRhs_wordToNat (P := P) hg2 hlt
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk
                        (Fir.Proof.Shape.rhsSound hchk.wf hEnvOk hrhsOk hr1)
                      obtain ⟨clock, r₁, r₂, hclk, hdep, ev1, ev2, hretEq⟩ :=
                        ih fsh ujps _ _ k D B (ρ₁.insert z (.lit (.nat n))) (ρ₂.insert z (.lit (.nat n)))
                          J₁ J₂ hpu hEnvOk' hkOk
                          (hInsertBnd D (Nat.le_refl D) z _ _ (.lit (.nat n)) (Nat.zero_le _))
                          (hInsertKc z _) hujps
                      exact ⟨clock, r₁, r₂, hclk, hdep,
                        by rw [Fir.eval_bind_prim, hr1]; exact ev1,
                        by rw [Fir.eval_bind_prim, hr2]; exact ev2, hretEq⟩
                    · cases hpu
            | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
            | complement | neg | decEq | decLt | decLe | ofNat | convert _
            | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
            | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
              simp [checkPureUnaryStats] at hpu
          | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
          | natLand | natLor | natXor | natShl | natShr | natPred | natBlt | arr _ =>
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
                            obtain ⟨kh, v₁, v₂, hclkH, hdepH, evh1, evh2, hvEq⟩ :=
                              ih (cert.fn h) [] [hp] [] hfd.body D (clkH, gainH)
                                (Fir.bindAll .leaf [hp] [vx₁]) (Fir.bindAll .leaf [hp] [vx₂]) [] []
                                hstatH hEnvH hhbodyOk hbndH (fun _ hm => by cases hm) .nil
                            have hcall1 : Fir.evalCall P (kh + 1) h [vx₁] = .ok v₁ := by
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
                            obtain ⟨krest, r₁, r₂, hclkK, hdepK, ev1, ev2, hretEq⟩ :=
                              ih fsh ujps _ _ k (D + gainH) (clkK, gainK)
                                (ρ₁.insert z v₁) (ρ₂.insert z v₂) J₁ J₂ hstatK hEnvOk'
                                hkOk (hInsertBnd (D + gainH) (Nat.le_add_right D gainH) z v₁ v₂ hvEq hdepH)
                                (hInsertKc z v₁) (hujps.weaken_D (Nat.le_add_right D gainH))
                            refine ⟨max (kh + 1) krest, r₁, r₂, ?_, by omega, ?_, ?_, hretEq⟩
                            · exact Nat.max_le.mpr ⟨(Nat.add_le_add_right hclkH 1).trans (Nat.le_max_left _ _),
                                hclkK.trans (Nat.le_max_right _ _)⟩
                            · rw [Fir.eval_bindCall, hevA1]
                              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                              rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left _ _)]
                              exact FirFacts.eval_mono P ev1 (Nat.le_max_right _ _)
                            · rw [Fir.eval_bindCall, hevA2]
                              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                              rw [FirFacts.evalCall_mono P hcall2 (Nat.le_max_left _ _)]
                              exact FirFacts.eval_mono P ev2 (Nat.le_max_right _ _)
                · cases hpu

theorem evalCall_pureUnary_keyEq_bounded {P : Fir.Program} {cert : ShapeCert} {g : FunId}
    {uClk uGain : Nat}
    (hchk : Checked P cert)
    (hpu : checkPureUnaryFunStats P cert g = some (uClk, uGain))
    {v₁ v₂ : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params [v₁])
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k r₁ r₂, k ≤ uClk ∧ ctorDepth r₁ ≤ ctorDepth v₁ + uGain ∧
      Fir.evalCall P k g [v₁] = .ok r₁ ∧
      Fir.evalCall P k g [v₂] = .ok r₂ ∧ FirValKeyEq r₁ r₂ := by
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
          obtain ⟨k, r₁, r₂, hclk, hdep, ev1, ev2, hkeq⟩ :=
            evalCode_pureUnaryStats_keyEq hchk _ (cert.fn g) [] [p] [] fd.body (ctorDepth v₁) (clk, gain)
              (Fir.bindAll .leaf [p] [v₁]) (Fir.bindAll .leaf [p] [v₂]) [] []
              hstat hEnvOk hbodyOk hbnd (fun _ hm => by cases hm) .nil
          refine ⟨k + 1, r₁, r₂, Nat.add_le_add_right hclk 1, hdep, ?_, ?_, hkeq⟩
          · rw [Fir.evalCall_of P (k + 1) hfun]
            simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
              List.map_cons, List.map_nil]
            exact ev1
          · rw [Fir.evalCall_of P (k + 1) hfun]
            simp only [Fir.callFun, hps, List.length_singleton, ↓reduceIte, Sem.later,
              List.map_cons, List.map_nil]
            exact ev2

theorem evalCall_pureUnary_keyEq {P : Fir.Program} {cert : ShapeCert} {g : FunId}
    (hchk : Checked P cert)
    (hpu : checkPureUnaryFun P cert g = true)
    {v₁ v₂ : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params [v₁])
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k r₁ r₂, Fir.evalCall P k g [v₁] = .ok r₁ ∧
      Fir.evalCall P k g [v₂] = .ok r₂ ∧ FirValKeyEq r₁ r₂ := by
  unfold checkPureUnaryFun at hpu
  cases hstat : checkPureUnaryFunStats P cert g with
  | none => simp [hstat] at hpu
  | some bg =>
    rcases bg with ⟨uClk, uGain⟩
    obtain ⟨k, r₁, r₂, _, _, h1, h2, h3⟩ := evalCall_pureUnary_keyEq_bounded hchk hstat hvs heq
    exact ⟨k, r₁, r₂, h1, h2, h3⟩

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
  | .var _, .lit _, _, _, heq, _, _ | .var _, .erased, _, _, heq, _, _
  | .var _, .proj _ _ _, _, _, heq, _, _ | .var _, .ctor _ _, _, _, heq, _, _
  | .lit _, .var _, _, _, heq, _, _ | .lit _, .erased, _, _, heq, _, _
  | .lit _, .proj _ _ _, _, _, heq, _, _ | .lit _, .ctor _ _, _, _, heq, _, _
  | .erased, .var _, _, _, heq, _, _ | .erased, .lit _, _, _, heq, _, _
  | .erased, .proj _ _ _, _, _, heq, _, _ | .erased, .ctor _ _, _, _, heq, _, _
  | .proj _ _ _, .var _, _, _, heq, _, _ | .proj _ _ _, .lit _, _, _, heq, _, _
  | .proj _ _ _, .erased, _, _, heq, _, _ | .proj _ _ _, .ctor _ _, _, _, heq, _, _
  | .ctor _ _, .var _, _, _, heq, _, _ | .ctor _ _, .lit _, _, _, heq, _, _
  | .ctor _ _, .erased, _, _, heq, _, _ | .ctor _ _, .proj _ _ _, _, _, heq, _, _ => by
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
depth parameterization `allowNatRec` (`valDepth` when `true`, `ctorDepth` when `false`). -/
structure ReflEnv.Satisfies (allowNatRec : Bool) (P : Fir.Program) (cert : ShapeCert) (ρ : Env)
    (v0 : Fir.Val) (env : ReflEnv) : Prop where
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
    (v0 : Fir.Val) : Env → List JEntry → JpEnv → Prop where
  | nil {ρ : Env} : JpEnvSat allowNatRec P cert fsh v0 ρ [] []
  | cons {ρ : Env} {j : JoinId} {ps : List Var} {b : Code} {env0 : ReflEnv}
      {shadowed : List Var} {ρ0 : Env} {J : List JEntry} {jps : JpEnv} {fse : FunShapes}
      (henv0 : env0.Satisfies allowNatRec P cert ρ0 v0)
      (hR0 : ShapesRefine cert fse fsh)
      (hEnvOk0 : EnvOk cert arrEnc fse ρ0)
      (hParamsOk : ParamsOk fse ps (fse.join j))
      (hBodyOk : CodeOk P cert fse b)
      (hAgree : ∀ x ∈ env0.bound, x ∉ shadowed → ρ.get? x = ρ0.get? x)
      (hrestCur : JpEnvSat allowNatRec P cert fsh v0 ρ J jps)
      (hrest0 : JpEnvSat allowNatRec P cert fsh v0 ρ0 J jps) :
      JpEnvSat allowNatRec P cert fsh v0 ρ
        ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false } :: J)
        ((j, ps, b, env0, shadowed) :: jps)

private theorem JpEnvSat.weaken_shadow {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val} (z : Var) :
    ∀ {ρ : Env} {J : List JEntry} {jps : JpEnv},
      JpEnvSat allowNatRec P cert fsh v0 ρ J jps →
      JpEnvSat allowNatRec P cert fsh v0 ρ J (shadowJp z jps)
  | _, _, _, .nil => .nil
  | _, _, _, .cons henv0 hR0 hEnvOk0 hParamsOk hBodyOk hAgree hrestCur hrest0 =>
    .cons henv0 hR0 hEnvOk0 hParamsOk hBodyOk
      (fun x hx hnot => hAgree x hx (fun hm => hnot (List.mem_cons_of_mem z hm)))
      (weaken_shadow z hrestCur) (weaken_shadow z hrest0)

private theorem JpEnvSat.insert_var {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val} (z : Var) (v : Fir.Val) :
    ∀ {ρ : Env} {J : List JEntry} {jps : JpEnv},
      JpEnvSat allowNatRec P cert fsh v0 ρ J jps →
      JpEnvSat allowNatRec P cert fsh v0 (ρ.insert z v) J (shadowJp z jps)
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
    {fsh : FunShapes} {v0 : Fir.Val} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ : Env} {J : List JEntry} {jps : JpEnv},
      ps.length = vs.length →
      JpEnvSat allowNatRec P cert fsh v0 ρ J jps →
      JpEnvSat allowNatRec P cert fsh v0 (Fir.bindAll ρ ps vs) J (shadowJpList ps jps)
  | [], [], _, _, _, _, hs => hs
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, _, _, _, hlen, hs => by
    simp only [Fir.bindAll, shadowJpList, List.foldl_cons]
    exact bindAll_vars (by simp at hlen; exact hlen) (hs.insert_var p v)

private theorem lookupJpEnv_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {v0 : Fir.Val}
    {j : JoinId} {ps : List Var} {b : Code} {env0 : ReflEnv} {sh : List Var} {restJps : JpEnv} :
    ∀ {ρ : Env} {J : List JEntry} {jps : JpEnv},
      JpEnvSat allowNatRec P cert fsh v0 ρ J jps →
      lookupJpEnv j jps = some ((ps, b, env0, sh), restJps) →
      ∃ ρ0 restJ fse,
        lookupJ j J = some ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false }, restJ) ∧
        env0.Satisfies allowNatRec P cert ρ0 v0 ∧
        ShapesRefine cert fse fsh ∧
        EnvOk cert arrEnc fse ρ0 ∧
        ParamsOk fse ps (fse.join j) ∧
        CodeOk P cert fse b ∧
        (∀ x ∈ env0.bound, x ∉ sh → ρ.get? x = ρ0.get? x) ∧
        JpEnvSat allowNatRec P cert fsh v0 ρ0 restJ restJps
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
    {ρ : Env} {v0 v : Fir.Val} {env : ReflEnv} {z : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0) :
    (env.killVar z).Satisfies allowNatRec P cert (ρ.insert z v) v0 where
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

private theorem ReflEnv.Satisfies.findDepthOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x : Var} {d : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0) (hf : env.findDepthOffset? x = some d) :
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

private theorem ReflEnv.Satisfies.argDepthOffset?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 v : Fir.Val} {env : ReflEnv} {a : Arg} {d : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
    {cert : ShapeCert} {ρ : Env} {v0 vx vy : Fir.Val} {env : ReflEnv} {x y : Var} {δ : Nat}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
      have hmin := Nat.min_le_left dx dy
      by_cases hle : dx ≤ dy
      · have hminEq : Nat.min dx dy = dx := Nat.min_eq_left hle
        rw [hminEq]; exact hdepx
      · have hminEq : Nat.min dx dy = dy := Nat.min_eq_right (Nat.le_of_not_le hle)
        rw [hminEq, heqD]; exact hdepy

private theorem listMaxOpt_args_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} (hs : env.Satisfies allowNatRec P cert ρ v0) :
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
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x : Var} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0) (hf : env.findSym? x = some sv) :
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
    {ρ : Env} {v0 vx : Fir.Val} {env : ReflEnv} {x : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0) (hgx : ρ.get? x = some vx) :
    SymVal.Rel P ρ (env.symOf x) vx := by
  unfold ReflEnv.symOf
  cases hf : env.findSym? x with
  | none => exact .var hgx
  | some sv =>
    obtain ⟨vx', hgx', hrel⟩ := hs.findSym?_rel hf
    rw [hgx, Option.some.injEq] at hgx'; subst hgx'
    exact hrel

private theorem ReflEnv.Satisfies.argSym_rel {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 v : Fir.Val} {env : ReflEnv} {a : Arg}
    (hs : env.Satisfies allowNatRec P cert ρ v0) (hev : a.eval ρ = some v) :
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
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x y : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x y : Var}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x : Var} {tc : CtorKey}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
      | var _ | lit _ | erased | proj _ _ _ => simp at hf

private theorem ReflEnv.Satisfies.findEqKnownCtor?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x : Var} {k : CtorKey}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
      | var _ | lit _ | erased | proj _ _ _ => simp at hf

private theorem ReflEnv.Satisfies.findKnownCtorConst?_sound {allowNatRec : Bool} {P : Fir.Program}
    {cert : ShapeCert} {fsh : FunShapes} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x : Var}
    {tc : CtorKey} (hEnvOk : EnvOk cert arrEnc fsh ρ) (hs : env.Satisfies allowNatRec P cert ρ v0)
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
    {x : Var} {outTrue : CtorKey}
    (hEnvOk : EnvOk cert arrEnc fsh ρ) (hs : env.Satisfies allowNatRec P cert ρ v0)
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
    {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} (hs : env.Satisfies allowNatRec P cert ρ v0) :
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
    {v0 : Fir.Val} {env : ReflEnv} {z : Var} {ci : Fir.CtorInfo} {as : List Arg}
    {vs : List Fir.Val} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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

private theorem projSym?_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert} {ρ : Env}
    {v0 vx vz : Fir.Val} {fs : List Fir.Val} {env : ReflEnv} {z x : Var} {c : CtorKey}
    {i : Nat} {sv : SymVal}
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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
  | var _ | lit _ | erased | proj _ _ _ =>
    rw [hsx] at hrx hps
    dsimp only at hps
    split at hps
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [Option.some.injEq] at hps; subst hps
      exact .proj (SymVal.Rel.transport hAgree hcond.2 hrx) has hfsi
    · cases hps

private theorem bindAliasEnv_sat {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert} {ρ : Env}
    {v0 vu : Fir.Val} {env : ReflEnv} {z u : Var} {isNat : Bool}
    (hs : env.Satisfies allowNatRec P cert ρ v0) (hgetu : ρ.get? u = some vu)
    (hIsNat : isNat = true → ∃ n, vu = .lit (.nat n)) :
    (bindAliasEnv env z u isNat).Satisfies allowNatRec P cert (ρ.insert z vu) v0 := by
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

private theorem evalArgs_of_argBound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} (hs : env.Satisfies allowNatRec P cert ρ v0) :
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
    {v0 : Fir.Val} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ0 : Env} {env0 : ReflEnv},
      ps.length = vs.length →
      env0.Satisfies allowNatRec P cert ρ0 v0 →
      (ps.foldl ReflEnv.killVar env0).Satisfies allowNatRec P cert (Fir.bindAll ρ0 ps vs) v0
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
  | «enum» _ => cases hok; rfl
  | any | irr | nat | natLt _ | word _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [isEnumShape] at hen

private theorem isKnownNat_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {v0 vx : Fir.Val} {env : ReflEnv} {x : Var}
    (hEnvOk : EnvOk cert arrEnc fsh ρ) (hs : env.Satisfies allowNatRec P cert ρ v0)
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
    {fsh : FunShapes} {ρ ρ0 : Env} {v0 : Fir.Val}
    {callerEnv env0 : ReflEnv} {ps : List Var} {as : List Arg} {vs : List Fir.Val}
    {shadowed : List Var}
    (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hCaller : callerEnv.Satisfies allowNatRec P cert ρ v0)
    (hBase : env0.Satisfies allowNatRec P cert ρ0 v0)
    (hAgree : ∀ x ∈ env0.bound, x ∉ shadowed → ρ.get? x = ρ0.get? x)
    (hnd : ps.Nodup) (hlen : ps.length = as.length)
    (hev : Fir.evalArgs ρ as = some vs) :
    (bindJpArgs fsh callerEnv ps as env0 shadowed).Satisfies allowNatRec P cert
      (Fir.bindAll ρ0 ps vs) v0 := by
  have hvsLen : vs.length = as.length := Fir.evalArgs_length ρ hev
  have hpsVs : ps.length = vs.length := hlen.trans hvsLen.symm
  have hKill := foldl_killVar_sat (v0 := v0) hpsVs hBase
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
    rcases hpair with (hNew | hOuter) | hOld
    · rw [List.mem_filterMap] at hNew
      obtain ⟨⟨p, a⟩, hm, hsome⟩ := hNew
      cases a with
      | lit _ | erased => simp at hsome
      | var u =>
        cases hfind : callerEnv.knownCtor.find? (fun q => q.1 == u) with
        | none => simp [hfind] at hsome
        | some q =>
          simp only [hfind, Option.map_some, Option.some.injEq] at hsome; subst hsome
          have hqMem := List.mem_of_find?_eq_some hfind
          have hq1 : q.1 = u := beq_iff_eq.mp (by simpa using List.find?_some hfind)
          obtain ⟨v, hv, hz⟩ := evalArgs_mem_zip hev hlen hm
          obtain ⟨vu, fs, hgu, has⟩ := hCaller.knownCtor q hqMem
          rw [hq1] at hgu
          simp only [Fir.Arg.eval] at hv; rw [hgu, Option.some.injEq] at hv; subst hv
          exact ⟨vu, fs, bindAll_get?_mem_core hnd hpsVs hz, has⟩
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

private theorem projInBoundsAux_eval {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {x : Var} {c : CtorKey} {i : Nat}
    (hwf : cert.WF) (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hs : env.Satisfies allowNatRec P cert ρ v0)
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

private theorem evalCandCallArgsAux_sound {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand} {myRank Δ Kbound : Nat} {fsh : FunShapes}
    {env : ReflEnv} {ρ : Env} {v0 : Fir.Val}
    {g : FunId} {as : List Arg} {tc : CtorKey} {oGain : Option Nat}
    (hEnvOk : EnvOk cert arrEnc fsh ρ)
    (hs : env.Satisfies allowNatRec P cert ρ v0)
    (hargsOk : ArgsOk fsh as (cert.fn g).params)
    (ihCall : ∀ (c : PtrEqCand) (pfxVals : List Fir.Val) (w₁ w₂ : Fir.Val),
      c ∈ cands →
      pfxVals.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pfxVals ++ [w₁, w₂]) →
      FirValKeyEq w₁ w₂ →
      ((c.sccRank < myRank ∧ (allowNatRec = false → ctorDepth w₁ ≤ ctorDepth v0 + Δ)) ∨
       (c.sccRank = myRank ∧ depthOf allowNatRec w₁ < depthOf allowNatRec v0)) →
      ∃ k ci, (allowNatRec = false → k ≤ Kbound) ∧
        Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .ok (.ctor ci []) ∧ ci.key = c.trueCtor)
    (hchkCall : checkCandCallArgsAux allowNatRec cands myRank env g as = some (tc, oGain))
    (hGain : oGain.getD 0 ≤ Δ) :
    ∃ (vs : List Fir.Val) (kg : Nat) (c' : Fir.CtorInfo),
      (allowNatRec = false → kg ≤ Kbound) ∧
      Fir.evalArgs ρ as = some vs ∧
      Fir.evalCall P kg g vs = .ok (.ctor c' []) ∧
      c'.key = tc := by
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
                      obtain ⟨kg, c', hkb, hcall, hkc⟩ :=
                        ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                          (Or.inl ⟨hltR, fun h => by cases h⟩)
                      exact ⟨pfxVals ++ [vx, vy], kg, c', hkb, hevAs, hcfid ▸ hcall, hkc⟩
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
                        obtain ⟨kg, c', hkb, hcall, hkc⟩ :=
                          ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                            (Or.inl ⟨hltR, fun _ => hdep⟩)
                        exact ⟨pfxVals ++ [vx, vy], kg, c', hkb, hevAs, hcfid ▸ hcall, hkc⟩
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
                        obtain ⟨kg, c', hkb, hcall, hkc⟩ :=
                          ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                            (Or.inr ⟨heqRank, hdep⟩)
                        exact ⟨pfxVals ++ [vx, vy], kg, c', hkb, hevAs, hcfid ▸ hcall, hkc⟩
                      · obtain ⟨vy', hgy', hdep⟩ := hs.ltRoot y hltY
                        rw [hgy, Option.some.injEq] at hgy'; subst hgy'
                        have hdep' : depthOf allowNatRec vx < depthOf allowNatRec v0 := by
                          rw [depthOf_eq_of_keyEq hkeq]; exact hdep
                        obtain ⟨kg, c', hkb, hcall, hkc⟩ :=
                          ihCall cand pfxVals vx vy hcmem hpfxLen hvsOk hkeq
                            (Or.inr ⟨heqRank, hdep'⟩)
                        exact ⟨pfxVals ++ [vx, vy], kg, c', hkb, hevAs, hcfid ▸ hcall, hkc⟩
                    · cases hchkCall
                · cases hchkCall
    · simp [hlen] at hchkCall

private theorem ctorInfo?_key {P : Fir.Program} {bt : CtorKey} {ci : Fir.CtorInfo}
    (h : P.ctorInfo? bt = some ci) : ci.key = bt := by
  unfold Fir.Program.ctorInfo? Fir.CtorInfo.ofKey at h
  cases hfind : P.ctors.find? (·.key == bt) with
  | none => simp [hfind] at h
  | some r =>
    simp only [hfind, Option.map_some, Option.some.injEq] at h
    rw [← h]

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

private theorem evalRhs_natCmp_argPair_refl {allowNatRec : Bool} {P : Fir.Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {v0 : Fir.Val} {env : ReflEnv} {op : IxCC.Lam.Prim}
    {a1 a2 : Arg} {bt : CtorKey} {ci : Fir.CtorInfo}
    (hEnvOk : EnvOk cert arrEnc fsh ρ) (hs : env.Satisfies allowNatRec P cert ρ v0)
    (hop : op = .natBeq ∨ op = .natBle)
    (hpair : checkReflNatArgPair fsh env a1 a2 = true)
    (hbt : P.known.boolTrue = some bt) (hci : P.ctorInfo? bt = some ci) :
    Fir.evalRhs P ρ (.prim op [a1, a2]) = .ok (.ctor ci []) := by
  have hArgs : ∃ n, a1.eval ρ = some (.lit (.nat n)) ∧ a2.eval ρ = some (.lit (.nat n)) := by
    cases a1 with
    | erased => simp [checkReflNatArgPair] at hpair
    | lit l1 =>
      cases l1 with
      | str _ => simp [checkReflNatArgPair] at hpair
      | nat n1 =>
        cases a2 with
        | erased => simp [checkReflNatArgPair] at hpair
        | lit l2 =>
          cases l2 with
          | str _ => simp [checkReflNatArgPair] at hpair
          | nat n2 =>
            simp only [checkReflNatArgPair, beq_iff_eq] at hpair
            exact ⟨n1, rfl, by simp [Fir.Arg.eval, hpair]⟩
        | var x =>
          simp only [checkReflNatArgPair] at hpair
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
                exact ⟨m, by simp [Fir.Arg.eval, hpair], by simp [Fir.Arg.eval, hgx]⟩
            | var _ | erased | proj _ _ _ | ctor _ _ => simp [hfs] at hpair
    | var x =>
      cases a2 with
      | erased => simp [checkReflNatArgPair] at hpair
      | lit l2 =>
        cases l2 with
        | str _ => simp [checkReflNatArgPair] at hpair
        | nat n2 =>
          simp only [checkReflNatArgPair] at hpair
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
                exact ⟨m, by simp [Fir.Arg.eval, hgx], by simp [Fir.Arg.eval, hpair]⟩
            | var _ | erased | proj _ _ _ | ctor _ _ => simp [hfs] at hpair
      | var y =>
        simp only [checkReflNatArgPair, Bool.and_eq_true, Bool.or_eq_true] at hpair
        obtain ⟨vx, vy, hgx, hgy, hkeq⟩ := hs.isEqPair_sound hpair.1
        rcases hpair.2 with hkx | hky
        · obtain ⟨n, rfl⟩ := isKnownNat_sound hEnvOk hs hgx hkx
          cases hkeq
          exact ⟨n, by simp [Fir.Arg.eval, hgx], by simp [Fir.Arg.eval, hgy]⟩
        · obtain ⟨n, rfl⟩ := isKnownNat_sound hEnvOk hs hgy hky
          cases hkeq
          exact ⟨n, by simp [Fir.Arg.eval, hgx], by simp [Fir.Arg.eval, hgy]⟩
  obtain ⟨n, h1, h2⟩ := hArgs
  rw [Fir.evalRhs_prim, Fir.evalArgs_cons, Fir.evalArgs_cons, Fir.evalArgs_nil]
  simp only [h1, h2, Option.bind_some, Option.map_some,
    Sem.Result.ofOption, Sem.Result.bind_ok, Fir.primResult, Fir.natArgs]
  rcases hop with rfl | rfl
  · simp [FirFacts.sem_natBeq, Fir.boolVal, hbt, hci]
  · simp [FirFacts.sem_natBle, Fir.boolVal, hbt, hci]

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

private theorem evalCode_refl_of_checkReflCodeAux_refine {allowNatRec : Bool}
    {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand} {myRank Δ Kbound : Nat} {fsh : FunShapes} {retTrue : CtorKey}
    {v0 : Fir.Val} (hchk : Checked P cert)
    (ihCall : ∀ (c : PtrEqCand) (pfxVals : List Fir.Val) (w₁ w₂ : Fir.Val),
      c ∈ cands →
      pfxVals.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pfxVals ++ [w₁, w₂]) →
      FirValKeyEq w₁ w₂ →
      ((c.sccRank < myRank ∧ (allowNatRec = false → ctorDepth w₁ ≤ ctorDepth v0 + Δ)) ∨
       (c.sccRank = myRank ∧ depthOf allowNatRec w₁ < depthOf allowNatRec v0)) →
      ∃ k ci, (allowNatRec = false → k ≤ Kbound) ∧
        Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .ok (.ctor ci []) ∧ ci.key = c.trueCtor) :
    ∀ (fuel : Nat) (jps : JpEnv) (env : ReflEnv) (code : Code) (B : Nat × Nat) (ρ : Env) (J : List JEntry) {fsc : FunShapes},
      checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps env code = some B →
      B.1 ≤ Δ →
      B.2 ≤ Kbound →
      ShapesRefine cert fsc fsh →
      EnvOk cert arrEnc fsc ρ →
      CodeOk P cert fsc code →
      env.Satisfies allowNatRec P cert ρ v0 →
      JpEnvSat allowNatRec P cert fsh v0 ρ J jps →
      ∃ k ci, (allowNatRec = false → k ≤ Kbound) ∧
        Fir.eval P k ρ J code = .ok (.ctor ci []) ∧ ci.key = retTrue := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [checkReflCodeAux] at h
  | succ fuel ih =>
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
          refine ⟨0, c, fun _ => Nat.zero_le _, ?_, hkey⟩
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
          obtain ⟨clock, ci, hkb, ev, hkey⟩ :=
            ih ((j, ps, b, env, []) :: jps) env k B ρ _ hrc hGainB hLeafB hR hEnvOkC hkOk hs
              (.cons hs hR hEnvOkC hpsOk hbodyOk (fun _ _ _ => rfl) hJsat hJsat)
          exact ⟨clock, ci, hkb, by rw [Fir.eval_jp]; exact ev, hkey⟩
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
            obtain ⟨clock, ci, hkb, ev, hkey⟩ :=
              ih (shadowJpList ps restJps) (bindJpArgs fsh env ps as env0 sh) b B
                (Fir.bindAll ρ0 ps vs) restJ
                hrc hGainB hLeafB hR0 hEnvOk' hBodyOk hs' (hrest0.bindAll_vars hpsVs)
            refine ⟨clock, ci, hkb, ?_, hkey⟩
            rw [Fir.eval_jmp_of P clock ρ J hlJ hevAs]
            simp [Fir.jumpTo, hpsVs.symm, Fir.JEntry.after, ev]
        · cases hrc
    | tcall g as =>
      simp only [checkReflCodeAux] at hrc
      cases hcc : checkCandCallArgsAux allowNatRec cands myRank env g as with
      | some res =>
        rcases res with ⟨tc, oGain⟩
        simp only [hcc] at hrc
        split at hrc
        · rename_i htcEq
          simp only [beq_iff_eq] at htcEq; subst htcEq
          simp only [Option.some.injEq] at hrc; subst hrc
          cases hCodeOk with
          | tcall hargsOk _ =>
            obtain ⟨vs, kg, ci, hkb, hevAs, hcall, hkc⟩ :=
              evalCandCallArgsAux_sound hEnvOkC hs hargsOk ihCall hcc hGainB
            refine ⟨kg, ci, hkb, ?_, hkc⟩
            rw [Fir.eval_tcall, hevAs]
            exact hcall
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
                  refine ⟨1, c', fun _ => hLeafB, ?_, hkc'⟩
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
                        refine ⟨1, c', fun _ => hLeafB, ?_, hkc'⟩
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
            obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
              ih jps env arm B ρ J hrc hGainB hLeafB hR hEnvOkC
                (codeOk_of_findAlt haltsOk hdOk hfa) hs hJsat
            refine ⟨clock, ci, hkb, ?_, hkc⟩
            rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor, hkey]
            rw [evalAlts_of_findAlt hfa]; exact ev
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
                  allowNatRec P cert ρ v0 :=
                { hs with
                  knownCtor := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hOld
                    · exact ⟨vx, fs, hgx, hasx⟩
                    · exact hs.knownCtor p hOld }
              obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                ih jps _ arm B ρ J hrc hGainB hLeafB hR hEnvOkC
                  (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
              refine ⟨clock, ci, hkb, ?_, hkc⟩
              rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
              rw [evalAlts_of_findAlt hfa]; exact ev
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
                      allowNatRec P cert ρ v0 :=
                    { hs with
                      knownCtor := fun p hp => by
                        rcases List.mem_cons.mp hp with rfl | hOld
                        · exact ⟨vx, fs, hgx, hasx⟩
                        · exact hs.knownCtor p hOld }
                  obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                    ih jps _ arm bx ρ J harmCheck (hbx1.trans hGainB) (hbx2.trans hLeafB) hR hEnvOkC
                      (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                  refine ⟨clock, ci, hkb, ?_, hkc⟩
                  rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                  rw [evalAlts_of_findAlt hfa]; exact ev
              | none =>
                simp only [hks] at hrc
                by_cases hnat : (allowNatRec && env.isKnownNat fsh x) = true
                · simp only [hnat, ↓reduceIte] at hrc
                  simp only [Bool.and_eq_true] at hnat
                  obtain ⟨_, hkn⟩ := hnat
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
                        obtain ⟨n, rfl⟩ := isKnownNat_sound hEnvOk hs hgx hkn
                        cases n with
                        | zero =>
                          cases hfa : findAlt alts d kz with
                          | none => simp [hfa] at hZ
                          | some arm =>
                            simp only [hfa] at hZ
                            have hasx : (Fir.Val.lit (.nat 0)).asCtor P.known = some (kz, []) := by
                              simp [Fir.Val.asCtor, hnz]
                            have hs' : ({ env with knownCtor := (x, kz) :: env.knownCtor }).Satisfies
                                allowNatRec P cert ρ v0 :=
                              { hs with
                                knownCtor := fun p hp => by
                                  rcases List.mem_cons.mp hp with rfl | hOld
                                  · exact ⟨.lit (.nat 0), [], hgx, hasx⟩
                                  · exact hs.knownCtor p hOld }
                            obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                              ih jps _ arm bZ ρ J hZ
                                ((Nat.le_max_left _ _).trans hGainB)
                                ((Nat.le_max_left _ _).trans hLeafB)
                                hR hEnvOkC (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                            refine ⟨clock, ci, hkb, ?_, hkc⟩
                            rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                            rw [evalAlts_of_findAlt hfa]; exact ev
                        | succ m =>
                          cases hfa : findAlt alts d ks with
                          | none => simp [hfa] at hS
                          | some arm =>
                            simp only [hfa] at hS
                            have hasx : (Fir.Val.lit (.nat (m + 1))).asCtor P.known = some (ks, [.lit (.nat m)]) := by
                              simp [Fir.Val.asCtor, hns]
                            have hs' : ({ env with knownCtor := (x, ks) :: env.knownCtor }).Satisfies
                                allowNatRec P cert ρ v0 :=
                              { hs with
                                knownCtor := fun p hp => by
                                  rcases List.mem_cons.mp hp with rfl | hOld
                                  · exact ⟨.lit (.nat (m + 1)), [.lit (.nat m)], hgx, hasx⟩
                                  · exact hs.knownCtor p hOld }
                            obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                              ih jps _ arm bS ρ J hS
                                ((Nat.le_max_right _ _).trans hGainB)
                                ((Nat.le_max_right _ _).trans hLeafB)
                                hR hEnvOkC (codeOk_of_findAlt haltsOk hdOk hfa) hs' hJsat
                            refine ⟨clock, ci, hkb, ?_, hkc⟩
                            rw [Fir.eval_case, hgx]; simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasx]
                            rw [evalAlts_of_findAlt hfa]; exact ev
                      · cases hrc
                · have hnf : (allowNatRec && env.isKnownNat fsh x) = false := Bool.eq_false_iff.mpr hnat
                  simp [hnf] at hrc
            · simp only [Bool.eq_false_iff.mpr hbx, Bool.not_false, ↓reduceIte] at hrc; cases hrc
    | bind z rhs k =>
      cases hCodeOk with
      | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hrhs haltsB hd =>
        obtain ⟨a1, a2, rfl⟩ := natBoundOfPrim_pair hfact
        simp only [checkReflCodeAux] at hrc
        split at hrc
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          cases hbt : P.known.boolTrue with
          | none => simp [hbt] at hrc
          | some bt =>
            simp only [hbt] at hrc
            cases hci : P.ctorInfo? bt with
            | none => simp [hci] at hrc
            | some ci =>
              simp only [hci, Option.isSome_some, ↓reduceIte] at hrc
              have hr := evalRhs_natCmp_argPair_refl hEnvOk hs hcond.1 hcond.2 hbt hci
              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhs hr)
              have hkey : ci.key = bt := ctorInfo?_key hci
              have hKill := hs.killVar_sat (z := z) (v := .ctor ci [])
              have hs' : ({ env.killVar z with
                  bound := z :: (env.killVar z).bound
                  ctorConst := (z, bt) :: (env.killVar z).ctorConst
                  depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                  allowNatRec P cert (ρ.insert z (.ctor ci [])) v0 :=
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
                  obtain ⟨clock, ci', hkb, ev, hkc⟩ :=
                    ih (shadowJp z jps) _ (.case z [.mk bt arm] none) B (ρ.insert z (.ctor ci [])) J
                      (by
                        simp only [checkReflCodeAux, ReflEnv.findKnownCtorConst?,
                          ReflEnv.findCtorConst?, List.find?_cons, beq_self_eq_true,
                          Option.map_some, findAlt, ↓reduceIte]
                        exact hrc)
                      hGainB hLeafB hRa hEnvOka (.case (.cons harmOk .nil) .absent) hs'
                      (hJsat.insert_var z (.ctor ci []))
                  have hgz : (ρ.insert z (.ctor ci [])).get? z = some (.ctor ci []) :=
                    Src.NatMap.get?_insert_self _ _ _
                  have hfa1 : findAlt [.mk bt arm] none bt = some arm := by simp [findAlt]
                  refine ⟨clock, ci', hkb, ?_, hkc⟩
                  rw [Fir.eval_bind_prim, hr]
                  simp only [Sem.Result.bind_ok]
                  rw [Fir.eval_case, hgz] at ev ⊢
                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasc] at ev ⊢
                  rw [evalAlts_of_findAlt hfa1] at ev
                  rw [evalAlts_of_findAlt hfa]; exact ev
        · cases hrc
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
              obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                ih (shadowJp z jps) (bindAliasEnv env z u (isNatValShape (fsh.var u))) k B
                  (ρ.insert z vu) J hrc hGainB hLeafB hR hEnvOk' hkOk
                  (bindAliasEnv_sat hs hgu (fun h => valOk_nat_of_isNatValShape h (hEnvOk u vu hgu)))
                  (hJsat.insert_var z vu)
              exact ⟨clock, ci, hkb, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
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
                  allowNatRec P cert (ρ.insert z (.lit (.nat n))) v0 :=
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
              obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                ih (shadowJp z jps) _ k B (ρ.insert z (.lit (.nat n))) J hrc hGainB hLeafB
                  hR hEnvOk' hkOk hs' (hJsat.insert_var z (.lit (.nat n)))
              exact ⟨clock, ci, hkb, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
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
                  allowNatRec P cert (ρ.insert z (.lit (.str s))) v0 :=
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
              obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                ih (shadowJp z jps) _ k B (ρ.insert z (.lit (.str s))) J hrc hGainB hLeafB
                  hR hEnvOk' hkOk hs' (hJsat.insert_var z (.lit (.str s)))
              exact ⟨clock, ci, hkb, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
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
                allowNatRec P cert (ρ.insert z .erased) v0 :=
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
            obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
              ih (shadowJp z jps) _ k B (ρ.insert z .erased) J hrc hGainB hLeafB
                hR hEnvOk' hkOk hs' (hJsat.insert_var z .erased)
            exact ⟨clock, ci, hkb, by rw [Fir.eval_bind_arg, hr]; exact ev, hkc⟩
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
            have hs' : ({ env.killVar z with
                bound := z :: (env.killVar z).bound
                knownCtor := (z, ci.key) :: (env.killVar z).knownCtor
                ctorConst := if as.isEmpty then (z, ci.key) :: (env.killVar z).ctorConst
                             else (env.killVar z).ctorConst
                syms := match ctorSym? env z ci.key as with
                        | some sv => (z, sv) :: (env.killVar z).syms
                        | none => (env.killVar z).syms
                depthOffsets := match listMaxOpt (as.map env.argDepthOffset?) with
                        | some d => (z, d + 1) :: (env.killVar z).depthOffsets
                        | none => (env.killVar z).depthOffsets }).Satisfies
                allowNatRec P cert (ρ.insert z (.ctor ci vs)) v0 :=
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
                      exact ⟨.ctor ci vs, Src.NatMap.get?_insert_self _ _ _,
                        by simp only [ctorDepth]; omega⟩
                    · exact hKill.depthOffsets p hOld }
            obtain ⟨clock, ci', hkb, ev, hkc⟩ :=
              ih (shadowJp z jps) _ k B (ρ.insert z (.ctor ci vs)) J hrc hGainB hLeafB
                hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor ci vs))
            exact ⟨clock, ci', hkb, by rw [Fir.eval_bind_ctor, hr]; exact ev, hkc⟩
        | proj x ck i =>
          simp only [checkReflCodeAux] at hrc
          by_cases hpb : projInBoundsAux allowNatRec P cert fsh env x ck i = true
          · simp only [hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrc
            obtain ⟨vx, fs, vz, hgx, hasx, hfsi, hr, hstep, hCtorLe⟩ :=
              projInBoundsAux_eval hchk.wf hEnvOk hs hpb
            have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
              (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
            have hKill := hs.killVar_sat (z := z) (v := vz)
            have hdepLt : (env.ltRoot.contains x || env.leRoot.contains x) = true →
                depthOf allowNatRec vz < depthOf allowNatRec v0 := by
              intro h
              simp only [Bool.or_eq_true, List.contains_iff_mem] at h
              rcases h with hlt | hle
              · obtain ⟨vx', hgx', hd⟩ := hs.ltRoot x hlt
                rw [hgx, Option.some.injEq] at hgx'; subst hgx'; omega
              · obtain ⟨vx', hgx', hd⟩ := hs.leRoot x hle
                rw [hgx, Option.some.injEq] at hgx'; subst hgx'; omega
            have hs' : ({ env.killVar z with
                bound := z :: (env.killVar z).bound
                eqPairs := ((env.killVar z).projs.filterMap fun (p : Var × Var × CtorKey × Nat) =>
                    if p.2.2.1 == ck && p.2.2.2 == i && env.isEqPair x p.2.1 then some (z, p.1) else none) ++
                    (env.killVar z).eqPairs
                leRoot := if (env.ltRoot.contains x || env.leRoot.contains x) then z :: (env.killVar z).leRoot
                          else (env.killVar z).leRoot
                ltRoot := if (env.ltRoot.contains x || env.leRoot.contains x) then z :: (env.killVar z).ltRoot
                          else (env.killVar z).ltRoot
                projs := if x != z then (z, x, ck, i) :: (env.killVar z).projs else (env.killVar z).projs
                syms := match projSym? env z x ck i with
                        | some sv => (z, sv) :: (env.killVar z).syms
                        | none => (env.killVar z).syms
                natVars := if isProjNatVal P cert fsh x ck i then z :: (env.killVar z).natVars
                           else (env.killVar z).natVars
                depthOffsets :=
                  if (env.ltRoot.contains x || env.leRoot.contains x) && !allowNatRec then
                    (z, 0) :: (env.killVar z).depthOffsets
                  else match env.findDepthOffset? x with
                    | some d => (z, if allowNatRec then d else d - 1) :: (env.killVar z).depthOffsets
                    | none => (env.killVar z).depthOffsets }).Satisfies
                allowNatRec P cert (ρ.insert z vz) v0 :=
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
                    · obtain ⟨n, hvzEq⟩ := valOk_nat_of_isProjNatVal hchk.wf hEnvOk hr hpnat
                      rw [hvzEq]; exact ⟨n, Src.NatMap.get?_insert_self _ _ _⟩
                    · exact hKill.natVars w hOld
                  · exact hKill.natVars w hw
                depthOffsets := fun p hp => by
                  dsimp only at hp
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
                        cases allowNatRec with
                        | true =>
                          exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, hCtorLe.trans hdepx⟩
                        | false =>
                          simp only [depthOf, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                          exact ⟨vz, Src.NatMap.get?_insert_self _ _ _, by omega⟩
                      · exact hKill.depthOffsets p hOld }
            obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
              ih (shadowJp z jps) _ k B (ρ.insert z vz) J hrc hGainB hLeafB
                hR hEnvOk' hkOk hs' (hJsat.insert_var z vz)
            exact ⟨clock, ci, hkb, by rw [Fir.eval_bind_proj, hr]; exact ev, hkc⟩
          · have hpf : projInBoundsAux allowNatRec P cert fsh env x ck i = false :=
              Bool.eq_false_iff.mpr hpb
            simp [hpf] at hrc
        | prim op as =>
          cases as with
          | nil => simp [checkReflCodeAux] at hrc
          | cons a0 r0 =>
            cases r0 with
            | nil =>
              cases a0 with
              | lit _ | erased => simp [checkReflCodeAux] at hrc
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
                      obtain ⟨n, rfl, hlt⟩ := valOk_wordBound hcond.2 (hEnvOk u vu hgu)
                      have hr := evalRhs_wordToNat (P := P) hgu hlt
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                        (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                      obtain ⟨clock, ci, hkb, ev, hkc⟩ :=
                        ih (shadowJp z jps) (bindAliasEnv env z u true) k B
                          (ρ.insert z (.lit (.nat n))) J hrc hGainB hLeafB
                          hR hEnvOk' hkOk (bindAliasEnv_sat hs hgu (fun _ => ⟨n, rfl⟩))
                          (hJsat.insert_var z (.lit (.nat n)))
                      exact ⟨clock, ci, hkb, by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                    · cases hrc
                  | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
                  | complement | neg | decEq | decLt | decLe | ofNat | convert _
                  | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
                  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
                    simp [checkReflCodeAux] at hrc
                | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
                | natLand | natLor | natXor | natShl | natShr | natPred | natBlt | arr _ =>
                  simp [checkReflCodeAux] at hrc
            | cons a1 r1 =>
              cases r1 with
              | cons _ _ => simp [checkReflCodeAux] at hrc
              | nil =>
                simp only [checkReflCodeAux] at hrc
                split at hrc
                · rename_i hcond
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                  cases hbt : P.known.boolTrue with
                  | none => simp [hbt] at hrc
                  | some bt =>
                    simp only [hbt] at hrc
                    cases hci : P.ctorInfo? bt with
                    | none => simp [hci] at hrc
                    | some ci =>
                      simp only [hci, Option.isSome_some, ↓reduceIte] at hrc
                      have hr := evalRhs_natCmp_argPair_refl hEnvOk hs hcond.1 hcond.2 hbt hci
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                        (Fir.Proof.Shape.rhsSound hchk.wf hEnvOkC hrhsOk hr)
                      have hKill := hs.killVar_sat (z := z) (v := .ctor ci [])
                      have hs' : ({ env.killVar z with
                          bound := z :: (env.killVar z).bound
                          ctorConst := (z, bt) :: (env.killVar z).ctorConst
                          depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                          allowNatRec P cert (ρ.insert z (.ctor ci [])) v0 :=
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
                      obtain ⟨clock, ci', hkb, ev, hkc⟩ :=
                        ih (shadowJp z jps) _ k B (ρ.insert z (.ctor ci [])) J hrc hGainB hLeafB
                          hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor ci []))
                      exact ⟨clock, ci', hkb, by rw [Fir.eval_bind_prim, hr]; exact ev, hkc⟩
                · cases hrc
        | call g as =>
          simp only [checkReflCodeAux] at hrc
          cases hcc : checkCandCallArgsAux allowNatRec cands myRank env g as with
          | some res =>
            rcases res with ⟨tc, oGain⟩
            simp only [hcc] at hrc
            cases hkRes : checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel
                (shadowJp z jps)
                { env.killVar z with
                  bound := z :: (env.killVar z).bound
                  ctorConst := (z, tc) :: (env.killVar z).ctorConst
                  depthOffsets := (z, 1) :: (env.killVar z).depthOffsets } k with
            | none => simp [hkRes] at hrc
            | some bRest =>
              simp only [hkRes, Option.map_some, Option.some.injEq] at hrc; subst hrc
              obtain ⟨hargsOk, hretOk⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hrhsOk
              obtain ⟨vs, kg, c', hkgB, hevAs, hcallg, hkc'⟩ :=
                evalCandCallArgsAux_sound hEnvOkC hs hargsOk ihCall hcc
                  ((Nat.le_max_left _ _).trans hGainB)
              have hvsOk : ValsOk cert arrEnc (cert.fn g).params vs :=
                Fir.Proof.Shape.argsSound hEnvOkC as _ vs hargsOk hevAs
              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOkC
                (hretOk (.ctor c' []) (evalCall_valOk hchk hvsOk hcallg))
              have hKill := hs.killVar_sat (z := z) (v := .ctor c' [])
              have hs' : ({ env.killVar z with
                  bound := z :: (env.killVar z).bound
                  ctorConst := (z, tc) :: (env.killVar z).ctorConst
                  depthOffsets := (z, 1) :: (env.killVar z).depthOffsets }).Satisfies
                  allowNatRec P cert (ρ.insert z (.ctor c' [])) v0 :=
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
              obtain ⟨krest, ci, hkrB, ev, hkc⟩ :=
                ih (shadowJp z jps) _ k bRest (ρ.insert z (.ctor c' [])) J hkRes
                  ((Nat.le_max_right _ _).trans hGainB)
                  ((Nat.le_max_right _ _).trans hLeafB)
                  hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor c' []))
              refine ⟨max kg krest, ci,
                fun hf => Nat.max_le.mpr ⟨hkgB hf, hkrB hf⟩, ?_, hkc⟩
              rw [Fir.eval_bindCall, hevAs]
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
              exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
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
                    cases hkRes : checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel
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
                          allowNatRec P cert (ρ.insert z (.ctor c' [])) v0 :=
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
                      obtain ⟨krest, ci, hkrB, ev, hkc⟩ :=
                        ih (shadowJp z jps) _ k bRest (ρ.insert z (.ctor c' [])) J hkRes
                          ((Nat.le_max_right _ _).trans hGainB)
                          ((Nat.le_max_right _ _).trans hLeafB)
                          hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor c' []))
                      refine ⟨max 1 krest, ci,
                        fun hf => Nat.max_le.mpr ⟨(Nat.le_max_left _ _).trans hLeafB, hkrB hf⟩,
                        ?_, hkc⟩
                      rw [Fir.eval_bindCall, hevA]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                      rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                      exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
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
                        obtain ⟨kg, vz, _, hkgClk, hvzDep, hcallg, _, _⟩ :=
                          evalCall_pureUnary_keyEq_bounded hchk hpuStat hvsOk (FirValKeyEq.refl vx)
                        have hvzValOk : ValOk cert arrEnc (cert.fn g).ret vz :=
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
                            allowNatRec P cert (ρ.insert z vz) v0 :=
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
                                  obtain ⟨k2, r1, r2, hc1, hc2, hrEq⟩ :=
                                    evalCall_pureUnary_keyEq hchk hpu hvsOk hkeq
                                  have hEq1 : vz = r1 := by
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
                        obtain ⟨krest, ci, hkrB, ev, hkc⟩ :=
                          ih (shadowJp z jps) _ k bRest (ρ.insert z vz) J hkRes
                            ((Nat.le_max_right _ _).trans hGainB)
                            ((Nat.le_max_right _ _).trans hLeafB)
                            hR hEnvOk' hkOk hs' (hJsat.insert_var z vz)
                        refine ⟨max kg krest, ci,
                          fun hf => Nat.max_le.mpr
                            ⟨hkgClk.trans ((Nat.le_max_left _ _).trans hLeafB), hkrB hf⟩,
                          ?_, hkc⟩
                        rw [Fir.eval_bindCall, hevA]
                        simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                        rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                        exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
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
                            cases hkRes : checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel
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
                                  allowNatRec P cert (ρ.insert z (.ctor c' [])) v0 :=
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
                              obtain ⟨krest, ci, hkrB, ev, hkc⟩ :=
                                ih (shadowJp z jps) _ k bRest (ρ.insert z (.ctor c' [])) J hkRes
                                  ((Nat.le_max_right _ _).trans hGainB)
                                  ((Nat.le_max_right _ _).trans hLeafB)
                                  hR hEnvOk' hkOk hs' (hJsat.insert_var z (.ctor c' []))
                              refine ⟨max 1 krest, ci,
                                fun hf => Nat.max_le.mpr ⟨(Nat.le_max_left _ _).trans hLeafB, hkrB hf⟩,
                                ?_, hkc⟩
                              rw [Fir.eval_bindCall, hevAs]
                              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                              rw [FirFacts.evalCall_mono P hcallg (Nat.le_max_left _ _)]
                              exact FirFacts.eval_mono P ev (Nat.le_max_right _ _)
                          · cases hrc

private theorem evalCode_refl_of_checkReflCodeAux {allowNatRec : Bool}
    {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand} {myRank Δ Kbound : Nat} {fsh : FunShapes} {retTrue : CtorKey}
    {v0 : Fir.Val} (hchk : Checked P cert)
    (ihCall : ∀ (c : PtrEqCand) (pfxVals : List Fir.Val) (w₁ w₂ : Fir.Val),
      c ∈ cands →
      pfxVals.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pfxVals ++ [w₁, w₂]) →
      FirValKeyEq w₁ w₂ →
      ((c.sccRank < myRank ∧ (allowNatRec = false → ctorDepth w₁ ≤ ctorDepth v0 + Δ)) ∨
       (c.sccRank = myRank ∧ depthOf allowNatRec w₁ < depthOf allowNatRec v0)) →
      ∃ k ci, (allowNatRec = false → k ≤ Kbound) ∧
        Fir.evalCall P k c.fid (pfxVals ++ [w₁, w₂]) = .ok (.ctor ci []) ∧ ci.key = c.trueCtor) :
    ∀ (fuel : Nat) (jps : JpEnv) (env : ReflEnv) (code : Code) (B : Nat × Nat) (ρ : Env) (J : List JEntry),
      checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps env code = some B →
      B.1 ≤ Δ →
      B.2 ≤ Kbound →
      EnvOk cert arrEnc fsh ρ →
      CodeOk P cert fsh code →
      env.Satisfies allowNatRec P cert ρ v0 →
      JpEnvSat allowNatRec P cert fsh v0 ρ J jps →
      ∃ k ci, (allowNatRec = false → k ≤ Kbound) ∧
        Fir.eval P k ρ J code = .ok (.ctor ci []) ∧ ci.key = retTrue :=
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
`v₁, v₂`) terminates with a 0-ary constructor whose key equals `cand.trueCtor`. -/
theorem evalCall_refl_of_checkReflEq {P : Fir.Program} {cert : ShapeCert} {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgram P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k ci, Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧ ci.key = cand.trueCtor := by
  suffices aux : ∀ (rank : Nat) (depth : Nat) (c : PtrEqCand) (pvs : List Fir.Val) (w₁ w₂ : Fir.Val),
      c.sccRank = rank → valDepth w₁ = depth → c ∈ cands →
      pvs.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pvs ++ [w₁, w₂]) → FirValKeyEq w₁ w₂ →
      ∃ k ci, Fir.evalCall P k c.fid (pvs ++ [w₁, w₂]) = .ok (.ctor ci []) ∧ ci.key = c.trueCtor by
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
            simp only [Bool.and_eq_true, Bool.true_or, and_true, decide_eq_true_eq,
              beq_iff_eq, nodupNat_iff] at hhdr
            obtain ⟨⟨_, hparamsLen⟩, hpvarsNd⟩ := hhdr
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
                      leRoot := [pa, pb]
                      depthOffsets := initDepthOffsets (cert.fn c.fid) pvars c.prefixLen pa pb } : ReflEnv).Satisfies
                      true P cert ρ0 w₁ :=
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
                      depthOffsets := initDepthOffsets_sat hEnvOk hBoundInit hga hgb hweq }
                  have ihCall : ∀ (c' : PtrEqCand) (pvs' : List Fir.Val) (u₁ u₂ : Fir.Val),
                      c' ∈ cands →
                      pvs'.length = c'.prefixLen →
                      ValsOk cert arrEnc (cert.fn c'.fid).params (pvs' ++ [u₁, u₂]) →
                      FirValKeyEq u₁ u₂ →
                      ((c'.sccRank < c.sccRank ∧ (true = false → ctorDepth u₁ ≤ ctorDepth w₁ + bc.1)) ∨
                       (c'.sccRank = c.sccRank ∧ depthOf true u₁ < depthOf true w₁)) →
                      ∃ k ci, (true = false → k ≤ bc.2) ∧
                        Fir.evalCall P k c'.fid (pvs' ++ [u₁, u₂]) = .ok (.ctor ci []) ∧ ci.key = c'.trueCtor := by
                    intro c' pvs' u₁ u₂ hc'mem hpvs' huws hueq hord
                    rcases hord with ⟨hltR, _⟩ | ⟨heqR, hltD⟩
                    · obtain ⟨k, ci, h1, h2⟩ :=
                        ihRank c'.sccRank (hrank ▸ hltR) (valDepth u₁) c' pvs' u₁ u₂ rfl rfl hc'mem hpvs' huws hueq
                      exact ⟨k, ci, (fun h => by cases h), h1, h2⟩
                    · simp only [depthOf, ↓reduceIte] at hltD
                      obtain ⟨k, ci, h1, h2⟩ :=
                        ihDepth (valDepth u₁) (hdepth ▸ hltD) c' pvs' u₁ u₂ (heqR.trans hrank) rfl hc'mem hpvs' huws hueq
                      exact ⟨k, ci, (fun h => by cases h), h1, h2⟩
                  obtain ⟨k, ci, _, hev, hkey⟩ :=
                    evalCode_refl_of_checkReflCodeAux (allowNatRec := true) (Δ := bc.1) (Kbound := bc.2)
                      hchk ihCall _ [] _ fd.body bc ρ0 []
                      hcfAux (Nat.le_refl _) (Nat.le_refl _) hEnvOk hbodyOk hInitSat .nil
                  have hlenCall : (pvs ++ [w₁, w₂]).length = fd.params.length := by
                    simp only [List.length_append, List.length_cons, List.length_nil,
                      hpvsLen, hparamsLen]
                  refine ⟨k + 1, ci, ?_, hkey⟩
                  rw [Fir.evalCall_of P (k + 1) hfun]
                  simp only [Fir.callFun, hlenCall, ↓reduceIte, Sem.later]
                  exact hev
          · cases hcfAux

/-- **Exact Rank-Indexed Clocked Certified Reflexivity Theorem**:
if `checkReflEqProgramCtorBounded P cert cands = true` and `cand ∈ cands`, then calling
`cand.fid` on `pfxVals ++ [v₁, v₂]` terminates with `cand.trueCtor` within Fir call depth
`ctorDepth v₁ + ((ptrStatsOf P cert cands).1 + 1) * cand.sccRank + (ptrStatsOf P cert cands).2 + 1`. -/
theorem evalCall_refl_of_checkReflEq_clocked_exact {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k ci,
      k ≤ ctorDepth v₁ + ((ptrStatsOf P cert cands).1 + 1) * cand.sccRank +
          (ptrStatsOf P cert cands).2 + 1 ∧
      Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
      ci.key = cand.trueCtor := by
  have hallSome : cands.all (fun c => (checkReflFunAux false P cert cands c).isSome) = true := hrefl
  obtain ⟨Btot, hBtot⟩ := checkAllBudget_of_all_isSome hallSome
  have hStatsEq : ptrStatsOf P cert cands = Btot := by simp [ptrStatsOf, hBtot]
  rw [hStatsEq]
  let Δ := Btot.1
  let L := Btot.2
  suffices aux : ∀ (rank : Nat) (depth : Nat) (c : PtrEqCand) (pvs : List Fir.Val) (w₁ w₂ : Fir.Val),
      c.sccRank = rank → ctorDepth w₁ = depth → c ∈ cands →
      pvs.length = c.prefixLen →
      ValsOk cert arrEnc (cert.fn c.fid).params (pvs ++ [w₁, w₂]) → FirValKeyEq w₁ w₂ →
      ∃ k ci, k ≤ depth + (Δ + 1) * rank + L + 1 ∧
        Fir.evalCall P k c.fid (pvs ++ [w₁, w₂]) = .ok (.ctor ci []) ∧ ci.key = c.trueCtor by
    exact aux cand.sccRank (ctorDepth v₁) cand pfxVals v₁ v₂ rfl rfl hmem hpfx hvs heq
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ihDepth =>
      intro c pvs w₁ w₂ hrank hdepth hcmem hpvsLen hwvs hweq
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
          obtain ⟨⟨⟨_, hparamsLen⟩, hpvarsNd⟩, _⟩ := hhdr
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
                    leRoot := [pa, pb]
                    depthOffsets := initDepthOffsets (cert.fn c.fid) pvars c.prefixLen pa pb } : ReflEnv).Satisfies
                    false P cert ρ0 w₁ :=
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
                    depthOffsets := initDepthOffsets_sat hEnvOk hBoundInit hga hgb hweq }
                let Kbound := depth + (Δ + 1) * rank + L
                have ihCall : ∀ (c' : PtrEqCand) (pvs' : List Fir.Val) (u₁ u₂ : Fir.Val),
                    c' ∈ cands →
                    pvs'.length = c'.prefixLen →
                    ValsOk cert arrEnc (cert.fn c'.fid).params (pvs' ++ [u₁, u₂]) →
                    FirValKeyEq u₁ u₂ →
                    ((c'.sccRank < c.sccRank ∧ (false = false → ctorDepth u₁ ≤ ctorDepth w₁ + Δ)) ∨
                     (c'.sccRank = c.sccRank ∧ depthOf false u₁ < depthOf false w₁)) →
                    ∃ k ci, (false = false → k ≤ Kbound) ∧
                      Fir.evalCall P k c'.fid (pvs' ++ [u₁, u₂]) = .ok (.ctor ci []) ∧ ci.key = c'.trueCtor := by
                  intro c' pvs' u₁ u₂ hc'mem hpvs' huws hueq hord
                  rcases hord with ⟨hltR, hdepU⟩ | ⟨heqR, hltD⟩
                  · have hltR' : c'.sccRank < rank := hrank ▸ hltR
                    obtain ⟨k, ci, hk, hcall, hkey⟩ :=
                      ihRank c'.sccRank hltR' (ctorDepth u₁) c' pvs' u₁ u₂ rfl rfl hc'mem hpvs' huws hueq
                    have hdu : ctorDepth u₁ ≤ depth + Δ := hdepth ▸ hdepU rfl
                    have hmul : (Δ + 1) * (c'.sccRank + 1) ≤ (Δ + 1) * rank :=
                      Nat.mul_le_mul_left (Δ + 1) hltR'
                    have hmulExp : (Δ + 1) * (c'.sccRank + 1) = (Δ + 1) * c'.sccRank + (Δ + 1) :=
                      Nat.mul_succ (Δ + 1) c'.sccRank
                    exact ⟨k, ci, fun _ => by omega, hcall, hkey⟩
                  · simp only [depthOf, Bool.false_eq_true, ↓reduceIte] at hltD
                    have hltD' : ctorDepth u₁ < depth := hdepth ▸ hltD
                    obtain ⟨k, ci, hk, hcall, hkey⟩ :=
                      ihDepth (ctorDepth u₁) hltD' c' pvs' u₁ u₂ (heqR.trans hrank) rfl hc'mem hpvs' huws hueq
                    exact ⟨k, ci, fun _ => by omega, hcall, hkey⟩
                have hbc2K : bc.2 ≤ Kbound := by omega
                obtain ⟨k, ci, hkb, hev, hkey⟩ :=
                  evalCode_refl_of_checkReflCodeAux (allowNatRec := false) (Δ := Δ) (Kbound := Kbound)
                    hchk ihCall _ [] _ fd.body bc ρ0 []
                    hcfAux hbc1 hbc2K hEnvOk hbodyOk hInitSat .nil
                have hlenCall : (pvs ++ [w₁, w₂]).length = fd.params.length := by
                  simp only [List.length_append, List.length_cons, List.length_nil,
                    hpvsLen, hparamsLen]
                refine ⟨k + 1, ci, Nat.add_le_add_right (hkb rfl) 1, ?_, hkey⟩
                rw [Fir.evalCall_of P (k + 1) hfun]
                simp only [Fir.callFun, hlenCall, ↓reduceIte, Sem.later]
                exact hev
        · cases hcfAux

/-- **Master Clocked Certified Reflexivity Theorem (`S3-5`)**:
if `checkReflEqProgramCtorBounded P cert cands = true` and `cand ∈ cands`, then calling
`cand.fid` on `pfxVals ++ [v₁, v₂]` terminates with `cand.trueCtor` within the statically
computable linear Fir clock budget `ptrSlopeOf P cert cands * ctorDepth v₁ + ptrSlackOf P cert cands`
(with `ptrSlopeOf = 1`, zero exponential blowup on trees/ADTs!). -/
theorem evalCall_refl_of_checkReflEq_clocked {P : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k ci,
      k ≤ ptrSlopeOf P cert cands * ctorDepth v₁ + ptrSlackOf P cert cands ∧
      Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
      ci.key = cand.trueCtor := by
  have hne : cands.isEmpty = false := by
    cases cands with
    | nil => cases hmem
    | cons _ _ => rfl
  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
    evalCall_refl_of_checkReflEq_clocked_exact hchk hrefl hmem hpfx hvs heq
  have hrankLe : cand.sccRank ≤ maxCandRank cands := le_maxCandRank hmem
  have hmul : ((ptrStatsOf P cert cands).1 + 1) * cand.sccRank ≤
      ((ptrStatsOf P cert cands).1 + 1) * maxCandRank cands :=
    Nat.mul_le_mul_left _ hrankLe
  refine ⟨k, ci, ?_, hcall, hkey⟩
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
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k ci,
      k ≤ (cands.length + 1) * ctorDepth v₁ + (cands.length + 1) ∧
      Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
      ci.key = cand.trueCtor := by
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
        exact hhdr.2
      · simp at hcf
  have hmaxLt : maxCandRank cands < cands.length := maxCandRank_lt_length hne hallRank
  have hneB : cands.isEmpty = false := by
    cases cands with
    | nil => cases hmem
    | cons _ _ => rfl
  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
    evalCall_refl_of_checkReflEq_clocked hchk hrefl hmem hpfx hvs heq
  simp only [ptrSlopeOf, ptrSlackOf, hneB, Bool.false_eq_true, ↓reduceIte, Nat.one_mul,
    hgain, Nat.zero_add] at hk
  have hmul : ctorDepth v₁ ≤ (cands.length + 1) * ctorDepth v₁ :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ⟨k, ci, by omega, hcall, hkey⟩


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
`CtorInfo` is literally `trueInfo` from `P.ctorInfo? cand.trueCtor = some trueInfo`. -/
theorem evalCall_refl_exact {P : Fir.Program} {cert : ShapeCert} {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hctors : programCtorsTableOk P = true)
    (hrefl : checkReflEqProgramCtorBounded P cert cands = true)
    {cand : PtrEqCand} (hmem : cand ∈ cands)
    {trueInfo : Fir.CtorInfo} (htrue : P.ctorInfo? cand.trueCtor = some trueInfo)
    (hneArr : cand.trueCtor ≠ .arr)
    {pfxVals : List Fir.Val} {v₁ v₂ : Fir.Val}
    (hpfx : pfxVals.length = cand.prefixLen)
    (hvs : ValsOk cert arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]))
    (hvsOk : ∀ v ∈ pfxVals ++ [v₁, v₂], FirValCtorsOk P v)
    (heq : FirValKeyEq v₁ v₂) :
    ∃ k, k ≤ ptrSlopeOf P cert cands * ctorDepth v₁ + ptrSlackOf P cert cands ∧
      Fir.evalCall P k cand.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor trueInfo []) := by
  obtain ⟨k, ci, hle, hev, hkey⟩ :=
    evalCall_refl_of_checkReflEq_clocked hchk hrefl hmem hpfx hvs heq
  have hok := evalCall_ctorsTableOk hctors hvsOk hev
  cases hok with | ctor hci _ =>
  rcases hci with harr | htbl
  · exact absurd (hkey.symm.trans harr) hneArr
  · rw [hkey, htrue] at htbl
    cases htbl
    exact ⟨k, hle, hev⟩

end IxCC.Cfg.Rc.PtrEq
