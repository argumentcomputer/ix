import IxCCAiur.PartialEvalClean
import IxCCAiur.PartialEvalValEq

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

/-! ## Section 4: `SValDenotes`, `EnvDenotes`, `reifySVal`, `matchPatSVal`, `freshPat`, `EvalLetsN` -/

section SValPure

variable {F : Type} [Field F]

mutual

/-- Denotation relating a compile-time `SVal` (in residual scope `locOpt`, heap `hOpt`)
to an original runtime value `vOrig` (in heap `hOrig`). Deferred `.ptr inner` values
dereference directly in `hOrig` with zero allocation required in `hOpt`! -/
def SValDenotes (hOpt hOrig : Heap F) (locOpt : Environment F Nat) :
    SVal → SourceValue F → Prop
  | .lit n, v => n < natLimit ∧ v = .field (n : F)
  | .subLit a b, v => a < b ∧ b < natLimit ∧ v = .field ((a : F) - (b : F))
  | .var y, v => ∃ vOpt, locOpt.find? (·.1 == y) = some (y, vOpt) ∧
      ValEq hOpt hOrig hOpt.length vOpt v
  | .tuple svs, v => ∃ vs, v = .tuple vs ∧ SValListDenotes hOpt hOrig locOpt svs vs
  | .array svs, v => ∃ vs, v = .tuple vs ∧ SValListDenotes hOpt hOrig locOpt svs vs
  | .ctor en c svs, v => ∃ vs, v = .construct (qualifyName en) c vs ∧
      SValListDenotes hOpt hOrig locOpt svs vs
  | .ptr inner, v => ∃ t a wOrig, v = .ptr t a ∧ hOrig[a]? = some wOrig ∧
      wOrig.type = t ∧ SValDenotes hOpt hOrig locOpt inner wOrig

def SValListDenotes (hOpt hOrig : Heap F) (locOpt : Environment F Nat) :
    List SVal → List (SourceValue F) → Prop
  | [], [] => True
  | sv :: svs, v :: vs => SValDenotes hOpt hOrig locOpt sv v ∧
      SValListDenotes hOpt hOrig locOpt svs vs
  | _, _ => False

end

theorem svalListDenotes_length_eq {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {svs : List SVal} {vs : List (SourceValue F)}
    (h : SValListDenotes hOpt hOrig locOpt svs vs) : svs.length = vs.length := by
  induction svs generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ _ ih =>
    cases vs with
    | nil => exact False.elim h
    | cons _ _ => exact congrArg Nat.succ (ih h.2)

theorem svalListDenotes_getElem?_some {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {svs : List SVal} {vs : List (SourceValue F)}
    (h : SValListDenotes hOpt hOrig locOpt svs vs) {i : Nat} {svi : SVal}
    (hi : svs[i]? = some svi) :
    ∃ vi, vs[i]? = some vi ∧ SValDenotes hOpt hOrig locOpt svi vi := by
  induction svs generalizing vs i with
  | nil => simp at hi
  | cons sv svs ih =>
    cases vs with
    | nil => exact False.elim h
    | cons v vs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
        subst hi; exact ⟨v, rfl, h.1⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact ih h.2 hi

mutual

theorem SValDenotes.lift {hOpt1 hOpt2 hOrig1 hOrig2 : Heap F}
    {locOpt1 locOpt2 : Environment F Nat} {c : Nat}
    (extOpt : Heap.Extends hOpt1 hOpt2) (extOrig : Heap.Extends hOrig1 hOrig2)
    (hloc : ∀ y, NotPEGe c y → locOpt2.find? (·.1 == y) = locOpt1.find? (·.1 == y)) :
    ∀ {sv : SVal} {v : SourceValue F},
      SValNotPEGe c sv →
      SValDenotes hOpt1 hOrig1 locOpt1 sv v →
      SValDenotes hOpt2 hOrig2 locOpt2 sv v
  | .lit _, _, _, h => h
  | .subLit _ _, _, _, h => h
  | .var y, _, hnot, ⟨vOpt, hf, hv⟩ =>
    ⟨vOpt, (hloc y hnot).trans hf, hv.mono_heaps extOpt extOrig⟩
  | .tuple _, _, hnot, ⟨vs, hv, hvs⟩ =>
    ⟨vs, hv, SValListDenotes.lift extOpt extOrig hloc hnot hvs⟩
  | .array _, _, hnot, ⟨vs, hv, hvs⟩ =>
    ⟨vs, hv, SValListDenotes.lift extOpt extOrig hloc hnot hvs⟩
  | .ctor _ _ _, _, hnot, ⟨vs, hv, hvs⟩ =>
    ⟨vs, hv, SValListDenotes.lift extOpt extOrig hloc hnot hvs⟩
  | .ptr inner, _, hnot, ⟨t, a, wOrig, hv, ha, hty, hw⟩ =>
    ⟨t, a, wOrig, hv, extOrig.getElem?_eq ha, hty,
      SValDenotes.lift extOpt extOrig hloc (sv := inner) hnot hw⟩

theorem SValListDenotes.lift {hOpt1 hOpt2 hOrig1 hOrig2 : Heap F}
    {locOpt1 locOpt2 : Environment F Nat} {c : Nat}
    (extOpt : Heap.Extends hOpt1 hOpt2) (extOrig : Heap.Extends hOrig1 hOrig2)
    (hloc : ∀ y, NotPEGe c y → locOpt2.find? (·.1 == y) = locOpt1.find? (·.1 == y)) :
    ∀ {svs : List SVal} {vs : List (SourceValue F)},
      SValListNotPEGe c svs →
      SValListDenotes hOpt1 hOrig1 locOpt1 svs vs →
      SValListDenotes hOpt2 hOrig2 locOpt2 svs vs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨hn1, hns⟩, ⟨h1, hs⟩ =>
    ⟨SValDenotes.lift extOpt extOrig hloc hn1 h1, SValListDenotes.lift extOpt extOrig hloc hns hs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => False.elim h

end

mutual

theorem SValDenotes.mono_heaps {hOpt1 hOpt2 hOrig1 hOrig2 : Heap F} {locOpt : Environment F Nat}
    (extOpt : Heap.Extends hOpt1 hOpt2) (extOrig : Heap.Extends hOrig1 hOrig2) :
    ∀ {sv : SVal} {v : SourceValue F},
      SValDenotes hOpt1 hOrig1 locOpt sv v → SValDenotes hOpt2 hOrig2 locOpt sv v
  | .lit _, _, h => h
  | .subLit _ _, _, h => h
  | .var _, _, ⟨vOpt, hf, hv⟩ => ⟨vOpt, hf, hv.mono_heaps extOpt extOrig⟩
  | .tuple _, _, ⟨vs, rfl, hvs⟩ => ⟨vs, rfl, SValListDenotes.mono_heaps extOpt extOrig hvs⟩
  | .array _, _, ⟨vs, rfl, hvs⟩ => ⟨vs, rfl, SValListDenotes.mono_heaps extOpt extOrig hvs⟩
  | .ctor _ _ _, _, ⟨vs, rfl, hvs⟩ => ⟨vs, rfl, SValListDenotes.mono_heaps extOpt extOrig hvs⟩
  | .ptr inner, _, ⟨t, a, wOrig, rfl, ha, hty, hw⟩ =>
    ⟨t, a, wOrig, rfl, extOrig.getElem?_eq ha, hty, SValDenotes.mono_heaps extOpt extOrig (sv := inner) hw⟩

theorem SValListDenotes.mono_heaps {hOpt1 hOpt2 hOrig1 hOrig2 : Heap F} {locOpt : Environment F Nat}
    (extOpt : Heap.Extends hOpt1 hOpt2) (extOrig : Heap.Extends hOrig1 hOrig2) :
    ∀ {svs : List SVal} {vs : List (SourceValue F)},
      SValListDenotes hOpt1 hOrig1 locOpt svs vs → SValListDenotes hOpt2 hOrig2 locOpt svs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hd, tl⟩ =>
    ⟨SValDenotes.mono_heaps extOpt extOrig hd, SValListDenotes.mono_heaps extOpt extOrig tl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

end

/-- Environment denotation: every lookup in `senv` denotes the corresponding lookup in `locOrig`. -/
def EnvDenotes (hOpt hOrig : Heap F) (locOpt : Environment F Nat)
    (senv : SEnv) (locOrig : Environment F Nat) : Prop :=
  ∀ x sv, senv.lookup x = some sv →
    ∃ vOrig, locOrig.find? (·.1 == x) = some (x, vOrig) ∧
      SValDenotes hOpt hOrig locOpt sv vOrig

theorem EnvDenotes.lift {hOpt1 hOpt2 hOrig1 hOrig2 : Heap F}
    {locOpt1 locOpt2 locOrig : Environment F Nat} {c : Nat} {senv : SEnv}
    (extOpt : Heap.Extends hOpt1 hOpt2) (extOrig : Heap.Extends hOrig1 hOrig2)
    (hloc : ∀ y, NotPEGe c y → locOpt2.find? (·.1 == y) = locOpt1.find? (·.1 == y))
    (hnot : SEnvNotPEGe c senv)
    (h : EnvDenotes hOpt1 hOrig1 locOpt1 senv locOrig) :
    EnvDenotes hOpt2 hOrig2 locOpt2 senv locOrig := by
  intro x sv hl
  obtain ⟨vOrig, hf, hsv⟩ := h x sv hl
  exact ⟨vOrig, hf, hsv.lift extOpt extOrig hloc (hnot.lookup hl)⟩

/-- Pointwise lockstep denotation between a static binding list `sbinds` and an original
runtime binding list `origBinds` with identical keys in identical order. -/
def BindsDenote (hOpt hOrig : Heap F) (locOpt : Environment F Nat) :
    SEnv → Environment F Nat → Prop
  | [], [] => True
  | (k1, sv) :: sbs, (k2, v) :: obs =>
      k1 = k2 ∧ SValDenotes hOpt hOrig locOpt sv v ∧ BindsDenote hOpt hOrig locOpt sbs obs
  | _, _ => False

theorem BindsDenote.append {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {s1 s2 : SEnv} {o1 o2 : Environment F Nat}
    (h1 : BindsDenote hOpt hOrig locOpt s1 o1) (h2 : BindsDenote hOpt hOrig locOpt s2 o2) :
    BindsDenote hOpt hOrig locOpt (s1 ++ s2) (o1 ++ o2) := by
  induction s1 generalizing o1 with
  | nil => cases o1 with | nil => exact h2 | cons _ _ => exact False.elim h1
  | cons p s1 ih =>
    cases o1 with
    | nil => exact False.elim h1
    | cons q o1 => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

theorem BindsDenote.extend_env {hOpt hOrig : Heap F} {locOpt locOrig : Environment F Nat}
    {sbinds senv : SEnv} {origBinds : Environment F Nat}
    (hb : BindsDenote hOpt hOrig locOpt sbinds origBinds)
    (he : EnvDenotes hOpt hOrig locOpt senv locOrig) :
    EnvDenotes hOpt hOrig locOpt (sbinds ++ senv) (origBinds ++ locOrig) := by
  intro x sv hl
  induction sbinds generalizing origBinds with
  | nil =>
    cases origBinds with
    | nil => exact he x sv hl
    | cons _ _ => exact False.elim hb
  | cons p sbs ih =>
    rcases p with ⟨k1, sv1⟩
    cases origBinds with
    | nil => exact False.elim hb
    | cons q obs =>
      rcases q with ⟨k2, v2⟩
      obtain ⟨rfl, hsv1, hbtl⟩ := hb
      simp only [List.cons_append, List.lookup, List.find?] at hl ⊢
      cases hkx : (x == k1) with
      | true =>
        rw [hkx] at hl; simp only [Option.some.injEq] at hl; subst hl
        have hxk : k1 = x := (beq_iff_eq.mp hkx).symm
        subst hxk
        simp only [beq_self_eq_true]
        exact ⟨v2, rfl, hsv1⟩
      | false =>
        rw [hkx] at hl
        have hkx' : (k1 == x) = false := by
          cases h2 : (k1 == x) with
          | false => rfl
          | true => rw [beq_iff_eq.mp h2, beq_self_eq_true] at hkx; cases hkx
        rw [hkx']
        exact ih hbtl hl

theorem envDenotes_zip {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {ks : List String} {svs : List SVal} {vs : List (SourceValue F)}
    (h : SValListDenotes hOpt hOrig locOpt svs vs) :
    EnvDenotes hOpt hOrig locOpt (ks.zip svs) (ks.zip vs) := by
  have hb : BindsDenote hOpt hOrig locOpt (ks.zip svs) (ks.zip vs) := by
    induction ks generalizing svs vs with
    | nil => trivial
    | cons k ks ih =>
      cases svs with
      | nil => cases vs with | nil => trivial | cons _ _ => exact False.elim h
      | cons sv svs =>
        cases vs with
        | nil => exact False.elim h
        | cons v vs => exact ⟨rfl, h.1, ih h.2⟩
  have hempty : EnvDenotes hOpt hOrig locOpt [] [] := fun _ _ hl => by cases hl
  simpa only [List.append_nil] using hb.extend_env hempty

theorem envDenotes_init {hOpt hOrig : Heap F}
    {ks : List String} {argsOpt argsOrig : List (SourceValue F)}
    (hv : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (hlen : ks.length = argsOpt.length) :
    EnvDenotes hOpt hOrig (ks.zip argsOpt) (ks.map fun p => (p, SVal.var p)) (ks.zip argsOrig) := by
  intro x sv hl
  have hfind : ∀ (ls : List String) (a1 a2 : List (SourceValue F)),
      ValEqList hOpt hOrig hOpt.length a1 a2 → ls.length = a1.length →
      (ls.map fun p => (p, SVal.var p)).lookup x = some sv →
      ∃ vOpt vOrig,
        (ls.zip a1).find? (·.1 == x) = some (x, vOpt) ∧
        (ls.zip a2).find? (·.1 == x) = some (x, vOrig) ∧
        sv = .var x ∧ ValEq hOpt hOrig hOpt.length vOpt vOrig := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ hl'; cases hl'
    | cons k ks ih =>
      intro a1 a2 ha hl1 hl'
      cases a1 with
      | nil => cases hl1
      | cons v1 a1 =>
        cases a2 with
        | nil => simp [ValEqList] at ha
        | cons v2 a2 =>
          rw [ValEqList] at ha
          simp only [List.map_cons, List.lookup] at hl'
          simp only [List.zip_cons_cons, List.find?]
          cases hxk : (x == k) with
          | true =>
            rw [hxk] at hl'; simp only [Option.some.injEq] at hl'
            have heq : x = k := beq_iff_eq.mp hxk
            subst heq; subst hl'
            rw [beq_self_eq_true]
            exact ⟨v1, v2, rfl, rfl, rfl, ha.1⟩
          | false =>
            rw [hxk] at hl'
            have hkx : (k == x) = false := by
              cases h2 : (k == x) with
              | false => rfl
              | true => rw [beq_iff_eq.mp h2, beq_self_eq_true] at hxk; cases hxk
            rw [hkx]
            exact ih a1 a2 ha.2 (Nat.succ.inj hl1) hl'
  obtain ⟨vOpt, vOrig, hf1, hf2, rfl, hveq⟩ := hfind ks argsOpt argsOrig hv hlen hl
  exact ⟨vOrig, hf2, vOpt, hf1, hveq⟩

end SValPure


end IxCC.AiurBackend.PartialEvalProof
