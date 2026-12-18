module

public import IxCK.Kernel.Verify.Inductives.NestCallSyn
import IxCK.Kernel.Verify.Inductives.HoleImg

public section

/-!
# A call's callee against the walk's normal form of its field

K.53′ says (`k53_want`), up to erasure, that the called field's recorded
normal form (read back, opened at the rule's fields) is the field's
telescope over the callee's container, at the leaf's own levels and
parameters (which match the callee's class) and the callee's index
arguments — call that the callee's major type below.  The recorded normal form is the walk's own
(`targetPiDomsWith_close`), so, with ONE parallel substitution
`callSubst` (parameters kept, every hole to the application it stands
for, the earlier
fields to the rule's, the telescope's variables moved from the walk's
depth to the rule's), the callee's telescope is the walk's field
telescope substituted and its major the walk's leaf substituted
(`callTie`). The `…M` forms keep the lets' metadata (`Expr.ErasedEqM`), which the
class match's comparison sees.
-/

namespace Ix.Kernel

variable {md : Mode}

/-- Erasure equality with the lets' metadata kept is transitive. -/
theorem Expr.ErasedEqM.trans : ∀ {a b c : Expr md}, Expr.ErasedEqM a b → Expr.ErasedEqM b c →
    Expr.ErasedEqM a c := by
  intro a
  induction a with
  | app f x ihf ihx =>
    intro b c h1 h2
    cases b <;> simp only [Expr.ErasedEqM] at h1
    cases c <;> simp only [Expr.ErasedEqM] at h2 ⊢
    exact ⟨ihf h1.1 h2.1, ihx h1.2 h2.2⟩
  | lam t x m iht ihx =>
    intro b c h1 h2
    cases b <;> simp only [Expr.ErasedEqM] at h1
    cases c <;> simp only [Expr.ErasedEqM] at h2 ⊢
    exact ⟨h1.1.trans h2.1, iht h1.2.1 h2.2.1, ihx h1.2.2 h2.2.2⟩
  | forallE t x m iht ihx =>
    intro b c h1 h2
    cases b <;> simp only [Expr.ErasedEqM] at h1
    cases c <;> simp only [Expr.ErasedEqM] at h2 ⊢
    exact ⟨h1.1.trans h2.1, iht h1.2.1 h2.2.1, ihx h1.2.2 h2.2.2⟩
  | letE t v x l iht ihv ihx =>
    intro b c h1 h2
    cases b <;> simp only [Expr.ErasedEqM] at h1
    cases c <;> simp only [Expr.ErasedEqM] at h2 ⊢
    exact ⟨h1.1.trans h2.1, iht h1.2.1 h2.2.1, ihv h1.2.2.1 h2.2.2.1, ihx h1.2.2.2 h2.2.2.2⟩
  | proj s i x ih =>
    intro b c h1 h2
    cases b <;> simp only [Expr.ErasedEqM] at h1
    cases c <;> simp only [Expr.ErasedEqM] at h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, ih h1.2.2 h2.2.2⟩
  | _ =>
    intro b c h1 h2
    cases b <;> simp only [Expr.ErasedEqM] at h1
    cases c <;> simp only [Expr.ErasedEqM] at h2 ⊢
    first
    | exact h1.trans h2
    | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

namespace Expr

/-- `replaceFVars_erasedEq_substFvars` with the lets' metadata kept. -/
theorem replaceFVars_erasedEqM_substFvars {g : Nat → Option (Expr md)} {b D : Nat}
    {s : Nat → (Expr md)}
    (hs : ∀ v, v < b → ∀ ty, ErasedEqM ((g v).getD (.fvar v ty)) (s v)) :
    ∀ (X : (Expr md)), X.fvarsBelow b → ErasedEqM (X.replaceFVars g) (substFvars b D s X) := by
  intro X
  induction X with
  | fvar i ty _ =>
    intro h
    simp only [fvarsBelow] at h
    simp only [replaceFVars, substFvars, if_pos h]
    exact hs i h ty
  | app f a ihf iha =>
    intro h; exact ⟨ihf h.1, iha h.2⟩
  | lam t body m iht ihb =>
    intro h; exact ⟨rfl, iht h.1, ihb h.2⟩
  | forallE t body m iht ihb =>
    intro h; exact ⟨rfl, iht h.1, ihb h.2⟩
  | letE t v body _ iht ihv ihb =>
    intro h; exact ⟨rfl, iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj n i e ih =>
    intro h; exact ⟨rfl, rfl, ih h⟩
  | _ => intro _; exact ErasedEqM.rfl _

/-- `ErasedEq.mkPisOf_inv` with the lets' metadata kept. -/
theorem ErasedEqM.mkPisOf_inv :
    ∀ {tele tele' : List ((Expr md) × BinderMeta)} {X X' : (Expr md)}, tele.length = tele'.length →
      ErasedEqM (Expr.mkPisOf tele X) (Expr.mkPisOf tele' X') →
      (∀ (l : Nat) (p p' : (Expr md) × BinderMeta), tele[l]? = some p → tele'[l]? = some p' →
        p.2 = p'.2 ∧ ErasedEqM p.1 p'.1) ∧ ErasedEqM X X'
  | [], [], _, _, _, h => ⟨fun l p p' hp _ => by simp at hp, h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | (t, bm) :: r, (t', bm') :: r', X, X', hl, h => by
    simp only [Expr.mkPisOf, ErasedEqM] at h
    obtain ⟨hm, ht, hr⟩ := h
    obtain ⟨hall, hX⟩ := ErasedEqM.mkPisOf_inv (by simpa using hl) hr
    refine ⟨fun l p p' hp hp' => ?_, hX⟩
    cases l with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hp'
      subst hp; subst hp'
      exact ⟨hm, ht⟩
    | succ l => exact hall l p p' (by simpa using hp) (by simpa using hp')

end Expr

end Ix.Kernel

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel (Env Expr Name Level NestCtx NestHole BinderMeta nestHoleImg extendF)

/-- **The one substitution** of a field's walk variables below the field
(`b = hiAt |prog| + i`): the block's parameters kept, each hole to the
application it stands for (`nestHoleImg`), the earlier fields to the
rule's `fvsF`. -/
@[expose] def callSubst (ctx : (NestCtx md)) (prog : List (NestHole md)) (fvsF : List (Expr md)) : Nat → (Expr md) :=
  fun v => if v < ctx.nP then .fvar v (.sort .zero)
    else if v < ctx.hiAt prog.length then (nestHoleImg ctx prog v).getD default
    else (fvsF[v - ctx.hiAt prog.length]?).getD default

/-- **The recorded field, as the one substitution**: the `i`-th opened
domain of the read-back telescope is the walk's normal form substituted,
up to erasure. -/
theorem dom_erasedEq_callSubst {ctx : (NestCtx md)} {prog : List (NestHole md)} {fvsF : List (Expr md)} {i B : Nat}
    (hi : i ≤ fvsF.length) {nd : (Expr md)} (hnd : nd.fvarsBelow (ctx.hiAt prog.length + i)) :
    Expr.ErasedEq (nd.replaceFVars (extendF (nestHoleImg ctx prog) (ctx.hiAt prog.length)
        (fvsF.take i)))
      (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) nd) := by
  refine Expr.replaceFVars_erasedEq_substFvars (fun v hv ty => ?_) nd hnd
  simp only [extendF, callSubst, List.length_take, Nat.min_eq_left hi]
  by_cases h1 : v < ctx.nP
  · rw [if_neg (by simp [NestCtx.hiAt] at *; omega), Ix.Kernel.nestHoleImg_lt_nP h1, if_pos h1]
    simp [Expr.ErasedEq]
  · rw [if_neg h1]
    by_cases h2 : v < ctx.hiAt prog.length
    · rw [if_neg (by omega), if_pos h2]
      obtain ⟨e, hc⟩ := Ix.Kernel.nestHoleImg_hole (prog := prog) (by omega) h2
      rw [hc]
      exact Expr.ErasedEq.rfl _
    · rw [if_pos ⟨by omega, hv⟩, if_neg h2, List.getElem?_take_of_lt (by omega)]
      have hl : v - ctx.hiAt prog.length < fvsF.length := by omega
      rw [List.getElem?_eq_getElem hl]
      exact Expr.ErasedEq.rfl _

/-! ## Towers of one length -/

/-- A term that is no `∀`. -/
@[expose] def NotPi (e : (Expr md)) : Prop := ∀ a b bm, e ≠ .forallE a b bm

theorem ErasedEq.notPi {x y : (Expr md)} (h : Expr.ErasedEq x y) (hy : NotPi y) : NotPi x := by
  intro a b bm hx
  subst hx
  cases y with
  | forallE a' b' bm' => exact hy a' b' bm' rfl
  | _ => simp [Expr.ErasedEq] at h

/-- **Erasure-equal towers over non-`∀` bodies have one length.** -/
theorem mkPisOf_length_of_erasedEq :
    ∀ {t1 t2 : List ((Expr md) × BinderMeta)} {X1 X2 : (Expr md)}, NotPi X1 → NotPi X2 →
      Expr.ErasedEq (Expr.mkPisOf t1 X1) (Expr.mkPisOf t2 X2) → t1.length = t2.length
  | [], [], _, _, _, _, _ => rfl
  | [], (a, bm) :: r, X1, X2, h1, _, h => by
    simp only [Expr.mkPisOf] at h
    cases X1 with
    | forallE a1 b1 m1 => exact (h1 a1 b1 m1 rfl).elim
    | _ => simp [Expr.ErasedEq] at h
  | (a, bm) :: r, [], X1, X2, _, h2, h => by
    simp only [Expr.mkPisOf] at h
    cases X2 with
    | forallE a1 b1 m1 => exact (h2 a1 b1 m1 rfl).elim
    | _ => simp [Expr.ErasedEq] at h
  | (a, bm) :: r, (a', bm') :: r', X1, X2, h1, h2, h => by
    simp only [Expr.mkPisOf, Expr.ErasedEq] at h
    simp [mkPisOf_length_of_erasedEq h1 h2 h.2.2]

theorem callSubst_notPi {ctx : (NestCtx md)} {prog : List (NestHole md)} {fvsF : List (Expr md)}
    (hfv : ∀ x ∈ fvsF, ∃ j ty, x = .fvar j ty) {i : Nat} (hi : i ≤ fvsF.length) {v : Nat}
    (hv : v < ctx.hiAt prog.length + i) : NotPi (callSubst ctx prog fvsF v) := by
  intro a b bm h
  simp only [callSubst] at h
  split at h
  · exact nomatch h
  · split at h
    · rename_i h1 h2
      obtain ⟨e, hc⟩ := Ix.Kernel.nestHoleImg_hole (prog := prog) (by omega) h2
      obtain ⟨c, us, args, rfl⟩ := Ix.Kernel.nestHoleImg_spine hc
      rw [hc, Option.getD_some] at h
      exact Ix.Kernel.Expr.mkAppN_ne_forallE args (f := .const c us) (fun _ _ _ h' => nomatch h') a b bm h
    · rename_i h2
      have hl : v - ctx.hiAt prog.length < fvsF.length := by omega
      rw [List.getElem?_eq_getElem hl, Option.getD_some] at h
      obtain ⟨j, ty, hj⟩ := hfv _ (List.getElem_mem hl)
      rw [hj] at h; exact nomatch h

theorem substFvars_notPi {b D : Nat} {s : Nat → (Expr md)} (hs : ∀ v, v < b → NotPi (s v)) {X : (Expr md)}
    (hX : NotPi X) : NotPi (Expr.substFvars b D s X) := by
  intro a c bm h
  cases X with
  | forallE a' b' bm' => exact hX a' b' bm' rfl
  | fvar v ty =>
    by_cases hv : v < b
    · rw [Expr.substFvars_fvar_lt hv] at h; exact hs v hv a c bm h
    · rw [Expr.substFvars_fvar_ge (by omega)] at h; exact nomatch h
  | _ => simp [Expr.substFvars] at h

/-- **THE TIE**: a call's callee major under its telescope, erasure-equal
to the recorded normal form of its field (K.53′ at the walk's own normal
form, `targetPiDomsWith_close`), is the walk's field tower substituted by
`callSubst`: one telescope length, each domain the walk's substituted, the
major the walk's leaf substituted. -/
theorem callTie {ctx : (NestCtx md)} {prog : List (NestHole md)} {fvsF : List (Expr md)} {i B : Nat}
    (hfv : ∀ x ∈ fvsF, ∃ j ty, x = .fvar j ty) (hi : i ≤ fvsF.length) {nd : (Expr md)}
    (hnd : nd.fvarsBelow (ctx.hiAt prog.length + i))
    {tele teleW : List ((Expr md) × BinderMeta)} {majDom leafC : (Expr md)}
    (hK : Expr.ErasedEq (nd.replaceFVars (extendF (nestHoleImg ctx prog) (ctx.hiAt prog.length)
      (fvsF.take i))) (Expr.mkPisOf tele majDom))
    (hshape : nd = Expr.mkPisOf teleW leafC) (hmaj : NotPi majDom) (hleaf : NotPi leafC) :
    tele.length = teleW.length ∧
    (∀ (l : Nat) (p p' : (Expr md) × BinderMeta), tele[l]? = some p → teleW[l]? = some p' →
      p.2 = p'.2 ∧ Expr.ErasedEq p.1
        (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) p'.1)) ∧
    Expr.ErasedEq majDom
      (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) leafC) := by
  have h1 := (Expr.ErasedEq.symm hK).trans (dom_erasedEq_callSubst (B := B) hi hnd)
  rw [hshape, Expr.substFvars_mkPisOf] at h1
  have hNP := substFvars_notPi (b := ctx.hiAt prog.length + i) (D := B)
    (fun v hv => callSubst_notPi hfv hi hv) hleaf
  have hlen := mkPisOf_length_of_erasedEq hmaj hNP h1
  rw [List.length_map] at hlen
  obtain ⟨hall, hX⟩ := Expr.ErasedEq.mkPisOf_inv (by simpa using hlen) h1
  refine ⟨hlen, fun l p p' hp hp' => ?_, hX⟩
  have := hall l p (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) p'.1,
    p'.2) hp (by simp [hp'])
  exact this

/-- `dom_erasedEq_callSubst` with the lets' metadata kept. -/
theorem dom_erasedEqM_callSubst {ctx : (NestCtx md)} {prog : List (NestHole md)}
    {fvsF : List (Expr md)} {i B : Nat}
    (hi : i ≤ fvsF.length) {nd : (Expr md)} (hnd : nd.fvarsBelow (ctx.hiAt prog.length + i)) :
    Expr.ErasedEqM (nd.replaceFVars (extendF (nestHoleImg ctx prog) (ctx.hiAt prog.length)
        (fvsF.take i)))
      (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) nd) := by
  refine Expr.replaceFVars_erasedEqM_substFvars (fun v hv ty => ?_) nd hnd
  simp only [extendF, callSubst, List.length_take, Nat.min_eq_left hi]
  by_cases h1 : v < ctx.nP
  · rw [if_neg (by simp [NestCtx.hiAt] at *; omega), Ix.Kernel.nestHoleImg_lt_nP h1, if_pos h1]
    simp [Expr.ErasedEqM]
  · rw [if_neg h1]
    by_cases h2 : v < ctx.hiAt prog.length
    · rw [if_neg (by omega), if_pos h2]
      obtain ⟨e, hc⟩ := Ix.Kernel.nestHoleImg_hole (prog := prog) (by omega) h2
      rw [hc]
      exact Expr.ErasedEqM.rfl _
    · rw [if_pos ⟨by omega, hv⟩, if_neg h2, List.getElem?_take_of_lt (by omega)]
      have hl : v - ctx.hiAt prog.length < fvsF.length := by omega
      rw [List.getElem?_eq_getElem hl]
      exact Expr.ErasedEqM.rfl _

/-- `callTie` with the lets' metadata kept. -/
theorem callTieM {ctx : (NestCtx md)} {prog : List (NestHole md)} {fvsF : List (Expr md)} {i B : Nat}
    (hfv : ∀ x ∈ fvsF, ∃ j ty, x = .fvar j ty) (hi : i ≤ fvsF.length) {nd : (Expr md)}
    (hnd : nd.fvarsBelow (ctx.hiAt prog.length + i))
    {tele teleW : List ((Expr md) × BinderMeta)} {majDom leafC : (Expr md)}
    (hK : Expr.ErasedEqM (nd.replaceFVars (extendF (nestHoleImg ctx prog) (ctx.hiAt prog.length)
      (fvsF.take i))) (Expr.mkPisOf tele majDom))
    (hshape : nd = Expr.mkPisOf teleW leafC) (hmaj : NotPi majDom) (hleaf : NotPi leafC) :
    tele.length = teleW.length ∧
    (∀ (l : Nat) (p p' : (Expr md) × BinderMeta), tele[l]? = some p → teleW[l]? = some p' →
      p.2 = p'.2 ∧ Expr.ErasedEqM p.1
        (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) p'.1)) ∧
    Expr.ErasedEqM majDom
      (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) leafC) := by
  have h1 := (Expr.ErasedEqM.symm hK).trans (dom_erasedEqM_callSubst (B := B) hi hnd)
  rw [hshape, Expr.substFvars_mkPisOf] at h1
  have hNP := substFvars_notPi (b := ctx.hiAt prog.length + i) (D := B)
    (fun v hv => callSubst_notPi hfv hi hv) hleaf
  have hlen := mkPisOf_length_of_erasedEq hmaj hNP h1.toErasedEq
  rw [List.length_map] at hlen
  obtain ⟨hall, hX⟩ := Expr.ErasedEqM.mkPisOf_inv (by simpa using hlen) h1
  refine ⟨hlen, fun l p p' hp hp' => ?_, hX⟩
  exact hall l p (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) p'.1,
    p'.2) hp (by simp [hp'])

end Ix.Kernel.Model
