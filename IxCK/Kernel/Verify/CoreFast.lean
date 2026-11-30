module

public import IxCK.Kernel.Checker.CoreFast
public import IxCK.Kernel.Verify.LevelFast
public import IxCK.Kernel.Verify.PrimOps
public import IxCK.Kernel.Rules.Derived
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Rules.Annot

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Soundness of `CoreFast` (`3.3`)

Proves that every accepting run of the direct first-order, fuel-erasure-ready,
`FinalTrie`-indexed core (`IxCK/Kernel/Checker/CoreFast.lean`) produces a
derivation in `Rules.{Red,Infer,DefEq,Annot}` under `EnvAgree final limit env`
and `StoreClosed env`.

Closed-subterm `depth := 0` rebasing (`!e.hasFvar`) is discharged directly
from `Rules.Transport.{Red,Infer,DefEq}.lift` and `Rules.Annot.lift`.
-/

namespace Ix.Kernel

open Ix.Kernel.Rules

/-! ## Closed-subterm `!hasFvar` and lifting lemmas -/

private theorem not_eq_true_imp_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact nomatch h

private def fvarsLt (d : Nat) : Expr md → Prop
  | .bvar _ | .sort _ | .const .. | .lit _ => True
  | .fvar idx _ => idx < d
  | .app f a => fvarsLt d f ∧ fvarsLt d a
  | .lam ty body _ | .forallE ty body _ => fvarsLt d ty ∧ fvarsLt d body
  | .letE ty val body _ => fvarsLt d ty ∧ fvarsLt d val ∧ fvarsLt d body
  | .proj _ _ e => fvarsLt d e

private theorem fvarsLt_of_hasFvar_false :
    ∀ {e : Expr md}, e.hasFvar = false → fvarsLt 0 e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ => intro h; exact nomatch h
  | app f a ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe =>
    intro h; exact ihe h

private theorem hasFvar_false_of_fvarsLt_zero :
    ∀ {e : Expr md}, fvarsLt 0 e → e.hasFvar = false := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx _ => intro h; exact absurd h (Nat.not_lt_zero idx)
  | app f a ihf iha =>
    intro ⟨hf, ha⟩; simp only [Expr.hasFvar, ihf hf, iha ha]; rfl
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro ⟨ht, hb⟩; simp only [Expr.hasFvar, iht ht, ihb hb]; rfl
  | letE ty v b _ iht ihv ihb =>
    intro ⟨ht, hv, hb⟩; simp only [Expr.hasFvar, iht ht, ihv hv, ihb hb]; rfl
  | proj _ _ e ihe =>
    intro he; exact ihe he

private theorem fvarsLt_mono {d d' : Nat} (hle : d ≤ d') :
    ∀ {e : Expr md}, fvarsLt d e → fvarsLt d' e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ => intro h; exact Nat.lt_of_lt_of_le h hle
  | app _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ _ iht ihv ihb => intro ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | proj _ _ _ ihe => intro he; exact ihe he

private theorem fvarsLt_instantiate1 {d : Nat} {v : Expr md} (hv : fvarsLt d v) :
    ∀ (e : Expr md) (k : Nat), fvarsLt d e → fvarsLt d (e.instantiate1 v k) := by
  intro e
  induction e with
  | bvar _ =>
    intro k _
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | fvar _ _ => intro _ h; exact h
  | sort _ | const _ _ | lit _ => intro _ _; trivial
  | app _ _ ihf iha => intro k ⟨hf, ha⟩; exact ⟨ihf k hf, iha k ha⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro k ⟨ht, hb⟩; exact ⟨iht k ht, ihb (k + 1) hb⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro k ⟨ht, hv', hb⟩; exact ⟨iht k ht, ihv k hv', ihb (k + 1) hb⟩
  | proj _ _ _ ihe => intro k he; exact ihe k he

private theorem fvarsLt_abstract1 {d : Nat} :
    ∀ (e : Expr md) (k : Nat), fvarsLt (d + 1) e → fvarsLt d (e.abstract1 d k) := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
  | fvar idx _ =>
    intro k h
    dsimp only [fvarsLt] at h
    simp only [Expr.abstract1]
    split
    · trivial
    · rename_i hne
      show idx < d; omega
  | app _ _ ihf iha => intro k ⟨hf, ha⟩; exact ⟨ihf k hf, iha k ha⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro k ⟨ht, hb⟩; exact ⟨iht k ht, ihb (k + 1) hb⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro k ⟨ht, hv, hb⟩; exact ⟨iht k ht, ihv k hv, ihb (k + 1) hb⟩
  | proj _ _ _ ihe => intro k he; exact ihe k he

private theorem annot_fvarsLt {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    fvarsLt d e → fvarsLt d e' := by
  induction h with
  | bvar | fvar _ | sort | const | lit => exact id
  | app _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | forallE _ _ ihty ihbody =>
    intro ⟨ht, hb⟩
    refine ⟨ihty ht, fvarsLt_abstract1 _ 0 (ihbody ?_)⟩
    refine fvarsLt_instantiate1 ?_ _ 0 (fvarsLt_mono (Nat.le_succ _) hb)
    exact Nat.lt_succ_self _
  | lam _ _ ihty ihbody =>
    intro ⟨ht, hb⟩
    refine ⟨ihty ht, fvarsLt_abstract1 _ 0 (ihbody ?_)⟩
    refine fvarsLt_instantiate1 ?_ _ 0 (fvarsLt_mono (Nat.le_succ _) hb)
    exact Nat.lt_succ_self _
  | proj _ ih => exact ih
  | letE _ ih =>
    intro ⟨_, hv, hb⟩
    exact ih (fvarsLt_instantiate1 hv _ 0 hb)

private theorem annot_hasFvar_false_core {e e' : Expr md} (h : Rules.Annot 0 e e')
    (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  hasFvar_false_of_fvarsLt_zero (annot_fvarsLt h (fvarsLt_of_hasFvar_false hfv))

theorem annot_lift {g : Nat} :
    ∀ {d : Nat} {e e' : Expr md},
      Rules.Annot d e e' →
      Rules.Annot (d + g) (e.renFV (· + g)) (e'.renFV (· + g))
  | _, _, _, .bvar => .bvar
  | _, _, _, .fvar hlt => .fvar (Nat.add_lt_add_right hlt g)
  | _, _, _, .sort => .sort
  | _, _, _, .const => .const
  | _, _, _, .lit => .lit
  | _, _, _, .app hf ha => .app (annot_lift hf) (annot_lift ha)
  | d, _, _, .forallE hty hb => by
    have hty' := annot_lift (g := g) hty
    have hb' := annot_lift (g := g) hb
    rw [Expr.renFV_instantiate1] at hb'
    have h1 : d + 1 + g = d + g + 1 := by omega
    rw [h1] at hb'
    simp only [Expr.renFV]
    rw [Expr.renFV_abstract1 (fun h => Nat.add_right_cancel h)]
    exact .forallE hty' hb'
  | d, _, _, .lam hty hb => by
    have hty' := annot_lift (g := g) hty
    have hb' := annot_lift (g := g) hb
    rw [Expr.renFV_instantiate1] at hb'
    have h1 : d + 1 + g = d + g + 1 := by omega
    rw [h1] at hb'
    simp only [Expr.renFV]
    rw [Expr.renFV_abstract1 (fun h => Nat.add_right_cancel h)]
    exact .lam hty' hb'
  | _, _, _, .proj he => .proj (annot_lift he)
  | _, _, _, .letE hb => by
    have hb' := annot_lift (g := g) hb
    rw [Expr.renFV_instantiate1] at hb'
    exact .letE hb'

private theorem red_lift_closed {env : Env md} (hSC : StoreClosed env) {depth : Nat}
    {e out : Expr md} (he : e.hasFvar = false) (ho : out.hasFvar = false)
    (h : Red env 0 e out) : Red env depth e out := by
  have hl := Red.lift (EnvExt.refl env) hSC (p := 0) (g := depth) h
  rw [Nat.zero_add, Expr.renFV_of_not_hasFvar he, Expr.renFV_of_not_hasFvar ho] at hl
  exact hl

private theorem infer_lift_closed {env : Env md} (hSC : StoreClosed env) {gr : Grade}
    {depth : Nat} {e out : Expr md} (he : e.hasFvar = false) (ho : out.hasFvar = false)
    (h : Infer env gr 0 e out) : Infer env gr depth e out := by
  have hl := Infer.lift (EnvExt.refl env) hSC (p := 0) (g := depth) h
  rw [Nat.zero_add, Expr.renFV_of_not_hasFvar he, Expr.renFV_of_not_hasFvar ho] at hl
  exact hl

private theorem defeq_lift_closed {env : Env md} (hSC : StoreClosed env) {depth : Nat}
    {a b : Expr md} (ha : a.hasFvar = false) (hb : b.hasFvar = false)
    (h : DefEq env 0 a b) : DefEq env depth a b := by
  have hl := DefEq.lift (EnvExt.refl env) hSC (p := 0) (g := depth) h
  rw [Nat.zero_add, Expr.renFV_of_not_hasFvar ha, Expr.renFV_of_not_hasFvar hb] at hl
  exact hl

private theorem annot_lift_closed {depth : Nat} {e out : Expr md}
    (he : e.hasFvar = false) (h : Rules.Annot 0 e out) :
    Rules.Annot depth e out := by
  have ho := annot_hasFvar_false_core h he
  have hl := annot_lift (g := depth) h
  rw [Nat.zero_add, Expr.renFV_of_not_hasFvar he, Expr.renFV_of_not_hasFvar ho] at hl
  exact hl

private theorem renFV_lift_of_fvarsLtDeep {p g : Nat} :
    ∀ {e : Expr md}, FvarsLtDeep p e →
      e.renFV (fun i => if i < p then i else i + g) = e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx ty ih =>
    intro ⟨hlt, hty⟩
    show Expr.fvar (if idx < p then idx else idx + g) (ty.renFV _) = _
    rw [if_pos hlt, ih hty]
  | app f a ihf iha => intro ⟨hf, ha⟩; simp only [Expr.renFV, ihf hf, iha ha]
  | lam ty b _ iht ihb => intro ⟨ht, hb⟩; simp only [Expr.renFV, iht ht, ihb hb]
  | forallE ty b _ iht ihb => intro ⟨ht, hb⟩; simp only [Expr.renFV, iht ht, ihb hb]
  | letE ty v b _ iht ihv ihb => intro ⟨ht, hv, hb⟩; simp only [Expr.renFV, iht ht, ihv hv, ihb hb]
  | proj _ _ sub ihs => intro hs; simp only [Expr.renFV, ihs hs]

private theorem red_lift_open {env : Env md} (hSC : StoreClosed env) {p depth : Nat}
    (hle : p ≤ depth) {e out : Expr md} (he : FvarsLtDeep p e) (ho : FvarsLtDeep p out)
    (h : Red env p e out) : Red env depth e out := by
  have hl := Red.lift (EnvExt.refl env) hSC (p := p) (g := depth - p) h
  rw [Nat.add_sub_cancel' hle, renFV_lift_of_fvarsLtDeep he, renFV_lift_of_fvarsLtDeep ho] at hl
  exact hl

private theorem infer_lift_open {env : Env md} (hSC : StoreClosed env) {gr : Grade}
    {p depth : Nat} (hle : p ≤ depth) {e out : Expr md}
    (he : FvarsLtDeep p e) (ho : FvarsLtDeep p out)
    (h : Infer env gr p e out) : Infer env gr depth e out := by
  have hl := Infer.lift (EnvExt.refl env) hSC (p := p) (g := depth - p) h
  rw [Nat.add_sub_cancel' hle, renFV_lift_of_fvarsLtDeep he, renFV_lift_of_fvarsLtDeep ho] at hl
  exact hl

private theorem defeq_lift_open {env : Env md} (hSC : StoreClosed env) {p depth : Nat}
    (hle : p ≤ depth) {a b : Expr md} (ha : FvarsLtDeep p a) (hb : FvarsLtDeep p b)
    (h : DefEq env p a b) : DefEq env depth a b := by
  have hl := DefEq.lift (EnvExt.refl env) hSC (p := p) (g := depth - p) h
  rw [Nat.add_sub_cancel' hle, renFV_lift_of_fvarsLtDeep ha, renFV_lift_of_fvarsLtDeep hb] at hl
  exact hl

private theorem liftFn_inj {p g : Nat} {x y : Nat}
    (h : (if x < p then x else x + g) = (if y < p then y else y + g)) : x = y := by
  by_cases hx : x < p <;> by_cases hy : y < p <;> simp [hx, hy] at h <;> omega

theorem annot_lift_open {p g : Nat} {d : Nat} {e e' : Expr md}
    (h : Rules.Annot d e e') : p ≤ d →
    Rules.Annot (d + g) (e.renFV (fun i => if i < p then i else i + g))
      (e'.renFV (fun i => if i < p then i else i + g)) := by
  induction h with
  | bvar => intro _; exact .bvar
  | @fvar _ idx _ hlt =>
    intro _
    simp only [Expr.renFV]
    by_cases hip : idx < p
    · rw [if_pos hip]; exact .fvar (by omega)
    · rw [if_neg hip]; exact .fvar (by omega)
  | sort => intro _; exact .sort
  | const => intro _; exact .const
  | lit => intro _; exact .lit
  | app _ _ ihf iha => intro hd; exact .app (ihf hd) (iha hd)
  | @forallE d _ _ _ _ _ _ _ _ ihty ihb =>
    intro hd
    have hty' := ihty hd
    have hb' := ihb (by omega)
    rw [Expr.renFV_instantiate1] at hb'
    have h1 : d + 1 + g = d + g + 1 := by omega
    rw [h1] at hb'
    simp only [Expr.renFV, Nat.not_lt.mpr hd, ↓reduceIte] at hb' ⊢
    rw [Expr.renFV_abstract1 (fun h => liftFn_inj h)]
    simp only [Nat.not_lt.mpr hd, ↓reduceIte]
    exact .forallE hty' hb'
  | @lam d _ _ _ _ _ _ _ _ ihty ihb =>
    intro hd
    have hty' := ihty hd
    have hb' := ihb (by omega)
    rw [Expr.renFV_instantiate1] at hb'
    have h1 : d + 1 + g = d + g + 1 := by omega
    rw [h1] at hb'
    simp only [Expr.renFV, Nat.not_lt.mpr hd, ↓reduceIte] at hb' ⊢
    rw [Expr.renFV_abstract1 (fun h => liftFn_inj h)]
    simp only [Nat.not_lt.mpr hd, ↓reduceIte]
    exact .lam hty' hb'
  | proj _ ih => intro hd; exact .proj (ih hd)
  | letE _ ih =>
    intro hd
    have hb' := ih hd
    rw [Expr.renFV_instantiate1] at hb'
    exact .letE hb'

private theorem annot_lift_open_eq {p depth : Nat} (hle : p ≤ depth)
    {e out : Expr md} (he : FvarsLtDeep p e) (ho : FvarsLtDeep p out)
    (h : Rules.Annot p e out) : Rules.Annot depth e out := by
  have hl := annot_lift_open (p := p) (g := depth - p) h (Nat.le_refl p)
  rw [Nat.add_sub_cancel' hle, renFV_lift_of_fvarsLtDeep he, renFV_lift_of_fvarsLtDeep ho] at hl
  exact hl

private theorem isNatBinOp_mem {c : Key md} (h : isNatBinOp c = true) : c ∈ natBinOpNames := by
  cases c with
  | id _ => exact nomatch h
  | aux _ _ => exact nomatch h
  | role r =>
    unfold isNatBinOp at h
    simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at h
    simp only [natBinOpNames, natDivModNames, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases h with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
      simp [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName,
        natDivName, natModName, natGcdName, natLandName, natLorName, natXorName,
        natShiftLeftName, natShiftRightName]

private theorem not_natBeq_zero {n : Nat} (h : n ≠ 0) : ¬ (Nat.beq n 0 = true) := by
  rw [natBeq_eq_beq, beq_iff_eq]; exact h

private theorem natBle_max (a b d : Nat) :
    Nat.ble (max a b) d = (Nat.ble a d && Nat.ble b d) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  exact ⟨fun h =>
      let hm := Nat.max_le.mp (Nat.le_of_ble_eq_true h)
      ⟨Nat.ble_eq_true_of_le hm.1, Nat.ble_eq_true_of_le hm.2⟩,
    fun ⟨h1, h2⟩ =>
      Nat.ble_eq_true_of_le
        (Nat.max_le.mpr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩)⟩

private theorem fvarTypesWscopedFO_of_fvarRange_zero {e : Expr md} (h : e.fvarRange = 0) :
    fvarTypesWscopedFO e = true := by
  unfold fvarTypesWscopedFO
  have hb : Nat.beq (fvarBoundFO e) 0 = true := by
    rw [fvarBoundFO_eq, h, natBeq_eq_beq, beq_iff_eq]
  rw [if_pos hb]

private theorem wscopedFO_eq_spec :
    ∀ (e : Expr md) (d : Nat),
      (Nat.ble e.fvarRange d && fvarTypesWscopedFO e) = e.wscopedB d := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro d
    have hble : Nat.ble 0 d = true := Nat.ble_eq_true_of_le (Nat.zero_le d)
    simp only [Expr.fvarRange, hble, Bool.true_and, Expr.wscopedB]
    unfold fvarTypesWscopedFO
    split <;> rfl
  | fvar idx ty iht =>
    intro d
    have hne : ¬ (Nat.beq (fvarBoundFO (.fvar idx ty)) 0 = true) := by
      rw [fvarBoundFO_eq, Expr.fvarRange]
      exact not_natBeq_zero (Nat.succ_ne_zero idx)
    have hft : fvarTypesWscopedFO (.fvar idx ty) =
        (Nat.ble ty.fvarRange idx && fvarTypesWscopedFO ty) := by
      conv => lhs; unfold fvarTypesWscopedFO
      rw [if_neg hne]
      simp only [fvarBoundFO_eq]
    have hlt : Nat.ble (idx + 1) d = decide (idx < d) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩
    simp only [Expr.fvarRange, hlt, hft, iht idx, Expr.wscopedB]
  | app f a ihf iha =>
    intro d
    by_cases h0 : (Expr.app f a).fvarRange = 0
    · have h0' := h0
      simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h0'
      have hble0 : Nat.ble 0 d = true := Nat.ble_eq_true_of_le (Nat.zero_le d)
      have hf : f.wscopedB d = true := by
        simp only [← ihf d, h0'.1, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.1, Bool.and_self]
      have ha : a.wscopedB d = true := by
        simp only [← iha d, h0'.2, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.2, Bool.and_self]
      rw [h0, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0]
      simp only [Expr.wscopedB, hf, ha, Bool.and_self]
    · have hne : ¬ (Nat.beq (fvarBoundFO (.app f a)) 0 = true) := by
        rw [fvarBoundFO_eq]; exact not_natBeq_zero h0
      have hft : fvarTypesWscopedFO (.app f a) =
          (fvarTypesWscopedFO f && fvarTypesWscopedFO a) := by
        conv => lhs; unfold fvarTypesWscopedFO
        simp only [if_neg hne]
      simp only [Expr.wscopedB, ← ihf d, ← iha d, Expr.fvarRange, natBle_max, hft]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
        fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  | lam ty b m iht ihb =>
    intro d
    by_cases h0 : (Expr.lam ty b m).fvarRange = 0
    · have h0' := h0
      simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h0'
      have hble0 : Nat.ble 0 d = true := Nat.ble_eq_true_of_le (Nat.zero_le d)
      have ht : ty.wscopedB d = true := by
        simp only [← iht d, h0'.1, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.1, Bool.and_self]
      have hb : b.wscopedB d = true := by
        simp only [← ihb d, h0'.2, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.2, Bool.and_self]
      rw [h0, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0]
      simp only [Expr.wscopedB, ht, hb, Bool.and_self]
    · have hne : ¬ (Nat.beq (fvarBoundFO (.lam ty b m)) 0 = true) := by
        rw [fvarBoundFO_eq]; exact not_natBeq_zero h0
      have hft : fvarTypesWscopedFO (.lam ty b m) =
          (fvarTypesWscopedFO ty && fvarTypesWscopedFO b) := by
        conv => lhs; unfold fvarTypesWscopedFO
        simp only [if_neg hne]
      simp only [Expr.wscopedB, ← iht d, ← ihb d, Expr.fvarRange, natBle_max, hft]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
        fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  | forallE ty b m iht ihb =>
    intro d
    by_cases h0 : (Expr.forallE ty b m).fvarRange = 0
    · have h0' := h0
      simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h0'
      have hble0 : Nat.ble 0 d = true := Nat.ble_eq_true_of_le (Nat.zero_le d)
      have ht : ty.wscopedB d = true := by
        simp only [← iht d, h0'.1, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.1, Bool.and_self]
      have hb : b.wscopedB d = true := by
        simp only [← ihb d, h0'.2, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.2, Bool.and_self]
      rw [h0, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0]
      simp only [Expr.wscopedB, ht, hb, Bool.and_self]
    · have hne : ¬ (Nat.beq (fvarBoundFO (.forallE ty b m)) 0 = true) := by
        rw [fvarBoundFO_eq]; exact not_natBeq_zero h0
      have hft : fvarTypesWscopedFO (.forallE ty b m) =
          (fvarTypesWscopedFO ty && fvarTypesWscopedFO b) := by
        conv => lhs; unfold fvarTypesWscopedFO
        simp only [if_neg hne]
      simp only [Expr.wscopedB, ← iht d, ← ihb d, Expr.fvarRange, natBle_max, hft]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
        fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  | letE ty v b l iht ihv ihb =>
    intro d
    by_cases h0 : (Expr.letE ty v b l).fvarRange = 0
    · have h0' := h0
      simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h0'
      have hble0 : Nat.ble 0 d = true := Nat.ble_eq_true_of_le (Nat.zero_le d)
      have ht : ty.wscopedB d = true := by
        simp only [← iht d, h0'.1.1, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.1.1, Bool.and_self]
      have hv : v.wscopedB d = true := by
        simp only [← ihv d, h0'.1.2, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.1.2, Bool.and_self]
      have hb : b.wscopedB d = true := by
        simp only [← ihb d, h0'.2, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0'.2, Bool.and_self]
      rw [h0, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0]
      simp only [Expr.wscopedB, ht, hv, hb, Bool.and_self]
    · have hne : ¬ (Nat.beq (fvarBoundFO (.letE ty v b l)) 0 = true) := by
        rw [fvarBoundFO_eq]; exact not_natBeq_zero h0
      have hft : fvarTypesWscopedFO (.letE ty v b l) =
          (fvarTypesWscopedFO ty && fvarTypesWscopedFO v && fvarTypesWscopedFO b) := by
        conv => lhs; unfold fvarTypesWscopedFO
        simp only [if_neg hne]
      simp only [Expr.wscopedB, ← iht d, ← ihv d, ← ihb d, Expr.fvarRange, natBle_max, hft]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩⟩ => ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩,
        fun ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩⟩⟩
  | proj s i sub ihs =>
    intro d
    by_cases h0 : (Expr.proj s i sub).fvarRange = 0
    · have hsub0 : sub.fvarRange = 0 := h0
      have hble0 : Nat.ble 0 d = true := Nat.ble_eq_true_of_le (Nat.zero_le d)
      have hsub : sub.wscopedB d = true := by
        simp only [← ihs d, hsub0, hble0, fvarTypesWscopedFO_of_fvarRange_zero hsub0, Bool.and_self]
      rw [h0, hble0, fvarTypesWscopedFO_of_fvarRange_zero h0]
      simp only [Expr.wscopedB, hsub, Bool.and_self]
    · have hne : ¬ (Nat.beq (fvarBoundFO (.proj s i sub)) 0 = true) := by
        rw [fvarBoundFO_eq]; exact not_natBeq_zero h0
      have hft : fvarTypesWscopedFO (.proj s i sub) = fvarTypesWscopedFO sub := by
        conv => lhs; unfold fvarTypesWscopedFO
        simp only [if_neg hne]
      simp only [Expr.fvarRange, hft, Expr.wscopedB, ihs d]

private theorem wscopedFO_eq (d : Nat) (e : Expr md) : wscopedFO d e = e.wscopedB d := by
  unfold wscopedFO
  rw [fvarBoundFO_eq]
  exact wscopedFO_eq_spec e d

private theorem exprListWscopedFO_iff (d : Nat) :
    ∀ (es : List (Expr md)),
      exprListWscopedFO d es = true ↔ ∀ a ∈ es, a.wscopedB d = true
  | [] => by
    unfold exprListWscopedFO
    exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | e :: rest => by
    simp only [exprListWscopedFO, Bool.and_eq_true, wscopedFO_eq,
      exprListWscopedFO_iff d rest, List.mem_cons, forall_eq_or_imp]

private theorem fvarLeaves_eq_nil_of_fvarRange_zero :
    ∀ {e : Expr md}, e.fvarRange = 0 → e.fvarLeaves = [] := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; simp only [Expr.fvarLeaves]
  | fvar _ _ => intro h; dsimp only [Expr.fvarRange] at h; omega
  | app f a ihf iha =>
    intro h
    simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h
    simp only [Expr.fvarLeaves, ihf h.1, iha h.2, List.append_nil]
  | lam ty b _ iht ihb =>
    intro h
    simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h
    simp only [Expr.fvarLeaves, iht h.1, ihb h.2, List.append_nil]
  | forallE ty b _ iht ihb =>
    intro h
    simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h
    simp only [Expr.fvarLeaves, iht h.1, ihb h.2, List.append_nil]
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Expr.fvarRange, Nat.max_eq_zero_iff] at h
    simp only [Expr.fvarLeaves, iht h.1.1, ihv h.1.2, ihb h.2, List.append_nil]
  | proj _ _ sub ihs =>
    intro h
    simp only [Expr.fvarRange] at h
    simp only [Expr.fvarLeaves, ihs h]

private theorem mem_fvarLeaves_trans :
    ∀ {e : Expr md} {idx : Nat} {ty : Expr md} {l : Nat × Expr md},
      (idx, ty) ∈ e.fvarLeaves → l ∈ ty.fvarLeaves → l ∈ e.fvarLeaves := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _ h _; simp only [Expr.fvarLeaves, List.not_mem_nil] at h
  | fvar j ty' iht =>
    intro idx ty l h hl
    simp only [Expr.fvarLeaves, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inr hl
    · exact Or.inr (iht hmem hl)
  | app f a ihf iha =>
    intro idx ty l h hl
    simp only [Expr.fvarLeaves, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (ihf h1 hl)
    · exact Or.inr (iha h2 hl)
  | lam t b _ iht ihb =>
    intro idx ty l h hl
    simp only [Expr.fvarLeaves, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (iht h1 hl)
    · exact Or.inr (ihb h2 hl)
  | forallE t b _ iht ihb =>
    intro idx ty l h hl
    simp only [Expr.fvarLeaves, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (iht h1 hl)
    · exact Or.inr (ihb h2 hl)
  | letE t v b _ iht ihv ihb =>
    intro idx ty l h hl
    simp only [Expr.fvarLeaves, List.mem_append] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl (iht h1 hl))
    · exact Or.inl (Or.inr (ihv h2 hl))
    · exact Or.inr (ihb h3 hl)
  | proj _ _ sub ihs =>
    intro idx ty l h hl
    simp only [Expr.fvarLeaves] at h ⊢
    exact ihs h hl

private theorem exprHasFvarLeafFO_iff (idx : Nat) (ty : Expr md) :
    ∀ (e : Expr md), exprHasFvarLeafFO idx ty e = true ↔ (idx, ty) ∈ e.fvarLeaves := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    unfold exprHasFvarLeafFO
    simp only [Expr.fvarLeaves, List.not_mem_nil]
    split <;> exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | fvar j ty' iht =>
    have hne : ¬ (Nat.beq (fvarBoundFO (.fvar j ty')) 0 = true) := by
      rw [fvarBoundFO_eq, Expr.fvarRange]
      exact not_natBeq_zero (Nat.succ_ne_zero j)
    unfold exprHasFvarLeafFO
    rw [if_neg hne]
    simp only [Bool.or_eq_true, Bool.and_eq_true, natBeq_eq_beq, exprEqFO_eq, beq_iff_eq,
      iht, Expr.fvarLeaves, List.mem_cons, Prod.mk.injEq]
  | app f a ihf iha =>
    unfold exprHasFvarLeafFO
    by_cases h0 : Nat.beq (fvarBoundFO (.app f a)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.app f a).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      simp only [Bool.false_eq_true, List.not_mem_nil]
    · rw [if_neg h0]
      simp only [Bool.or_eq_true, ihf, iha, Expr.fvarLeaves, List.mem_append]
  | lam t b m iht ihb =>
    unfold exprHasFvarLeafFO
    by_cases h0 : Nat.beq (fvarBoundFO (.lam t b m)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.lam t b m).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      simp only [Bool.false_eq_true, List.not_mem_nil]
    · rw [if_neg h0]
      simp only [Bool.or_eq_true, iht, ihb, Expr.fvarLeaves, List.mem_append]
  | forallE t b m iht ihb =>
    unfold exprHasFvarLeafFO
    by_cases h0 : Nat.beq (fvarBoundFO (.forallE t b m)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.forallE t b m).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      simp only [Bool.false_eq_true, List.not_mem_nil]
    · rw [if_neg h0]
      simp only [Bool.or_eq_true, iht, ihb, Expr.fvarLeaves, List.mem_append]
  | letE t v b l iht ihv ihb =>
    unfold exprHasFvarLeafFO
    by_cases h0 : Nat.beq (fvarBoundFO (.letE t v b l)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.letE t v b l).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      simp only [Bool.false_eq_true, List.not_mem_nil]
    · rw [if_neg h0]
      simp only [Bool.or_eq_true, iht, ihv, ihb, Expr.fvarLeaves, List.mem_append]
  | proj s i sub ihs =>
    unfold exprHasFvarLeafFO
    by_cases h0 : Nat.beq (fvarBoundFO (.proj s i sub)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.proj s i sub).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      simp only [Bool.false_eq_true, List.not_mem_nil]
    · rw [if_neg h0]
      simp only [ihs, Expr.fvarLeaves]

private theorem exprFvarLeavesSubFO_iff (target : Expr md) :
    ∀ (e : Expr md),
      exprFvarLeavesSubFO target e = true ↔
        ∀ l ∈ e.fvarLeaves, l ∈ target.fvarLeaves := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    unfold exprFvarLeavesSubFO
    simp only [Expr.fvarLeaves]
    split <;> exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | fvar idx ty _ =>
    have hne : ¬ (Nat.beq (fvarBoundFO (.fvar idx ty)) 0 = true) := by
      rw [fvarBoundFO_eq, Expr.fvarRange]
      exact not_natBeq_zero (Nat.succ_ne_zero idx)
    unfold exprFvarLeavesSubFO
    rw [if_neg hne]
    simp only [exprHasFvarLeafFO_iff, Expr.fvarLeaves, List.mem_cons]
    exact ⟨fun h l hl => by
        rcases hl with rfl | hty
        · exact h
        · exact mem_fvarLeaves_trans h hty,
      fun h => h (idx, ty) (Or.inl rfl)⟩
  | app f a ihf iha =>
    unfold exprFvarLeavesSubFO
    by_cases h0 : Nat.beq (fvarBoundFO (.app f a)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.app f a).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
    · rw [if_neg h0]
      simp only [Bool.and_eq_true, ihf, iha, Expr.fvarLeaves, List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ l hl => hl.elim (h1 l) (h2 l),
        fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩⟩
  | lam ty b m iht ihb =>
    unfold exprFvarLeavesSubFO
    by_cases h0 : Nat.beq (fvarBoundFO (.lam ty b m)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.lam ty b m).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
    · rw [if_neg h0]
      simp only [Bool.and_eq_true, iht, ihb, Expr.fvarLeaves, List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ l hl => hl.elim (h1 l) (h2 l),
        fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩⟩
  | forallE ty b m iht ihb =>
    unfold exprFvarLeavesSubFO
    by_cases h0 : Nat.beq (fvarBoundFO (.forallE ty b m)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.forallE ty b m).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
    · rw [if_neg h0]
      simp only [Bool.and_eq_true, iht, ihb, Expr.fvarLeaves, List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ l hl => hl.elim (h1 l) (h2 l),
        fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩⟩
  | letE ty v b l iht ihv ihb =>
    unfold exprFvarLeavesSubFO
    by_cases h0 : Nat.beq (fvarBoundFO (.letE ty v b l)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.letE ty v b l).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
    · rw [if_neg h0]
      simp only [Bool.and_eq_true, iht, ihv, ihb, Expr.fvarLeaves, List.mem_append]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ l hl => hl.elim (fun h12 => h12.elim (h1 l) (h2 l)) (h3 l),
        fun h => ⟨⟨fun l hl => h l (Or.inl (Or.inl hl)),
                   fun l hl => h l (Or.inl (Or.inr hl))⟩,
                  fun l hl => h l (Or.inr hl)⟩⟩
  | proj s i sub ihs =>
    unfold exprFvarLeavesSubFO
    by_cases h0 : Nat.beq (fvarBoundFO (.proj s i sub)) 0 = true
    · rw [if_pos h0]
      have hfr : (Expr.proj s i sub).fvarRange = 0 := by
        rw [fvarBoundFO_eq, natBeq_eq_beq, beq_iff_eq] at h0; exact h0
      rw [fvarLeaves_eq_nil_of_fvarRange_zero hfr]
      exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
    · rw [if_neg h0]
      simp only [ihs, Expr.fvarLeaves]

private theorem exprListFvarLeavesSubFO_iff (target : Expr md) :
    ∀ (es : List (Expr md)),
      exprListFvarLeavesSubFO target es = true ↔
        ∀ a ∈ es, ∀ l ∈ a.fvarLeaves, l ∈ target.fvarLeaves
  | [] => by
    unfold exprListFvarLeavesSubFO
    exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | e :: rest => by
    simp only [exprListFvarLeavesSubFO, Bool.and_eq_true, exprFvarLeavesSubFO_iff,
      exprListFvarLeavesSubFO_iff target rest, List.mem_cons, forall_eq_or_imp]

private theorem wscopedB_mkAppN (d : Nat) :
    ∀ (as : List (Expr md)) (f : Expr md),
      f.wscopedB d = true → (∀ a ∈ as, a.wscopedB d = true) →
      (Expr.mkAppN f as).wscopedB d = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, has => by
    simp only [Expr.mkAppN]
    apply wscopedB_mkAppN d as (.app f a)
    · simp only [Expr.wscopedB, hf, has a List.mem_cons_self, Bool.and_self]
    · intro x hx; exact has x (List.mem_cons_of_mem a hx)

private theorem mem_fvarLeaves_mkAppN :
    ∀ (as : List (Expr md)) (f : Expr md) (l : Nat × Expr md),
      l ∈ (Expr.mkAppN f as).fvarLeaves →
      l ∈ f.fvarLeaves ∨ ∃ a ∈ as, l ∈ a.fvarLeaves
  | [], _, _, hl => Or.inl hl
  | a :: as, f, l, hl => by
    simp only [Expr.mkAppN] at hl
    rcases mem_fvarLeaves_mkAppN as (.app f a) l hl with hfa | ⟨x, hx, hlx⟩
    · simp only [Expr.fvarLeaves, List.mem_append] at hfa
      rcases hfa with hf | ha
      · exact Or.inl hf
      · exact Or.inr ⟨a, List.mem_cons_self, ha⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hlx⟩

private theorem fvarLeaves_all_contains_of_sub {fab major : Expr md}
    (h : ∀ l ∈ fab.fvarLeaves, l ∈ major.fvarLeaves) :
    fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
  rw [List.all_eq_true]
  intro l hl
  exact List.contains_iff_mem.mpr (h l hl)

private theorem wscopedB_etaFabArgsE {env : Env md} {T : Key md} {us : List Level}
    {targs : List (Expr md)} {major : Expr md} {nF d : Nat}
    (hm : ((nF == 0) || wscopedFO d major) = true)
    (ha : exprListWscopedFO d targs = true) :
    ∀ a ∈ etaFabArgsE env T us targs major nF, a.wscopedB d = true := by
  have ha' := (exprListWscopedFO_iff d targs).mp ha
  intro a hmem
  unfold etaFabArgsE at hmem
  rcases List.mem_append.mp hmem with ht | hp
  · exact ha' a ht
  · unfold etaProjs at hp
    by_cases htw : towerSlotsAll env T nF = true
    · rw [if_pos htw] at hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hjlt : j < nF := List.mem_range.mp hj
      have hm' : major.wscopedB d = true := by
        rcases (Bool.or_eq_true _ _).mp hm with h0 | h1
        · have := eq_of_beq h0; omega
        · rw [wscopedFO_eq] at h1; exact h1
      simp only [Expr.wscopedB, hm']
    · rw [if_neg htw] at hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hjlt : j < nF := List.mem_range.mp hj
      have hm' : major.wscopedB d = true := by
        rcases (Bool.or_eq_true _ _).mp hm with h0 | h1
        · have := eq_of_beq h0; omega
        · rw [wscopedFO_eq] at h1; exact h1
      apply wscopedB_mkAppN d (targs ++ [major]) (.const (projFnName T j) us)
        (by simp only [Expr.wscopedB])
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact ha' x h1
      · simp only [List.mem_singleton] at h2
        rw [h2]; exact hm'

private theorem fvarLeaves_etaFabArgsE {env : Env md} {T : Key md} {us : List Level}
    {targs : List (Expr md)} {major : Expr md} {nF : Nat}
    (ha : exprListFvarLeavesSubFO major targs = true) :
    ∀ a ∈ etaFabArgsE env T us targs major nF,
      ∀ l ∈ a.fvarLeaves, l ∈ major.fvarLeaves := by
  have ha' := (exprListFvarLeavesSubFO_iff major targs).mp ha
  intro a hmem l hl
  unfold etaFabArgsE at hmem
  rcases List.mem_append.mp hmem with ht | hp
  · exact ha' a ht l hl
  · unfold etaProjs at hp
    by_cases htw : towerSlotsAll env T nF = true
    · rw [if_pos htw] at hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      simp only [Expr.fvarLeaves] at hl
      exact hl
    · rw [if_neg htw] at hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      rcases mem_fvarLeaves_mkAppN (targs ++ [major]) (.const (projFnName T j) us) l hl with
        hconst | ⟨x, hx, hlx⟩
      · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
      · rcases List.mem_append.mp hx with h1 | h2
        · exact ha' x h1 l hlx
        · simp only [List.mem_singleton] at h2
          rw [h2] at hlx; exact hlx

private theorem findRecRuleByCtor_eq (cj : Key md) :
    ∀ rules : List (RecRule md),
      findRecRuleByCtor cj rules = rules.find? (fun r' => r'.ctor == cj)
  | [] => rfl
  | r :: rest => by
    simp only [findRecRuleByCtor, keyEqFO_eq, List.find?_cons]
    cases r.ctor == cj with
    | true => rfl
    | false => exact findRecRuleByCtor_eq cj rest

private theorem liftOptSilent_ok {α : Type} {o : Option α} {a : α}
    (h : (liftOptSilent o : SilentM md α) = .ok a) : o = some a := by
  cases o with
  | none => exact nomatch h
  | some v => exact congrArg some (SilentM.ok.inj h)

private theorem collectAppSpineAcc_nil_fn (e : Expr md) :
    (collectAppSpineAcc e []).fn = e.getAppFn :=
  (collectAppSpineAcc_eq e []).1

private theorem collectAppSpineAcc_nil_args (e : Expr md) :
    (collectAppSpineAcc e []).args = e.getAppArgs := by
  simpa using (collectAppSpineAcc_eq e []).2

private theorem collectAppSpineAcc_singleton_fn (f a : Expr md) :
    (collectAppSpineAcc f [a]).fn = (Expr.app f a).getAppFn :=
  (collectAppSpineAcc_eq f [a]).1

private theorem collectAppSpineAcc_singleton_args (f a : Expr md) :
    (collectAppSpineAcc f [a]).args = (Expr.app f a).getAppArgs :=
  (collectAppSpineAcc_eq f [a]).2

private theorem red_mkAppN_fn {env : Env md} {d : Nat} {f f' : Expr md}
    (hf : Red env d f f') :
    ∀ (args : List (Expr md)), Red env d (Expr.mkAppN f args) (Expr.mkAppN f' args)
  | [] => hf
  | _a :: rest => red_mkAppN_fn (.appFn hf) rest

/-! ## Specifications of non-mutual destructors and classifiers -/

private theorem exprAsSort?_eq_some {e : Expr md} {u : Level}
    (h : exprAsSort? e = some u) : e = .sort u := by
  cases e with
  | sort u₀ => exact congrArg Expr.sort (Option.some.inj h)
  | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem exprAsFvarIdx?_eq_some {e : Expr md} {i : Nat}
    (h : exprAsFvarIdx? e = some i) : ∃ ty, e = .fvar i ty := by
  cases e with
  | fvar j ty => exact ⟨ty, congrArg (fun k => Expr.fvar k ty) (Option.some.inj h)⟩
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem exprAsConst?_eq_some {e : Expr md} {hd : ConstHead md}
    (h : exprAsConst? e = some hd) : e = .const hd.name hd.levels := by
  cases e with
  | const n us => obtain rfl := Option.some.inj h; rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem exprAsLam?_eq_some {e : Expr md} {p : BinderParts md}
    (h : exprAsLam? e = some p) : e = .lam p.ty p.body p.bmeta := by
  cases e with
  | lam ty body mb => obtain rfl := Option.some.inj h; rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem exprAsForall?_eq_some {e : Expr md} {p : BinderParts md}
    (h : exprAsForall? e = some p) : e = .forallE p.ty p.body p.bmeta := by
  cases e with
  | forallE ty body mb => obtain rfl := Option.some.inj h; rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem exprAsProj?_eq_some {e : Expr md} {p : ProjParts md}
    (h : exprAsProj? e = some p) : e = .proj p.structName p.idx p.sub := by
  cases e with
  | proj s i sub => obtain rfl := Option.some.inj h; rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ => exact nomatch h

private theorem exprAsStrLit?_eq_some {e : Expr md} {s : String}
    (h : exprAsStrLit? e = some s) : e = .lit (.strVal s) := by
  cases e with
  | lit l =>
    cases l with
    | strVal st => obtain rfl := Option.some.inj h; rfl
    | natVal _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => exact nomatch h

private theorem ciAsCtorInfo?_eq_some {ci : ConstantInfo md} {p : CtorParts md}
    (h : ciAsCtorInfo? ci = some p) : ci = .ctorInfo p.cv p.nParams p.nFields := by
  cases ci with
  | ctorInfo cv nP nF => obtain rfl := Option.some.inj h; rfl
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
  | projInfo _ => exact nomatch h

private theorem ciAsIndInfo?_eq_some {ci : ConstantInfo md} {p : IndParts md}
    (h : ciAsIndInfo? ci = some p) : ci = .indInfo p.cv p.caps := by
  cases ci with
  | indInfo cv caps => obtain rfl := Option.some.inj h; rfl
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
  | projInfo _ => exact nomatch h

private theorem ciAsRecInfo?_eq_some {ci : ConstantInfo md} {p : RecParts md}
    (h : ciAsRecInfo? ci = some p) : ci = .recInfo p.cv p.majorIdx p.ruleParams p.rules := by
  cases ci with
  | recInfo cv mI rP rules => obtain rfl := Option.some.inj h; rfl
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
  | projInfo _ => exact nomatch h

private theorem extractBinderPair_true {a b : Expr md} {bp : BinderPair md}
    (h : extractBinderPair true a b = some bp) :
    a = .forallE bp.ty₁ bp.body₁ bp.m₁ ∧ b = .forallE bp.ty₂ bp.body₂ bp.m₂ := by
  simp only [extractBinderPair, ↓reduceIte] at h
  cases h1 : exprAsForall? a with
  | none => simp only [h1] at h; exact nomatch h
  | some p₁ =>
    simp only [h1] at h
    cases h2 : exprAsForall? b with
    | none => simp only [h2] at h; exact nomatch h
    | some p₂ =>
      simp only [h2] at h
      obtain rfl := Option.some.inj h
      exact ⟨exprAsForall?_eq_some h1, exprAsForall?_eq_some h2⟩

private theorem extractBinderPair_false {a b : Expr md} {bp : BinderPair md}
    (h : extractBinderPair false a b = some bp) :
    a = .lam bp.ty₁ bp.body₁ bp.m₁ ∧ b = .lam bp.ty₂ bp.body₂ bp.m₂ := by
  simp only [extractBinderPair, Bool.false_eq_true, ↓reduceIte] at h
  cases h1 : exprAsLam? a with
  | none => simp only [h1] at h; exact nomatch h
  | some p₁ =>
    simp only [h1] at h
    cases h2 : exprAsLam? b with
    | none => simp only [h2] at h; exact nomatch h
    | some p₂ =>
      simp only [h2] at h
      obtain rfl := Option.some.inj h
      exact ⟨exprAsLam?_eq_some h1, exprAsLam?_eq_some h2⟩

private theorem unfoldConstHeadIdx_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) {e e₂ : Expr md}
    (h : unfoldConstHeadIdx final limit e = some e₂) :
    unfoldDefinition env e = some e₂ := by
  cases e with
  | const n us =>
    unfold unfoldConstHeadIdx at h
    dsimp only at h
    unfold unfoldDefinition
    dsimp only [Expr.getAppFn, Expr.getAppArgs, Expr.mkAppN]
    rw [hag n] at h
    cases hf : env.find? n with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      cases ci with
      | defnInfo cv value _ =>
        dsimp only at h
        by_cases hlen : Nat.beq us.length cv.levelParams.length = true
        · rw [if_pos hlen] at h
          obtain rfl := Option.some.inj h
          have heq : us.length = cv.levelParams.length := Nat.eq_of_beq_eq_true hlen
          simp only [heq, ↓reduceIte, exprInstLevelParamsFO_eq]
        · rw [if_neg hlen] at h; exact nomatch h
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem classifyProjHeadFO_beta {fn' lamFn : Expr md} {args bArgs : List (Expr md)}
    (h : classifyProjHeadFO fn' args = .beta lamFn bArgs) :
    lamFn = fn' ∧ bArgs = args := by
  cases fn' with
  | lam ty body mb =>
    obtain ⟨rfl, rfl⟩ := ProjHeadAction.beta.inj h
    exact ⟨rfl, rfl⟩
  | app f a =>
    unfold classifyProjHeadFO at h; dsimp only at h
    cases hhd : exprAsConst? (collectAppSpineAcc (.app f a) args).fn with
    | none => simp only [hhd] at h; exact nomatch h
    | some hd => simp only [hhd] at h; exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ => exact nomatch h

private theorem classifyProjHeadFO_constSpine {fn' : Expr md} {args cArgs : List (Expr md)}
    {n : Key md} {us : List Level}
    (h : classifyProjHeadFO fn' args = .constSpine n us cArgs) :
    Expr.mkAppN (.const n us) cArgs = Expr.mkAppN fn' args := by
  cases fn' with
  | const n₀ us₀ =>
    obtain ⟨rfl, rfl, rfl⟩ := ProjHeadAction.constSpine.inj h
    rfl
  | app f a =>
    unfold classifyProjHeadFO at h; dsimp only at h
    have hsp := collectAppSpineAcc_eq (.app f a) args
    cases hhd : exprAsConst? (collectAppSpineAcc (.app f a) args).fn with
    | none => simp only [hhd] at h; exact nomatch h
    | some hd =>
      simp only [hhd] at h
      have hfn := exprAsConst?_eq_some hhd
      obtain ⟨rfl, rfl, rfl⟩ := ProjHeadAction.constSpine.inj h
      rw [← hfn, hsp.1, hsp.2, mkAppN_append_eq, Expr.mkAppN_getApp']
  | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ => exact nomatch h

private theorem classifyNatRedFO_succ {e b : Expr md}
    (h : classifyNatRedFO e = .succ b) : e = .app (.const natSuccName []) b := by
  cases e with
  | app f arg =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold classifyNatRedFO at h; dsimp only at h
        rw [keyEqFO_eq] at h
        by_cases hc : (c == natSuccName) = true
        · rw [if_pos hc] at h
          obtain rfl := eq_of_beq hc
          obtain rfl := NatRedShape.succ.inj h
          rfl
        · rw [if_neg hc] at h; exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a =>
      unfold classifyNatRedFO at h; dsimp only at h
      cases hhd : exprAsConst? f₁ with
      | none => simp only [hhd] at h; exact nomatch h
      | some hd =>
        simp only [hhd] at h
        rcases hd with ⟨_, lvs⟩
        cases lvs <;> exact nomatch h
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem classifyNatRedFO_bin {e a b : Expr md} {c : Key md}
    (h : classifyNatRedFO e = .bin c a b) : e = .app (.app (.const c []) a) b := by
  cases e with
  | app f arg =>
    cases f with
    | const c' us =>
      cases us with
      | nil =>
        unfold classifyNatRedFO at h; dsimp only at h
        split at h <;> exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a' =>
      unfold classifyNatRedFO at h; dsimp only at h
      cases hhd : exprAsConst? f₁ with
      | none => simp only [hhd] at h; exact nomatch h
      | some hd =>
        simp only [hhd] at h
        have hf1 := exprAsConst?_eq_some hhd
        rcases hd with ⟨hdName, hdLevels⟩
        cases hdLevels with
        | cons _ _ => exact nomatch h
        | nil =>
          obtain ⟨rfl, rfl, rfl⟩ := NatRedShape.bin.inj h
          rw [hf1]
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact nomatch h

private theorem classifyLitFO_str {e : Expr md} {s : String}
    (h : classifyLitFO e = .strExpand s) : e = .lit (.strVal s) := by
  cases e with
  | lit l =>
    cases l with
    | strVal st => obtain rfl := LitAction.strExpand.inj h; rfl
    | natVal _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => exact nomatch h

private theorem classifyLitFO_nat {e : Expr md} {n : Nat}
    (h : classifyLitFO e = .natCtor n) : e = .lit (.natVal n) := by
  cases e with
  | lit l =>
    cases l with
    | natVal k => obtain rfl := LitAction.natCtor.inj h; rfl
    | strVal _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => exact nomatch h

private theorem classifyWhnfKind_const {e : Expr md}
    (h : classifyWhnfKind e = .constHead) : e.hasFvar = false := by
  cases e <;> first | rfl | exact nomatch h

private theorem rescuePlanIdx_k {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {rules : List (RecRule md)} {major : Expr md} {rl : RecRule md}
    {cvj : ConstantVal md} {cnP : Nat} {T : Key md}
    (h : rescuePlanIdx final limit rules major = .k rl cvj cnP T) :
    ∃ cnF tus cvT caps,
      rules = [rl] ∧ rl.k = true ∧
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) ∧
      (cvj.type.piResult).getAppFn = .const T tus ∧
      env.find? T = some (.indInfo cvT caps) := by
  unfold rescuePlanIdx at h
  by_cases hct : isCtorAppIdx final limit major = true
  · rw [if_pos hct] at h; exact nomatch h
  rw [if_neg hct] at h
  cases rules with
  | nil => exact nomatch h
  | cons rl₀ rest =>
    cases rest with
    | cons _ _ => exact nomatch h
    | nil =>
      dsimp only at h; rw [hag rl₀.ctor] at h
      cases hfc : env.find? rl₀.ctor with
      | none => simp only [hfc] at h; exact nomatch h
      | some cic =>
        simp only [hfc] at h
        cases hcp : ciAsCtorInfo? cic with
        | none => simp only [hcp] at h; exact nomatch h
        | some cp =>
          simp only [hcp] at h
          have hcic := ciAsCtorInfo?_eq_some hcp; subst hcic
          cases hhd : exprAsConst? (cp.cv.type.piResult).getAppFn with
          | none => simp only [hhd] at h; exact nomatch h
          | some hd =>
            simp only [hhd] at h
            have hpi := exprAsConst?_eq_some hhd
            rw [hag hd.name] at h
            cases hfT : env.find? hd.name with
            | none => simp only [hfT] at h; exact nomatch h
            | some ciT =>
              simp only [hfT] at h
              cases hip : ciAsIndInfo? ciT with
              | none => simp only [hip] at h; exact nomatch h
              | some ip =>
                simp only [hip] at h
                have hciT := ciAsIndInfo?_eq_some hip; subst hciT
                by_cases hk : rl₀.k = true
                · rw [if_pos hk] at h
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := RescuePlan.k.inj h
                  exact ⟨cp.nFields, hd.levels, ip.cv, ip.caps, rfl, hk, hfc, hpi, hfT⟩
                · rw [if_neg hk] at h
                  split at h
                  · exact nomatch h
                  · split at h <;> exact nomatch h

private theorem rescuePlanIdx_eta {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {rules : List (RecRule md)} {major : Expr md} {rl : RecRule md}
    {cvj : ConstantVal md} {T : Key md} {cvT : ConstantVal md} {caps : IndCaps md}
    (h : rescuePlanIdx final limit rules major = .eta rl cvj T cvT caps) :
    ∃ cnP cnF tus,
      rules = [rl] ∧ rl.eta = true ∧
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) ∧
      (cvj.type.piResult).getAppFn = .const T tus ∧
      env.find? T = some (.indInfo cvT caps) := by
  unfold rescuePlanIdx at h
  by_cases hct : isCtorAppIdx final limit major = true
  · rw [if_pos hct] at h; exact nomatch h
  rw [if_neg hct] at h
  cases rules with
  | nil => exact nomatch h
  | cons rl₀ rest =>
    cases rest with
    | cons _ _ => exact nomatch h
    | nil =>
      dsimp only at h; rw [hag rl₀.ctor] at h
      cases hfc : env.find? rl₀.ctor with
      | none => simp only [hfc] at h; exact nomatch h
      | some cic =>
        simp only [hfc] at h
        cases hcp : ciAsCtorInfo? cic with
        | none => simp only [hcp] at h; exact nomatch h
        | some cp =>
          simp only [hcp] at h
          have hcic := ciAsCtorInfo?_eq_some hcp; subst hcic
          cases hhd : exprAsConst? (cp.cv.type.piResult).getAppFn with
          | none => simp only [hhd] at h; exact nomatch h
          | some hd =>
            simp only [hhd] at h
            have hpi := exprAsConst?_eq_some hhd
            rw [hag hd.name] at h
            cases hfT : env.find? hd.name with
            | none => simp only [hfT] at h; exact nomatch h
            | some ciT =>
              simp only [hfT] at h
              cases hip : ciAsIndInfo? ciT with
              | none => simp only [hip] at h; exact nomatch h
              | some ip =>
                simp only [hip] at h
                have hciT := ciAsIndInfo?_eq_some hip; subst hciT
                by_cases hk : rl₀.k = true
                · rw [if_pos hk] at h; exact nomatch h
                · rw [if_neg hk] at h
                  by_cases heta : rl₀.eta = true
                  · rw [if_pos heta] at h
                    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := RescuePlan.eta.inj h
                    exact ⟨cp.nParams, cp.nFields, hd.levels, rfl, heta, hfc, hpi, hfT⟩
                  · rw [if_neg heta] at h
                    split at h <;> exact nomatch h

private theorem rescuePlanIdx_andR {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {rules : List (RecRule md)} {major : Expr md} {rl : RecRule md}
    {cvj : ConstantVal md} {cnP : Nat}
    (h : rescuePlanIdx final limit rules major = .andR rl cvj cnP) :
    ∃ cnF tus cvT caps,
      rules = [rl] ∧
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) ∧
      (cvj.type.piResult).getAppFn = .const andName tus ∧
      env.find? andName = some (.indInfo cvT caps) := by
  unfold rescuePlanIdx at h
  by_cases hct : isCtorAppIdx final limit major = true
  · rw [if_pos hct] at h; exact nomatch h
  rw [if_neg hct] at h
  cases rules with
  | nil => exact nomatch h
  | cons rl₀ rest =>
    cases rest with
    | cons _ _ => exact nomatch h
    | nil =>
      dsimp only at h; rw [hag rl₀.ctor] at h
      cases hfc : env.find? rl₀.ctor with
      | none => simp only [hfc] at h; exact nomatch h
      | some cic =>
        simp only [hfc] at h
        cases hcp : ciAsCtorInfo? cic with
        | none => simp only [hcp] at h; exact nomatch h
        | some cp =>
          simp only [hcp] at h
          have hcic := ciAsCtorInfo?_eq_some hcp; subst hcic
          cases hhd : exprAsConst? (cp.cv.type.piResult).getAppFn with
          | none => simp only [hhd] at h; exact nomatch h
          | some hd =>
            simp only [hhd] at h
            have hpi := exprAsConst?_eq_some hhd
            rw [hag hd.name] at h
            cases hfT : env.find? hd.name with
            | none => simp only [hfT] at h; exact nomatch h
            | some ciT =>
              simp only [hfT] at h
              cases hip : ciAsIndInfo? ciT with
              | none => simp only [hip] at h; exact nomatch h
              | some ip =>
                simp only [hip] at h
                have hciT := ciAsIndInfo?_eq_some hip; subst hciT
                by_cases hk : rl₀.k = true
                · rw [if_pos hk] at h; exact nomatch h
                · rw [if_neg hk] at h
                  by_cases heta : rl₀.eta = true
                  · rw [if_pos heta] at h; exact nomatch h
                  · rw [if_neg heta] at h
                    rw [keyEqFO_eq] at h
                    by_cases hand : (hd.name == andName) = true
                    · rw [if_pos hand] at h
                      obtain ⟨rfl, rfl, rfl⟩ := RescuePlan.andR.inj h
                      have hname : hd.name = andName := eq_of_beq hand
                      rw [hname] at hpi hfT
                      exact ⟨cp.nFields, hd.levels, ip.cv, ip.caps, rfl, hfc, hpi, hfT⟩
                    · rw [if_neg hand] at h; exact nomatch h

private theorem iotaRecHeadIdx_spec {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {e : Expr md} {h : IotaRecHead md}
    (heq : iotaRecHeadIdx final limit e = some h) :
    e.getAppFn = .const h.recName h.us ∧
    env.find? h.recName = some (.recInfo h.cv h.majorIdx h.ruleParams h.rules) ∧
    h.args = e.getAppArgs ∧
    e.getAppArgs.length = h.majorIdx + 1 ∧
    h.us.length = h.cv.levelParams.length := by
  unfold iotaRecHeadIdx at heq
  simp only [collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args] at heq
  cases hhd : exprAsConst? e.getAppFn with
  | none => simp only [hhd] at heq; exact nomatch heq
  | some hd =>
    simp only [hhd] at heq
    have hfn := exprAsConst?_eq_some hhd
    rw [hag hd.name] at heq
    cases hf : env.find? hd.name with
    | none => simp only [hf] at heq; exact nomatch heq
    | some ci =>
      simp only [hf] at heq
      cases hrp : ciAsRecInfo? ci with
      | none => simp only [hrp] at heq; exact nomatch heq
      | some rp =>
        simp only [hrp] at heq
        have hci := ciAsRecInfo?_eq_some hrp; subst hci
        simp only [natBeq_eq_beq] at heq
        by_cases hc : (e.getAppArgs.length == rp.majorIdx + 1 &&
            hd.levels.length == rp.cv.levelParams.length) = true
        · rw [if_pos hc] at heq
          obtain rfl := Option.some.inj heq
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hfn, hf, rfl, hc.1, hc.2⟩
        · rw [if_neg hc] at heq; exact nomatch heq

private theorem iotaMajorRuleIdx_spec {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {rules : List (RecRule md)} {major : Expr md} {mr : IotaMajorRule md}
    (heq : iotaMajorRuleIdx final limit rules major = some mr) :
    ∃ cnP cnF,
      major.getAppFn = .const mr.ctorName mr.usj ∧
      env.find? mr.ctorName = some (.ctorInfo mr.cvj cnP cnF) ∧
      rules.find? (fun r' => r'.ctor == mr.ctorName) = some mr.rule ∧
      mr.margs = major.getAppArgs ∧
      major.getAppArgs.length = mr.rule.ctorParams + mr.rule.nfields := by
  unfold iotaMajorRuleIdx at heq
  simp only [collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args] at heq
  cases hhd : exprAsConst? major.getAppFn with
  | none => simp only [hhd] at heq; exact nomatch heq
  | some hd =>
    simp only [hhd] at heq
    have hfn := exprAsConst?_eq_some hhd
    rw [hag hd.name] at heq
    cases hf : env.find? hd.name with
    | none => simp only [hf] at heq; exact nomatch heq
    | some cicj =>
      simp only [hf] at heq
      cases hcp : ciAsCtorInfo? cicj with
      | none => simp only [hcp] at heq; exact nomatch heq
      | some cp =>
        simp only [hcp] at heq
        have hci := ciAsCtorInfo?_eq_some hcp; subst hci
        rw [findRecRuleByCtor_eq] at heq
        cases hrl : rules.find? (fun r' => r'.ctor == hd.name) with
        | none => simp only [hrl] at heq; exact nomatch heq
        | some rl =>
          simp only [hrl, natBeq_eq_beq] at heq
          by_cases hlen : (major.getAppArgs.length == rl.ctorParams + rl.nfields) = true
          · rw [if_pos hlen] at heq
            obtain rfl := Option.some.inj heq
            exact ⟨cp.nParams, cp.nFields, hfn, hf, hrl, rfl, eq_of_beq hlen⟩
          · rw [if_neg hlen] at heq; exact nomatch heq

private theorem structEtaHeadIdx_spec {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {a wtb : Expr md} {h : StructEtaHead md}
    (heq : structEtaHeadIdx final limit a wtb = some h) :
    ∃ c cvc cnP cnF,
      a.getAppFn = .const c h.us ∧
      env.find? c = some (.ctorInfo cvc cnP cnF) ∧
      h.aArgs = a.getAppArgs ∧
      a.getAppArgs.length = cnP + cnF ∧
      wtb.getAppFn = .const h.T h.us' ∧
      env.find? h.T = some (.indInfo h.cvT h.caps) ∧
      h.wArgs = wtb.getAppArgs ∧
      h.caps.eta = true ∧ h.caps.etaCtor = some c ∧
      reservedBasisNames.contains h.T = false ∧
      reservedBasisNames.contains c = false ∧
      wtb.getAppArgs.length = h.caps.etaParams ∧
      h.us'.length = h.cvT.levelParams.length ∧
      cvc.levelParams = h.cvT.levelParams ∧
      (towerSlotsAll env h.T h.caps.etaFields || recSlotsAll env h.T h.caps.etaFields) = true := by
  unfold structEtaHeadIdx at heq
  simp only [collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args] at heq
  cases hhda : exprAsConst? a.getAppFn with
  | none => simp only [hhda] at heq; exact nomatch heq
  | some hda =>
    simp only [hhda] at heq
    have hafn := exprAsConst?_eq_some hhda
    rw [hag hda.name] at heq
    cases hfc : env.find? hda.name with
    | none => simp only [hfc] at heq; exact nomatch heq
    | some cic =>
      simp only [hfc] at heq
      cases hcp : ciAsCtorInfo? cic with
      | none => simp only [hcp] at heq; exact nomatch heq
      | some cp =>
        simp only [hcp] at heq
        have hcic := ciAsCtorInfo?_eq_some hcp; subst hcic
        simp only [natBeq_eq_beq] at heq
        by_cases hal : (a.getAppArgs.length == cp.nParams + cp.nFields) = true
        · rw [if_pos hal] at heq
          cases hhdw : exprAsConst? wtb.getAppFn with
          | none => simp only [hhdw] at heq; exact nomatch heq
          | some hdw =>
            simp only [hhdw] at heq
            have hwfn := exprAsConst?_eq_some hhdw
            rw [hag hdw.name] at heq
            cases hfT : env.find? hdw.name with
            | none => simp only [hfT] at heq; exact nomatch heq
            | some ciT =>
              simp only [hfT] at heq
              cases hip : ciAsIndInfo? ciT with
              | none => simp only [hip] at heq; exact nomatch heq
              | some ip =>
                simp only [hip] at heq
                have hciT := ciAsIndInfo?_eq_some hip; subst hciT
                simp only [optKeyEqFO_eq, keyListContainsFO_eq, natBeq_eq_beq, natListEqFO_eq,
                  towerSlotsAllIdx_eq hag, recSlotsAllIdx_eq hag] at heq
                by_cases hc : (ip.caps.eta && ip.caps.etaCtor == some hda.name &&
                    !reservedBasisNames.contains hdw.name &&
                    !reservedBasisNames.contains hda.name &&
                    wtb.getAppArgs.length == ip.caps.etaParams &&
                    hdw.levels.length == ip.cv.levelParams.length &&
                    cp.cv.levelParams == ip.cv.levelParams &&
                    (towerSlotsAll env hdw.name ip.caps.etaFields ||
                      recSlotsAll env hdw.name ip.caps.etaFields)) = true
                · rw [if_pos hc] at heq
                  obtain rfl := Option.some.inj heq
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                  obtain ⟨⟨⟨⟨⟨⟨⟨heta, hctor⟩, hrT⟩, hrc⟩, hwl⟩, husl⟩, hclps⟩, hslots⟩ := hc
                  exact ⟨hda.name, cp.cv, cp.nParams, cp.nFields, hafn, hfc, rfl,
                    eq_of_beq hal, hwfn, hfT, rfl, heta, hctor, hrT, hrc, hwl, husl, hclps, hslots⟩
                · rw [if_neg hc] at heq; exact nomatch heq
        · rw [if_neg hal] at heq; exact nomatch heq

private theorem structUnitHeadIdx_spec {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    {wta : Expr md} {h : StructUnitHead md}
    (heq : structUnitHeadIdx final limit wta = some h) :
    ∃ T caps,
      wta.getAppFn = .const T h.us' ∧
      env.find? T = some (.indInfo h.cvT caps) ∧
      h.wArgs = wta.getAppArgs ∧
      caps.unitlike = true ∧
      reservedBasisNames.contains T = false ∧
      wta.getAppArgs.length = caps.unitParams ∧
      h.us'.length = h.cvT.levelParams.length := by
  unfold structUnitHeadIdx at heq
  simp only [collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args] at heq
  cases hhd : exprAsConst? wta.getAppFn with
  | none => simp only [hhd] at heq; exact nomatch heq
  | some hd =>
    simp only [hhd] at heq
    have hfn := exprAsConst?_eq_some hhd
    rw [hag hd.name] at heq
    cases hfT : env.find? hd.name with
    | none => simp only [hfT] at heq; exact nomatch heq
    | some ciT =>
      simp only [hfT] at heq
      cases hip : ciAsIndInfo? ciT with
      | none => simp only [hip] at heq; exact nomatch heq
      | some ip =>
        simp only [hip] at heq
        have hciT := ciAsIndInfo?_eq_some hip; subst hciT
        simp only [keyListContainsFO_eq, natBeq_eq_beq] at heq
        by_cases hc : (ip.caps.unitlike && !reservedBasisNames.contains hd.name &&
            wta.getAppArgs.length == ip.caps.unitParams &&
            hd.levels.length == ip.cv.levelParams.length) = true
        · rw [if_pos hc] at heq
          obtain rfl := Option.some.inj heq
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          obtain ⟨⟨⟨hul, hrT⟩, hlen⟩, husl⟩ := hc
          exact ⟨hd.name, ip.caps, hfn, hfT, rfl, hul, hrT, hlen, husl⟩
        · rw [if_neg hc] at heq; exact nomatch heq

private theorem sameHeadMatchFO_const {a' b' : Expr md} {us us' : List Level}
    {as bs : List (Expr md)}
    (h : sameHeadMatchFO a' b' = .constEq us us' as bs) :
    ∃ n, a'.getAppFn = .const n us ∧ b'.getAppFn = .const n us' ∧
      as = a'.getAppArgs ∧ bs = b'.getAppArgs := by
  unfold sameHeadMatchFO at h
  simp only [collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args] at h
  by_cases hsah : sameAppHeadFast a' b' = true
  · rw [if_pos hsah] at h
    cases haf : a'.getAppFn with
    | const n us₀ =>
      simp only [haf] at h
      cases hbf : exprAsConst? b'.getAppFn with
      | none => simp only [hbf] at h; exact nomatch h
      | some hd =>
        simp only [hbf, keyEqFO_eq, natBeq_eq_beq] at h
        have hbf' := exprAsConst?_eq_some hbf
        by_cases hnl : (n == hd.name && a'.getAppArgs.length == b'.getAppArgs.length) = true
        · rw [if_pos hnl] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := SameHeadAction.constEq.inj h
          obtain ⟨hnn, _⟩ := Bool.and_eq_true _ _ |>.mp hnl
          have hname := eq_of_beq hnn
          rw [← hname] at hbf'
          exact ⟨n, rfl, hbf', rfl, rfl⟩
        · rw [if_neg hnl] at h; exact nomatch h
    | fvar i ty₁ =>
      simp only [haf] at h
      cases hbf : exprAsFvarIdx? b'.getAppFn with
      | none => simp only [hbf] at h; exact nomatch h
      | some j =>
        simp only [hbf] at h
        split at h <;> exact nomatch h
    | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => simp only [haf] at h; exact nomatch h
  · rw [if_neg hsah] at h; exact nomatch h

private theorem sameHeadMatchFO_fvar {a' b' : Expr md} {as bs : List (Expr md)}
    (h : sameHeadMatchFO a' b' = .fvarEq as bs) :
    ∃ i ty₁ ty₂, a'.getAppFn = .fvar i ty₁ ∧ b'.getAppFn = .fvar i ty₂ ∧
      as = a'.getAppArgs ∧ bs = b'.getAppArgs := by
  unfold sameHeadMatchFO at h
  simp only [collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args] at h
  by_cases hsah : sameAppHeadFast a' b' = true
  · rw [if_pos hsah] at h
    cases haf : a'.getAppFn with
    | const n us₀ =>
      simp only [haf] at h
      cases hbf : exprAsConst? b'.getAppFn with
      | none => simp only [hbf] at h; exact nomatch h
      | some hd =>
        simp only [hbf] at h
        split at h <;> exact nomatch h
    | fvar i ty₁ =>
      simp only [haf] at h
      cases hbf : exprAsFvarIdx? b'.getAppFn with
      | none => simp only [hbf] at h; exact nomatch h
      | some j =>
        simp only [hbf, natBeq_eq_beq] at h
        obtain ⟨ty₂, hbf'⟩ := exprAsFvarIdx?_eq_some hbf
        by_cases hij : (i == j && a'.getAppArgs.length == b'.getAppArgs.length) = true
        · rw [if_pos hij] at h
          obtain ⟨rfl, rfl⟩ := SameHeadAction.fvarEq.inj h
          obtain ⟨hij', _⟩ := Bool.and_eq_true _ _ |>.mp hij
          have heq := eq_of_beq hij'
          rw [← heq] at hbf'
          exact ⟨i, ty₁, ty₂, rfl, hbf', rfl, rfl⟩
        · rw [if_neg hij] at h; exact nomatch h
    | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => simp only [haf] at h; exact nomatch h
  · rw [if_neg hsah] at h; exact nomatch h

private def StuckActionSpec (env : Env md) (d : Nat) (a' b' : Expr md) : StuckAction md → Prop
  | .okTrue => DefEq env d a' b'
  | .okFalse => True
  | .eqLevel u v => (∀ φ, Level.eval φ u = Level.eval φ v) → DefEq env d a' b'
  | .eqConst us us' => (∀ φ, Level.EvalEqList φ us us') → DefEq env d a' b'
  | .defeqPair x y => DefEq env d x y → DefEq env d a' b'
  | .strLitL st =>
      strLitSupported env = true → DefEq env d (strLitToConstructor st) b' → DefEq env d a' b'
  | .strLitR st =>
      strLitSupported env = true → DefEq env d a' (strLitToConstructor st) → DefEq env d a' b'
  | .binders _ ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      DefEq env d ty₁ ty₂ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂)) (body₂.instantiate1 (.fvar d ty₂)) →
      m₁.pw = m₂.pw → DefEq env d a' b'
  | .appApp fn₁ fn₂ as₁ as₂ =>
      fn₁ = a'.getAppFn ∧ fn₂ = b'.getAppFn ∧ as₁ = a'.getAppArgs ∧ as₂ = b'.getAppArgs
  | .projSub e₁ e₂ => DefEq env d e₁ e₂ → DefEq env d a' b'
  | .etaL ty₁ body₁ m₁ => a' = .lam ty₁ body₁ m₁
  | .etaR ty₂ body₂ m₂ => b' = .lam ty₂ body₂ m₂
  | .irrel => True

private theorem stuckEtaROrIrrel_spec (env : Env md) (d : Nat) (a' b' : Expr md) :
    StuckActionSpec env d a' b' (stuckEtaROrIrrel b') := by
  cases b' <;> simp [stuckEtaROrIrrel, StuckActionSpec]

private theorem classifyStuckFO_spec (env : Env md) (d : Nat) (a' b' : Expr md) :
    StuckActionSpec env d a' b' (classifyStuckFO a' b') := by
  unfold classifyStuckFO
  cases a' with
  | sort u =>
    cases b' with
    | sort v => exact fun h => .sort h
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => exact stuckEtaROrIrrel_spec env d _ _
  | fvar i ty₁ =>
    cases b' with
    | fvar j ty₂ =>
      dsimp only [exprAsFvarIdx?]
      by_cases hij : Nat.beq i j = true
      · rw [if_pos hij]
        obtain rfl := Nat.eq_of_beq_eq_true hij
        exact .fvar
      · rw [if_neg hij]; trivial
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => exact stuckEtaROrIrrel_spec env d _ _
  | forallE ty₁ body₁ m₁ =>
    cases b' with
    | forallE ty₂ body₂ m₂ => exact fun h1 h2 h3 => .forallE h1 h2 h3
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => exact stuckEtaROrIrrel_spec env d _ _
  | lam ty₁ body₁ m₁ =>
    cases b' with
    | lam ty₂ body₂ m₂ => exact fun h1 h2 h3 => .lam h1 h2 h3
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | proj s₁ i₁ e₁ =>
    cases b' with
    | proj s₂ i₂ e₂ =>
      dsimp only [exprAsProj?]
      by_cases hsi : (keyEqFO s₁ s₂ && Nat.beq i₁ i₂) = true
      · rw [if_pos hsi]
        simp only [Bool.and_eq_true, keyEqFO_eq, natBeq_eq_true, beq_iff_eq] at hsi
        obtain ⟨rfl, rfl⟩ := hsi
        exact fun h => .proj h
      · rw [if_neg hsi]; trivial
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ => exact stuckEtaROrIrrel_spec env d _ _
  | bvar _ | letE _ _ _ _ => exact stuckEtaROrIrrel_spec env d _ _
  | const n us =>
    cases b' with
    | lit l₂ =>
      cases l₂ with
      | natVal k =>
        cases us with
        | nil =>
          dsimp only
          by_cases hc : keyEqFO n natZeroName = true
          · rw [if_pos hc]
            have hn : n = natZeroName := eq_of_beq (keyEqFO_eq n natZeroName ▸ hc)
            subst hn
            by_cases hk : Nat.beq k 0 = true
            · rw [if_pos hk]
              obtain rfl := Nat.eq_of_beq_eq_true hk
              exact .natZeroR
            · rw [if_neg hk]; trivial
          · rw [if_neg hc]; trivial
        | cons _ _ => trivial
      | strVal _ => trivial
    | const n' us' =>
      dsimp only
      by_cases hc : keyEqFO n n' = true
      · rw [if_pos hc]
        have hn : n = n' := eq_of_beq (keyEqFO_eq n n' ▸ hc)
        subst hn
        exact fun h => .const h
      · rw [if_neg hc]; trivial
    | lam ty₂ body₂ m₂ => rfl
    | bvar _ | fvar _ _ | sort _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | lit l₁ =>
    cases b' with
    | lit l₂ =>
      dsimp only
      by_cases hl : litEqFO l₁ l₂ = true
      · rw [if_pos hl]
        have heq : l₁ = l₂ := eq_of_beq (litEqFO_eq l₁ l₂ ▸ hl)
        subst heq; exact .lit
      · rw [if_neg hl]; trivial
    | const c us =>
      cases l₁ with
      | natVal n =>
        cases us with
        | nil =>
          dsimp only
          by_cases hc : keyEqFO c natZeroName = true
          · rw [if_pos hc]
            have hcn : c = natZeroName := eq_of_beq (keyEqFO_eq c natZeroName ▸ hc)
            subst hcn
            by_cases hn : Nat.beq n 0 = true
            · rw [if_pos hn]
              obtain rfl := Nat.eq_of_beq_eq_true hn
              exact .natZero
            · rw [if_neg hn]; trivial
          · rw [if_neg hc]; trivial
        | cons _ _ => trivial
      | strVal _ => trivial
    | app f x =>
      dsimp only
      cases hhd : exprAsConst? f with
      | none => trivial
      | some hd =>
        have hf := exprAsConst?_eq_some hhd
        rcases hd with ⟨hdName, hdLevels⟩
        subst hf
        cases hdLevels with
        | cons _ _ => trivial
        | nil =>
          cases l₁ with
          | natVal n =>
            cases n with
            | zero => trivial
            | succ k =>
              dsimp only
              by_cases hc : keyEqFO hdName natSuccName = true
              · rw [if_pos hc]
                have hn : hdName = natSuccName := eq_of_beq (keyEqFO_eq hdName natSuccName ▸ hc)
                subst hn
                exact fun h => .natSucc h
              · rw [if_neg hc]; trivial
          | strVal st =>
            dsimp only
            by_cases hc : keyEqFO hdName stringOfListName = true
            · rw [if_pos hc]
              exact fun hsup hde => .strLitL hsup hde
            · rw [if_neg hc]; trivial
    | lam ty₂ body₂ m₂ => rfl
    | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | app f₁ a₁ =>
    cases b' with
    | lit l₂ =>
      dsimp only
      cases hhd : exprAsConst? f₁ with
      | none => trivial
      | some hd =>
        have hf := exprAsConst?_eq_some hhd
        rcases hd with ⟨hdName, hdLevels⟩
        subst hf
        cases hdLevels with
        | cons _ _ => trivial
        | nil =>
          cases l₂ with
          | natVal n =>
            cases n with
            | zero => trivial
            | succ k =>
              dsimp only
              by_cases hc : keyEqFO hdName natSuccName = true
              · rw [if_pos hc]
                have hn : hdName = natSuccName := eq_of_beq (keyEqFO_eq hdName natSuccName ▸ hc)
                subst hn
                exact fun h => .natSuccR h
              · rw [if_neg hc]; trivial
          | strVal st =>
            dsimp only
            by_cases hc : keyEqFO hdName stringOfListName = true
            · rw [if_pos hc]
              exact fun hsup hde => .strLitR hsup hde
            · rw [if_neg hc]; trivial
    | app f₂ a₂ =>
      dsimp only
      split
      · trivial
      · split
        · exact ⟨collectAppSpineAcc_singleton_fn _ _, collectAppSpineAcc_singleton_fn _ _,
            collectAppSpineAcc_singleton_args _ _, collectAppSpineAcc_singleton_args _ _⟩
        · trivial
    | lam ty₂ body₂ m₂ => rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial

/-! ## Bundled mutual soundness invariant at fuel `fuel` -/

private structure CoreFastSound (prim : PrimEnable) (final : FinalTrie md) (limit : Nat) (env : Env md)
    (fuel : Nat) : Prop where
  reduceNat : ∀ d e out, reduceNatFastP prim fuel final limit d e = .ok (some out) → Red env d e out
  extractNat : ∀ d e n, natLitSupported env = true →
    extractNatFastP prim fuel final limit d e = .ok (some n) → Red env d e (.lit (.natVal n))
  extractInt : ∀ d e s, natLitSupported env = true →
    extractIntFastP prim fuel final limit d e = .ok (some s) → Red env d e (intLitExpr s.toInt)
  extractBvOfNat : ∀ d w e n, natLitSupported env = true →
    extractBvOfNatFastP prim fuel final limit d w e = .ok (some n) →
    Red env d e (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n)))
  extractChar : ∀ d e cp, natLitSupported env = true →
    extractCharFastP prim fuel final limit d e = .ok (some cp) →
    isValidCharScalarFO cp = true ∧
      Red env d e (.app (.const charOfNatName []) (.lit (.natVal cp)))
  foldCharList : ∀ d e buf, strLitSupported env = true →
    foldCharListFastP prim fuel final limit d e = .ok (some buf) →
    ∃ cs : List Char, buf.bytes = cs.flatMap String.utf8EncodeChar ∧ Red env d e (strLitList cs)
  reducePrimUn1 : ∀ d r a out,
    isPrimArity1Role prim r = true → (env.find? (.role r)).isSome = true →
    reducePrimUn1FastP prim fuel final limit d r a = .ok (some out) →
    Red env d (.app (.const (.role r) []) a) out
  reducePrimBin2 : ∀ d r a b out,
    isPrimArity2Role prim r = true → (env.find? (.role r)).isSome = true →
    reducePrimBin2FastP prim fuel final limit d r a b = .ok (some out) →
    Red env d (.app (.app (.const (.role r) []) a) b) out
  reducePrimTri3 : ∀ d r a b c out,
    isPrimArity3Role prim r = true → (env.find? (.role r)).isSome = true →
    reducePrimTri3FastP prim fuel final limit d r a b c = .ok (some out) →
    Red env d (.app (.app (.app (.const (.role r) []) a) b) c) out
  reducePrim : ∀ d e out, reducePrimFastP prim fuel final limit d e = .ok (some out) → Red env d e out
  iotaRec : ∀ d e out, iotaRecFastP prim fuel final limit d e = .ok (some out) → Red env d e out
  majorToCtor : ∀ d recName cv mI rP rules major out,
    env.find? recName = some (.recInfo cv mI rP rules) →
    majorToCtorFastP prim fuel final limit d rules major = .ok out → Red env d major out
  structEtaCertWith : ∀ d a b tb wtb,
    Infer env .io d b tb → Red env d tb wtb →
    structEtaCertWithFastP prim fuel final limit d a b wtb = .ok true → DefEq env d a b
  structEtaCertWith_proj : ∀ d a b wtb T us' cvT caps,
    wtb.getAppFn = .const T us' →
    env.find? T = some (.indInfo cvT caps) →
    towerSlotsAll env T caps.etaFields = false →
    structEtaCertWithFastP prim fuel final limit d a b wtb = .ok true →
    EtaProjCerts env d T us' wtb.getAppArgs b cvT.levelParams (List.range caps.etaFields)
  defeqCore : ∀ d pi a b, defeqCoreFastP prim fuel final limit d pi a b = .ok true → DefEq env d a b
  whnfCore : ∀ d e out, whnfCoreFastP prim fuel final limit d e = .ok out → Red env d e out
  inferIO : ∀ d e t, inferIOFastP prim fuel final limit d e = .ok t → Infer env .io d e t
  structUnitCert : ∀ d a b, structUnitCertFastP prim fuel final limit d a b = .ok true → DefEq env d a b
  proofIrrel : ∀ d a b, proofIrrelFastP prim fuel final limit d a b = .ok true → DefEq env d a b
  propIrrel : ∀ d a b, propIrrelFastP prim fuel final limit d a b = .ok true → DefEq env d a b
  stuckIrrel : ∀ d a b, stuckIrrelFastP prim fuel final limit d a b = .ok true → DefEq env d a b
  defeqStuck : ∀ d a' b', defeqStuckFastP prim fuel final limit d a' b' = .ok true → DefEq env d a' b'
  whnf : ∀ d e out, whnfFastP prim fuel final limit d e = .ok out → Red env d e out
  iotaCertsSpine : ∀ d lic tySpine subsRev args,
    allBVarClosedFO subsRev = true →
    iotaCertsSpineFastP prim fuel final limit d lic tySpine subsRev args = .ok true →
    Certs env d lic (tySpine.instantiateList subsRev 0) args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    structEtaProjCertsFastP prim fuel final limit d T us' targs b lpsT idxs = .ok true →
    EtaProjCerts env d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    etaCertFastP prim fuel final limit d ty₁ body₁ m₁ b = .ok true →
    DefEq env d (.lam ty₁ body₁ m₁) b
  defEqList : ∀ d as bs, defEqListFastP prim fuel final limit d as bs = .ok true →
    DefEqList env d as bs
  defeq : ∀ d pi a b, defeqFastP prim fuel final limit d pi a b = .ok true → DefEq env d a b
  whnfBetaSpine : ∀ d e subsRev args out,
    allBVarClosedFO subsRev = true →
    whnfBetaSpineFastP prim fuel final limit d e subsRev args = .ok out →
    Red env d (Expr.mkAppN (e.instantiateList subsRev 0) args) out
  inferIOAppSpine : ∀ d f tySpine subsRev args out,
    allBVarClosedFO subsRev = true →
    Infer env .io d f (tySpine.instantiateList subsRev 0) →
    inferIOAppSpineFastP prim fuel final limit d tySpine subsRev args = .ok out →
    Infer env .io d (Expr.mkAppN f args) out
  inferIOForallTele : ∀ d e fvsRev u,
    allBVarClosedFO fvsRev = true →
    inferIOForallTeleFastP prim fuel final limit d e fvsRev = .ok u →
    ∃ sb, Infer env .io d (e.instantiateList fvsRev 0) sb ∧ Red env d sb (.sort u)
  inferIOLamTele : ∀ baseDepth k e fvsRev res,
    fvsRev.length = k →
    IsFvarChain baseDepth fvsRev →
    e.fvarRange ≤ baseDepth →
    e.bvarBound ≤ k →
    inferIOLamTeleFastP prim fuel final limit baseDepth k e fvsRev = .ok res →
    ∃ rawTy, Infer env .io (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
      res = rawTy.abstractRange baseDepth k 0
  defeqTele : ∀ d isForall a b fvsRev,
    allBVarClosedFO fvsRev = true →
    defeqTeleFastP prim fuel final limit d isForall a b fvsRev = .ok true →
    DefEq env d (a.instantiateList fvsRev 0) (b.instantiateList fvsRev 0)

/-! ## Step lemmas (one per mutual function) -/

section Steps

variable {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md} {fuel : Nat}

private theorem step_reduceNat (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e out, reduceNatFastP prim (fuel + 1) final limit d e = .ok (some out) → Red env d e out := by
  intro d e out h
  unfold reduceNatFastP at h
  simp only [rawNatLit?FO_eq, natOpResultFO_eq, keyListContainsFO_eq] at h
  cases hsh : classifyNatRedFO e with
  | none => simp only [hsh] at h; exact nomatch h
  | succ arg =>
    simp only [hsh] at h
    have he := classifyNatRedFO_succ hsh; subst he
    by_cases hsup : natLitSupportedIdx final limit = true
    · rw [if_pos hsup] at h
      rw [natLitSupportedIdx_eq hag] at hsup
      cases hw : whnfFastP prim fuel final limit d arg with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hr : rawNatLit? wa with
        | none => simp only [hr] at h; exact nomatch h
        | some n =>
          simp only [hr] at h
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          exact .natSucc hsup (ih.whnf d arg wa hw) hr
    · rw [if_neg hsup] at h; exact nomatch h
  | bin c a arg =>
    simp only [hsh] at h
    have he := classifyNatRedFO_bin hsh; subst he
    by_cases hbin : (isNatBinOp c && natOpStoredIdx final limit c) = true
    · rw [if_pos hbin] at h
      obtain ⟨hmem, hst⟩ := Bool.and_eq_true _ _ |>.mp hbin
      rw [natOpStoredIdx_eq hag] at hst
      cases hwa : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hwa] at h; exact nomatch h
      | ok wa =>
        simp only [hwa] at h
        cases hra : rawNatLit? wa with
        | none => simp only [hra] at h; exact nomatch h
        | some n₁ =>
          simp only [hra] at h
          cases hwb : whnfFastP prim fuel final limit d arg with
          | error _ => simp only [hwb] at h; exact nomatch h
          | ok wb =>
            simp only [hwb] at h
            cases hrb : rawNatLit? wb with
            | none => simp only [hrb] at h; exact nomatch h
            | some n₂ =>
              simp only [hrb] at h
              exact .natOp (isNatBinOp_mem hmem) hst (ih.whnf d a wa hwa) hra
                (ih.whnf d arg wb hwb) hrb (SilentM.ok.inj h)
    · rw [if_neg hbin] at h
      by_cases hwf : (natOpWfNames.contains c && natLitSupportedIdx final limit) = true
      · rw [if_pos hwf] at h
        cases hwa : whnfFastP prim fuel final limit d a with
        | error _ => simp only [hwa] at h; exact nomatch h
        | ok wa =>
          simp only [hwa] at h
          cases hra : rawNatLit? wa with
          | none => simp only [hra] at h; exact nomatch h
          | some _ =>
            simp only [hra] at h
            cases hwb : whnfFastP prim fuel final limit d arg with
            | error _ => simp only [hwb] at h; exact nomatch h
            | ok wb =>
              simp only [hwb] at h
              cases hrb : rawNatLit? wb with
              | none => simp only [hrb] at h; exact nomatch h
              | some _ => simp only [hrb] at h; exact nomatch h
      · rw [if_neg hwf] at h; exact nomatch h

private theorem red_rawNatLit {env : Env md} {d : Nat} {w : Expr md} {n : Nat}
    (hnat : natLitSupported env = true) (hr : rawNatLit? w = some n) :
    Red env d w (.lit (.natVal n)) := by
  cases w with
  | lit l =>
    cases l with
    | natVal k => obtain rfl := Option.some.inj hr; exact .refl
    | strVal _ => exact nomatch hr
  | const c us =>
    cases us with
    | cons _ _ => exact nomatch hr
    | nil =>
      unfold rawNatLit? at hr; dsimp only at hr
      split at hr
      · rename_i hc; subst hc; obtain rfl := Option.some.inj hr
        exact .natZeroLit hnat
      · exact nomatch hr
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | proj _ _ _ => exact nomatch hr

private theorem step_extractNat (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e n, natLitSupported env = true →
      extractNatFastP prim (fuel + 1) final limit d e = .ok (some n) →
      Red env d e (.lit (.natVal n)) := by
  intro d e n hnat h
  unfold extractNatFastP at h
  simp only [rawNatLit?FO_eq] at h
  cases hr : rawNatLit? e with
  | some k =>
    simp only [hr] at h
    obtain rfl := Option.some.inj (SilentM.ok.inj h)
    exact red_rawNatLit hnat hr
  | none =>
    simp only [hr] at h
    cases hw : whnfFastP prim fuel final limit d e with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      exact .trans (ih.whnf d e w hw) (red_rawNatLit hnat (SilentM.ok.inj h))

private theorem step_extractInt (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e s, natLitSupported env = true →
      extractIntFastP prim (fuel + 1) final limit d e = .ok (some s) →
      Red env d e (intLitExpr s.toInt) := by
  intro d e s hnat h
  have hOfNat {x a : Expr md} (hx : Red env d x (.app (.const intOfNatName []) a))
      (h' : (match extractNatFastP prim fuel final limit d a with
             | .error _ => .error ()
             | .ok optN =>
               match optN with
               | some n => .ok (some ⟨false, n⟩)
               | none => .ok none : SilentM md (Option SignedNat)) = .ok (some s)) :
      Red env d x (intLitExpr s.toInt) := by
    cases hn : extractNatFastP prim fuel final limit d a with
    | error _ => simp only [hn] at h'; exact nomatch h'
    | ok optN =>
      simp only [hn] at h'
      cases optN with
      | none => exact nomatch h'
      | some n =>
        obtain rfl := Option.some.inj (SilentM.ok.inj h')
        rw [SignedNat.toInt_false]
        exact .trans hx (.appArg (ih.extractNat d a n hnat hn))
  have hNegSucc {x a : Expr md} (hx : Red env d x (.app (.const intNegSuccName []) a))
      (h' : (match extractNatFastP prim fuel final limit d a with
             | .error _ => .error ()
             | .ok optN =>
               match optN with
               | some n => .ok (some ⟨true, n + 1⟩)
               | none => .ok none : SilentM md (Option SignedNat)) = .ok (some s)) :
      Red env d x (intLitExpr s.toInt) := by
    cases hn : extractNatFastP prim fuel final limit d a with
    | error _ => simp only [hn] at h'; exact nomatch h'
    | ok optN =>
      simp only [hn] at h'
      cases optN with
      | none => exact nomatch h'
      | some n =>
        obtain rfl := Option.some.inj (SilentM.ok.inj h')
        have hti : (SignedNat.mk true (n + 1)).toInt = Int.negSucc n := rfl
        rw [hti]
        exact .trans hx (.appArg (ih.extractNat d a n hnat hn))
  unfold extractIntFastP at h
  cases hm : matchIntCtorFO e with
  | ofNat a =>
    simp only [hm] at h
    exact hOfNat (matchIntCtorFO_ofNat hm ▸ .refl) h
  | negSucc a =>
    simp only [hm] at h
    exact hNegSucc (matchIntCtorFO_negSucc hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hw : whnfFastP prim fuel final limit d e with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      cases hmw : matchIntCtorFO w with
      | ofNat a =>
        simp only [hmw] at h
        exact hOfNat (matchIntCtorFO_ofNat hmw ▸ ih.whnf d e w hw) h
      | negSucc a =>
        simp only [hmw] at h
        exact hNegSucc (matchIntCtorFO_negSucc hmw ▸ ih.whnf d e w hw) h
      | none => simp only [hmw] at h; exact nomatch h

private theorem step_extractBvOfNat (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d w e n, natLitSupported env = true →
      extractBvOfNatFastP prim (fuel + 1) final limit d w e = .ok (some n) →
      Red env d e (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n))) := by
  intro d w e n hnat h
  have hMatch {x : Expr md} {p : BvOfNatParts md}
      (hx : Red env d x (.app (.app (.const bitVecOfNatName []) p.width) p.val))
      (h' : (match extractNatFastP prim fuel final limit d p.width with
             | .error _ => .error ()
             | .ok optW =>
               match optW with
               | some vw =>
                 if Nat.beq vw w then extractNatFastP prim fuel final limit d p.val
                 else .ok none
               | none => .ok none : SilentM md (Option Nat)) = .ok (some n)) :
      Red env d x (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n))) := by
    cases hw : extractNatFastP prim fuel final limit d p.width with
    | error _ => simp only [hw] at h'; exact nomatch h'
    | ok optW =>
      simp only [hw] at h'
      cases optW with
      | none => exact nomatch h'
      | some vw =>
        dsimp only at h'
        by_cases heq : Nat.beq vw w = true
        · rw [if_pos heq] at h'
          obtain rfl : vw = w := Nat.eq_of_beq_eq_true heq
          exact .trans hx
            (.trans (.appFn (.appArg (ih.extractNat d p.width vw hnat hw)))
              (.appArg (ih.extractNat d p.val n hnat h')))
        · rw [if_neg heq] at h'; exact nomatch h'
  unfold extractBvOfNatFastP at h
  cases hm : matchBvOfNatFO e with
  | some p =>
    simp only [hm] at h
    exact hMatch (matchBvOfNatFO_some hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hwc : whnfCoreFastP prim fuel final limit d e with
    | error _ => simp only [hwc] at h; exact nomatch h
    | ok w1 =>
      simp only [hwc] at h
      cases hmw : matchBvOfNatFO w1 with
      | some p =>
        simp only [hmw] at h
        exact hMatch (matchBvOfNatFO_some hmw ▸ ih.whnfCore d e w1 hwc) h
      | none =>
        simp only [hmw] at h
        rw [unfoldDefinitionIdx_eq hag] at h
        cases hud : unfoldDefinition env w1 with
        | none => simp only [hud] at h; exact nomatch h
        | some w2 =>
          simp only [hud] at h
          exact .trans (ih.whnfCore d e w1 hwc)
            (.trans (.delta hud) (ih.extractBvOfNat d w w2 n hnat h))

private theorem step_extractChar (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e cp, natLitSupported env = true →
      extractCharFastP prim (fuel + 1) final limit d e = .ok (some cp) →
      isValidCharScalarFO cp = true ∧
        Red env d e (.app (.const charOfNatName []) (.lit (.natVal cp))) := by
  intro d e cp hnat h
  have hMatch {x a : Expr md} (hx : Red env d x (.app (.const charOfNatName []) a))
      (h' : (match extractNatFastP prim fuel final limit d a with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | some c => if isValidCharScalarFO c then .ok (some c) else .ok none
               | none => .ok none : SilentM md (Option Nat)) = .ok (some cp)) :
      isValidCharScalarFO cp = true ∧
        Red env d x (.app (.const charOfNatName []) (.lit (.natVal cp))) := by
    cases hn : extractNatFastP prim fuel final limit d a with
    | error _ => simp only [hn] at h'; exact nomatch h'
    | ok optCp =>
      simp only [hn] at h'
      cases optCp with
      | none => exact nomatch h'
      | some c =>
        dsimp only at h'
        by_cases hv : isValidCharScalarFO c = true
        · rw [if_pos hv] at h'
          obtain rfl := Option.some.inj (SilentM.ok.inj h')
          exact ⟨hv, .trans hx (.appArg (ih.extractNat d a c hnat hn))⟩
        · rw [if_neg hv] at h'; exact nomatch h'
  unfold extractCharFastP at h
  cases hm : matchCharOfNatFO e with
  | some a =>
    simp only [hm] at h
    exact hMatch (matchCharOfNatFO_some hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hwc : whnfCoreFastP prim fuel final limit d e with
    | error _ => simp only [hwc] at h; exact nomatch h
    | ok w1 =>
      simp only [hwc] at h
      cases hmw : matchCharOfNatFO w1 with
      | some a =>
        simp only [hmw] at h
        exact hMatch (matchCharOfNatFO_some hmw ▸ ih.whnfCore d e w1 hwc) h
      | none =>
        simp only [hmw] at h
        have hUnfold (hu : (match unfoldDefinitionIdx final limit w1 with
            | some w2 => extractCharFastP prim fuel final limit d w2
            | none => .ok none) = .ok (some cp)) :
            isValidCharScalarFO cp = true ∧
              Red env d e (.app (.const charOfNatName []) (.lit (.natVal cp))) := by
          rw [unfoldDefinitionIdx_eq hag] at hu
          cases hud : unfoldDefinition env w1 with
          | none => simp only [hud] at hu; exact nomatch hu
          | some w2 =>
            simp only [hud] at hu
            obtain ⟨hv, hr⟩ := ih.extractChar d w2 cp hnat hu
            exact ⟨hv, .trans (ih.whnfCore d e w1 hwc) (.trans (.delta hud) hr)⟩
        by_cases hpc : (prim.any && isPrimRedCandidate prim w1) = true
        · rw [if_pos hpc] at h
          cases hrp : reducePrimFastP prim fuel final limit d w1 with
          | error _ => simp only [hrp] at h; exact nomatch h
          | ok optR =>
            simp only [hrp] at h
            cases optR with
            | some w2 =>
              obtain ⟨hv, hr⟩ := ih.extractChar d w2 cp hnat h
              exact ⟨hv, .trans (ih.whnfCore d e w1 hwc) (.trans (ih.reducePrim d w1 w2 hrp) hr)⟩
            | none => exact hUnfold h
        · rw [if_neg hpc] at h
          exact hUnfold h

private theorem step_foldCharList (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e buf, strLitSupported env = true →
      foldCharListFastP prim (fuel + 1) final limit d e = .ok (some buf) →
      ∃ cs : List Char, buf.bytes = cs.flatMap String.utf8EncodeChar ∧
        Red env d e (strLitList cs) := by
  intro d e buf hstr h
  have hnat := natLitSupported_of_strLitSupported hstr
  have hTyRed : ∀ tyE : Expr md,
      (if isCharConstFO tyE then .ok true
       else
         match whnfFastP prim fuel final limit d tyE with
         | .error _ => .error ()
         | .ok wTy => .ok (isCharConstFO wTy) : SilentM md Bool) = .ok true →
      Red env d tyE (.const charName []) := by
    intro tyE ht
    by_cases hc : isCharConstFO tyE = true
    · exact isCharConstFO_eq_true hc ▸ .refl
    · rw [if_neg hc] at ht
      cases hw : whnfFastP prim fuel final limit d tyE with
      | error _ => simp only [hw] at ht; exact nomatch ht
      | ok wTy =>
        simp only [hw] at ht
        exact isCharConstFO_eq_true (SilentM.ok.inj ht) ▸ ih.whnf d tyE wTy hw
  have hAfterStep : ∀ (st : CharListStep md),
      (match st with
       | .none => True
       | .nil tyE => Red env d e (.app (.const listNilName [.zero]) tyE)
       | .cons tyE chE tlE =>
         Red env d e (.app (.app (.app (.const listConsName [.zero]) tyE) chE) tlE)) →
      (match st with
       | .none => .ok none
       | .nil tyE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else
             match whnfFastP prim fuel final limit d tyE with
             | .error _ => .error ()
             | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | true => .ok (some Utf8Buf.empty)
           | false => .ok none
       | .cons tyE chE tlE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else
             match whnfFastP prim fuel final limit d tyE with
             | .error _ => .error ()
             | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | false => .ok none
           | true =>
             match extractCharFastP prim fuel final limit d chE with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | none => .ok none
               | some cp =>
                 match hcp : isValidCharScalarFO cp with
                 | false => .ok none
                 | true =>
                   match foldCharListFastP prim fuel final limit d tlE with
                   | .error _ => .error ()
                   | .ok optTl =>
                     match optTl with
                     | none => .ok none
                     | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf)) :
        SilentM md (Option Utf8Buf)) = .ok (some buf) →
      ∃ cs : List Char, buf.bytes = cs.flatMap String.utf8EncodeChar ∧
        Red env d e (strLitList cs) := by
    intro st hst h'
    cases st with
    | none => exact nomatch h'
    | nil tyE =>
      dsimp only at h'
      cases htok : (if isCharConstFO tyE then SilentM.ok true
          else match whnfFastP prim fuel final limit d tyE with
            | .error _ => SilentM.error ()
            | .ok wTy => SilentM.ok (isCharConstFO wTy) : SilentM md Bool) with
      | error _ => simp only [htok] at h'; exact nomatch h'
      | ok ok =>
        simp only [htok] at h'
        cases ok with
        | false => exact nomatch h'
        | true =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h')
          exact ⟨[], rfl, .trans hst (.appArg (hTyRed tyE htok))⟩
    | cons tyE chE tlE =>
      dsimp only at h'
      cases htok : (if isCharConstFO tyE then SilentM.ok true
          else match whnfFastP prim fuel final limit d tyE with
            | .error _ => SilentM.error ()
            | .ok wTy => SilentM.ok (isCharConstFO wTy) : SilentM md Bool) with
      | error _ => simp only [htok] at h'; exact nomatch h'
      | ok ok =>
        simp only [htok] at h'
        cases ok with
        | false => exact nomatch h'
        | true =>
          cases hch : extractCharFastP prim fuel final limit d chE with
          | error _ => simp only [hch] at h'; exact nomatch h'
          | ok optCp =>
            simp only [hch] at h'
            cases optCp with
            | none => exact nomatch h'
            | some cp =>
              dsimp only at h'
              split at h'
              · exact nomatch h'
              · rename_i hcp
                cases htl : foldCharListFastP prim fuel final limit d tlE with
                | error _ => simp only [htl] at h'; exact nomatch h'
                | ok optTl =>
                  simp only [htl] at h'
                  cases optTl with
                  | none => exact nomatch h'
                  | some tlBuf =>
                    obtain rfl := Option.some.inj (SilentM.ok.inj h')
                    obtain ⟨_, hredCh⟩ := ih.extractChar d chE cp hnat hch
                    obtain ⟨cs, htlBytes, hredTl⟩ := ih.foldCharList d tlE tlBuf hstr htl
                    let ch : Char := Char.ofNatAux cp (isValidCharScalarFO_valid hcp)
                    have hchNat : ch.toNat = cp := rfl
                    refine ⟨ch :: cs, ?_, ?_⟩
                    · change primUtf8EncodePrepend (UInt32.ofNat cp).toNat tlBuf.bytes =
                        String.utf8EncodeChar ch ++ cs.flatMap String.utf8EncodeChar
                      rw [uint32_ofNat_toNat_of_valid hcp, ← hchNat,
                        primUtf8EncodePrepend_char ch tlBuf.bytes, htlBytes]
                    · have htyR := hTyRed tyE htok
                      rw [← hchNat] at hredCh
                      exact .trans hst
                        (.trans (.appFn (.appFn (.appArg htyR)))
                          (.trans (.appFn (.appArg hredCh)) (.appArg hredTl)))
  unfold foldCharListFastP at h
  cases hm : matchCharListHeadFO e with
  | nil tyE =>
    simp only [hm] at h
    exact hAfterStep (.nil tyE) (matchCharListHeadFO_nil hm ▸ .refl) h
  | cons tyE chE tlE =>
    simp only [hm] at h
    exact hAfterStep (.cons tyE chE tlE) (matchCharListHeadFO_cons hm ▸ .refl) h
  | none =>
    simp only [hm] at h
    cases hw : whnfFastP prim fuel final limit d e with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      cases hmw : matchCharListHeadFO w with
      | none => simp only [hmw] at h; exact nomatch h
      | nil tyE =>
        simp only [hmw] at h
        have hred : Red env d e (.app (.const listNilName [.zero]) tyE) :=
          matchCharListHeadFO_nil hmw ▸ ih.whnf d e w hw
        exact hAfterStep (.nil tyE) hred h
      | cons tyE chE tlE =>
        simp only [hmw] at h
        have hred : Red env d e (.app (.app (.app (.const listConsName [.zero]) tyE) chE) tlE) :=
          matchCharListHeadFO_cons hmw ▸ ih.whnf d e w hw
        exact hAfterStep (.cons tyE chE tlE) hred h

private theorem step_reducePrimUn1 (hag : EnvAgree final limit env)
    (hprim : PrimEnableValid prim env) (ih : CoreFastSound prim final limit env fuel) :
    ∀ d r a out,
      isPrimArity1Role prim r = true → (env.find? (.role r)).isSome = true →
      reducePrimUn1FastP prim (fuel + 1) final limit d r a = .ok (some out) →
      Red env d (.app (.const (.role r) []) a) out := by
  intro d r a out hrole hfind h
  unfold reducePrimUn1FastP at h
  by_cases h1 : roleEqFO r .stringOfList = true
  · rw [if_pos h1] at h
    obtain rfl : r = .stringOfList := by rw [roleEqFO_eq, beq_iff_eq] at h1; exact h1
    by_cases hs : strLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [strLitSupportedIdx_eq hag] at hs
      cases hf : foldCharListFastP prim fuel final limit d a with
      | error _ => simp only [hf] at h; exact nomatch h
      | ok optBuf =>
        simp only [hf] at h
        cases optBuf with
        | none => exact nomatch h
        | some buf =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          obtain ⟨cs, hbytes, hredA⟩ := ih.foldCharList d a buf hs hf
          have hstrEq : buf.toString = String.ofList cs := utf8Buf_toString_of_chars buf cs hbytes
          have htlEq : buf.toString.toList = cs := by rw [hstrEq, String.toList_ofList]
          have hctor : strLitToConstructor (md := md) buf.toString =
              .app (.const stringOfListName []) (strLitList cs) := by
            rw [strLitToConstructor_eq, htlEq]
          exact .trans (.appArg hredA) (hctor ▸ .strLitFold hs)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h1] at h
  by_cases h2 : roleEqFO r .intNeg = true
  · rw [if_pos h2] at h
    obtain rfl : r = .intNeg := by rw [roleEqFO_eq, beq_iff_eq] at h2; exact h2
    have hInt : IntPrimEqns env := hprim.1 hrole
    by_cases hs : intCtorsSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [intCtorsSupportedIdx_eq hag] at hs
      cases ha : extractIntFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optA =>
        simp only [ha] at h
        cases optA with
        | none => exact nomatch h
        | some sa =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          rw [mkIntExpr_eq, primIntNeg_toInt]
          exact .trans (.appArg (ih.extractInt d a sa (natLitSupported_of_intCtorsSupported hs) ha))
            (hInt.intNeg d sa.toInt hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h2] at h
  by_cases h3 : roleEqFO r .intNatAbs = true
  · rw [if_pos h3] at h
    obtain rfl : r = .intNatAbs := by rw [roleEqFO_eq, beq_iff_eq] at h3; exact h3
    have hInt : IntPrimEqns env := hprim.1 hrole
    by_cases hs : natLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [natLitSupportedIdx_eq hag] at hs
      cases ha : extractIntFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optA =>
        simp only [ha] at h
        cases optA with
        | none => exact nomatch h
        | some sa =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          rw [primIntNatAbs_eq]
          exact .trans (.appArg (ih.extractInt d a sa hs ha)) (hInt.intNatAbs d sa.toInt hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h3] at h
  by_cases h4 : roleEqFO r .charUtf8Size = true
  · rw [if_pos h4] at h
    obtain rfl : r = .charUtf8Size := by rw [roleEqFO_eq, beq_iff_eq] at h4; exact h4
    have hStr : StrPrimEqns env := hprim.2.2 hrole
    by_cases hs : natLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [natLitSupportedIdx_eq hag] at hs
      cases ha : extractCharFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optCp =>
        simp only [ha] at h
        cases optCp with
        | none => exact nomatch h
        | some cp =>
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          obtain ⟨hcp, hredA⟩ := ih.extractChar d a cp hs ha
          let ch : Char := Char.ofNatAux cp (isValidCharScalarFO_valid hcp)
          have hchNat : ch.toNat = cp := rfl
          rw [← hchNat, primCharUtf8Size_eq ch]
          rw [← hchNat] at hredA
          exact .trans (.appArg hredA) (hStr.charUtf8Size d ch hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h4] at h
  by_cases h5 : roleEqFO r .stringUtf8ByteSize = true
  · rw [if_pos h5] at h
    obtain rfl : r = .stringUtf8ByteSize := by rw [roleEqFO_eq, beq_iff_eq] at h5; exact h5
    have hStr : StrPrimEqns env := hprim.2.2 hrole
    by_cases hs : natLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hw : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at h; exact nomatch h
        | some s =>
          simp only [hsl] at h
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          rw [primBytesLen_eq s]
          exact .trans (.appArg (exprAsStrLit?_eq_some hsl ▸ ih.whnf d a wa hw))
            (hStr.strUtf8ByteSize d s hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h5] at h
  by_cases h6 : roleEqFO r .stringBack = true
  · rw [if_pos h6] at h
    obtain rfl : r = .stringBack := by rw [roleEqFO_eq, beq_iff_eq] at h6; exact h6
    have hStr : StrPrimEqns env := hprim.2.2 hrole
    by_cases hs : strLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hw : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at h; exact nomatch h
        | some s =>
          simp only [hsl] at h
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          rw [primUtf8LastChar_eq s]
          exact .trans (.appArg (exprAsStrLit?_eq_some hsl ▸ ih.whnf d a wa hw))
            (hStr.strBack d s hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h6] at h
  by_cases h7 : roleEqFO r .stringToByteArray = true
  · rw [if_pos h7] at h
    obtain rfl : r = .stringToByteArray := by rw [roleEqFO_eq, beq_iff_eq] at h7; exact h7
    have hStr : StrPrimEqns env := hprim.2.2 hrole
    by_cases hs : strToBASupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hw : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok wa =>
        simp only [hw] at h
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at h; exact nomatch h
        | some s =>
          simp only [hsl] at h
          by_cases hemp : primBytesIsEmpty s.toByteArray.data.toList = true
          · rw [if_pos hemp] at h
            obtain rfl := Option.some.inj (SilentM.ok.inj h)
            have hs0 : s = "" := (primBytesIsEmpty_eq s).mp hemp
            subst hs0
            exact .trans (.appArg (exprAsStrLit?_eq_some hsl ▸ ih.whnf d a wa hw))
              (hStr.strToByteArrayEmpty d hfind)
          · rw [if_neg hemp] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg h7] at h; exact nomatch h

private theorem step_reducePrimBin2 (hag : EnvAgree final limit env)
    (hprim : PrimEnableValid prim env) (ih : CoreFastSound prim final limit env fuel) :
    ∀ d r a b out,
      isPrimArity2Role prim r = true → (env.find? (.role r)).isSome = true →
      reducePrimBin2FastP prim (fuel + 1) final limit d r a b = .ok (some out) →
      Red env d (.app (.app (.const (.role r) []) a) b) out := by
  intro d r a b out hrole hfind h
  unfold reducePrimBin2FastP at h
  by_cases hg1 : (roleEqFO r .intAdd || roleEqFO r .intSub || roleEqFO r .intMul ||
      roleEqFO r .intEdiv || roleEqFO r .intEmod) = true
  · rw [if_pos hg1] at h
    by_cases hs : intCtorsSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [intCtorsSupportedIdx_eq hag] at hs
      have hnat := natLitSupported_of_intCtorsSupported hs
      cases ha : extractIntFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optA =>
        simp only [ha] at h
        cases optA with
        | none => exact nomatch h
        | some sa =>
          cases hb : extractIntFastP prim fuel final limit d b with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok optB =>
            simp only [hb] at h
            cases optB with
            | none => exact nomatch h
            | some sb =>
              dsimp only at h
              have hargs : Red env d (.app (.app (.const (.role r) []) a) b)
                  (.app (.app (.const (.role r) []) (intLitExpr sa.toInt)) (intLitExpr sb.toInt)) :=
                .trans (.appFn (.appArg (ih.extractInt d a sa hnat ha)))
                  (.appArg (ih.extractInt d b sb hnat hb))
              simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg1
              by_cases ha1 : roleEqFO r .intAdd = true
              · rw [if_pos ha1] at h
                obtain rfl : r = .intAdd := by rw [roleEqFO_eq, beq_iff_eq] at ha1; exact ha1
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntAdd_toInt]
                exact .trans hargs ((hprim.1 hrole).intAdd d sa.toInt sb.toInt hfind)
              rw [if_neg ha1] at h
              by_cases ha2 : roleEqFO r .intSub = true
              · rw [if_pos ha2] at h
                obtain rfl : r = .intSub := by rw [roleEqFO_eq, beq_iff_eq] at ha2; exact ha2
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntSub_toInt]
                exact .trans hargs ((hprim.1 hrole).intSub d sa.toInt sb.toInt hfind)
              rw [if_neg ha2] at h
              by_cases ha3 : roleEqFO r .intMul = true
              · rw [if_pos ha3] at h
                obtain rfl : r = .intMul := by rw [roleEqFO_eq, beq_iff_eq] at ha3; exact ha3
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntMul_toInt]
                exact .trans hargs ((hprim.1 hrole).intMul d sa.toInt sb.toInt hfind)
              rw [if_neg ha3] at h
              by_cases ha4 : roleEqFO r .intEdiv = true
              · rw [if_pos ha4] at h
                obtain rfl : r = .intEdiv := by rw [roleEqFO_eq, beq_iff_eq] at ha4; exact ha4
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntEdiv_toInt]
                exact .trans hargs ((hprim.1 hrole).intEdiv d sa.toInt sb.toInt hfind)
              rw [if_neg ha4] at h
              have hr5 : r = .intEmod := by
                simp only [roleEqFO_eq, beq_iff_eq] at ha1 ha2 ha3 ha4
                rcases hg1 with (((rfl | rfl) | rfl) | rfl) | rfl
                · exact absurd rfl ha1
                · exact absurd rfl ha2
                · exact absurd rfl ha3
                · exact absurd rfl ha4
                · rfl
              subst hr5
              obtain rfl := Option.some.inj (SilentM.ok.inj h)
              rw [mkIntExpr_eq, primIntEmod_toInt]
              exact .trans hargs ((hprim.1 hrole).intEmod d sa.toInt sb.toInt hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg1] at h
  by_cases hg2 : (roleEqFO r .intPow || roleEqFO r .intBmod || roleEqFO r .intBdiv) = true
  · rw [if_pos hg2] at h
    by_cases hs : intCtorsSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [intCtorsSupportedIdx_eq hag] at hs
      have hnat := natLitSupported_of_intCtorsSupported hs
      cases ha : extractIntFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optA =>
        simp only [ha] at h
        cases optA with
        | none => exact nomatch h
        | some sa =>
          cases hb : extractNatFastP prim fuel final limit d b with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok optN =>
            simp only [hb] at h
            cases optN with
            | none => exact nomatch h
            | some n =>
              dsimp only at h
              have hargs : Red env d (.app (.app (.const (.role r) []) a) b)
                  (.app (.app (.const (.role r) []) (intLitExpr sa.toInt)) (.lit (.natVal n))) :=
                .trans (.appFn (.appArg (ih.extractInt d a sa hnat ha)))
                  (.appArg (ih.extractNat d b n hnat hb))
              simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg2
              by_cases hb1 : roleEqFO r .intPow = true
              · rw [if_pos hb1] at h
                obtain rfl : r = .intPow := by rw [roleEqFO_eq, beq_iff_eq] at hb1; exact hb1
                by_cases hcap : Nat.ble n primCapMax = true
                · rw [if_pos hcap] at h
                  obtain rfl := Option.some.inj (SilentM.ok.inj h)
                  rw [mkIntExpr_eq, primIntPow_toInt]
                  exact .trans hargs
                    ((hprim.1 hrole).intPow d sa.toInt n (Nat.le_of_ble_eq_true hcap) hfind)
                · rw [if_neg hcap] at h; exact nomatch h
              rw [if_neg hb1] at h
              by_cases hb2 : roleEqFO r .intBmod = true
              · rw [if_pos hb2] at h
                obtain rfl : r = .intBmod := by rw [roleEqFO_eq, beq_iff_eq] at hb2; exact hb2
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [mkIntExpr_eq, primIntBmod_toInt]
                exact .trans hargs ((hprim.1 hrole).intBmod d sa.toInt n hfind)
              rw [if_neg hb2] at h
              have hr3 : r = .intBdiv := by
                simp only [roleEqFO_eq, beq_iff_eq] at hb1 hb2
                rcases hg2 with (rfl | rfl) | rfl
                · exact absurd rfl hb1
                · exact absurd rfl hb2
                · rfl
              subst hr3
              obtain rfl := Option.some.inj (SilentM.ok.inj h)
              rw [mkIntExpr_eq, primIntBdiv_toInt]
              exact .trans hargs ((hprim.1 hrole).intBdiv d sa.toInt n hfind)
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg2] at h
  by_cases hg3 : roleEqFO r .bitVecToNat = true
  · rw [if_pos hg3] at h
    obtain rfl : r = .bitVecToNat := by rw [roleEqFO_eq, beq_iff_eq] at hg3; exact hg3
    have hBv : BitVecPrimEqns env := hprim.2.1 hrole
    by_cases hs : natLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      rw [natLitSupportedIdx_eq hag] at hs
      cases ha : extractNatFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optW =>
        simp only [ha] at h
        cases optW with
        | none => exact nomatch h
        | some w =>
          dsimp only at h
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at h
            cases hb : extractBvOfNatFastP prim fuel final limit d w b with
            | error _ => simp only [hb] at h; exact nomatch h
            | ok optN =>
              simp only [hb] at h
              cases optN with
              | none => exact nomatch h
              | some n =>
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                rw [primBitVecToNat_eq]
                exact .trans (.appFn (.appArg (ih.extractNat d a w hs ha)))
                  (.trans (.appArg (ih.extractBvOfNat d w b n hs hb))
                    (hBv.bitVecToNat d w n (Nat.le_of_ble_eq_true hcap) hfind))
          · rw [if_neg hcap] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg3] at h
  by_cases hg4 : roleEqFO r .stringDecEq = true
  · rw [if_pos hg4] at h
    obtain rfl : r = .stringDecEq := by rw [roleEqFO_eq, beq_iff_eq] at hg4; exact hg4
    have hStr : StrPrimEqns env := hprim.2.2 hrole
    by_cases hs : strDecEqSupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hwa : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hwa] at h; exact nomatch h
      | ok wa =>
        simp only [hwa] at h
        cases hs1 : exprAsStrLit? wa with
        | none => simp only [hs1] at h; exact nomatch h
        | some s₁ =>
          simp only [hs1] at h
          cases hwb : whnfFastP prim fuel final limit d b with
          | error _ => simp only [hwb] at h; exact nomatch h
          | ok wb =>
            simp only [hwb] at h
            cases hs2 : exprAsStrLit? wb with
            | none => simp only [hs2] at h; exact nomatch h
            | some s₂ =>
              simp only [hs2] at h
              by_cases heq : primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList = true
              · rw [if_pos heq] at h
                obtain rfl := Option.some.inj (SilentM.ok.inj h)
                have hsEq : s₁ = s₂ := beq_iff_eq.mp (primBytesEq_eq s₁ s₂ ▸ heq)
                subst hsEq
                exact .trans (.appFn (.appArg (exprAsStrLit?_eq_some hs1 ▸ ih.whnf d a wa hwa)))
                  (.trans (.appArg (exprAsStrLit?_eq_some hs2 ▸ ih.whnf d b wb hwb))
                    (hStr.strDecEqRefl d s₁ hfind))
              · rw [if_neg heq] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg4] at h
  by_cases hg5 : roleEqFO r .stringAppend = true
  · rw [if_pos hg5] at h
    obtain rfl : r = .stringAppend := by rw [roleEqFO_eq, beq_iff_eq] at hg5; exact hg5
    have hStr : StrPrimEqns env := hprim.2.2 hrole
    by_cases hs : strLitSupportedIdx final limit = true
    · rw [if_pos hs] at h
      cases hwa : whnfFastP prim fuel final limit d a with
      | error _ => simp only [hwa] at h; exact nomatch h
      | ok wa =>
        simp only [hwa] at h
        cases hs1 : exprAsStrLit? wa with
        | none => simp only [hs1] at h; exact nomatch h
        | some s₁ =>
          simp only [hs1] at h
          cases hwb : whnfFastP prim fuel final limit d b with
          | error _ => simp only [hwb] at h; exact nomatch h
          | ok wb =>
            simp only [hwb] at h
            cases hs2 : exprAsStrLit? wb with
            | none => simp only [hs2] at h; exact nomatch h
            | some s₂ =>
              simp only [hs2] at h
              obtain rfl := Option.some.inj (SilentM.ok.inj h)
              rw [primStringAppend_eq s₁ s₂]
              exact .trans (.appFn (.appArg (exprAsStrLit?_eq_some hs1 ▸ ih.whnf d a wa hwa)))
                (.trans (.appArg (exprAsStrLit?_eq_some hs2 ▸ ih.whnf d b wb hwb))
                  (hStr.strAppend d s₁ s₂ hfind))
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg5] at h; exact nomatch h

private theorem step_reducePrimTri3 (hag : EnvAgree final limit env)
    (hprim : PrimEnableValid prim env) (ih : CoreFastSound prim final limit env fuel) :
    ∀ d r a b c out,
      isPrimArity3Role prim r = true → (env.find? (.role r)).isSome = true →
      reducePrimTri3FastP prim (fuel + 1) final limit d r a b c = .ok (some out) →
      Red env d (.app (.app (.app (.const (.role r) []) a) b) c) out := by
  intro d r a b c out hrole hfind h
  unfold reducePrimTri3FastP at h
  by_cases hg : roleEqFO r .bitVecUlt = true
  · rw [if_pos hg] at h
    obtain rfl : r = .bitVecUlt := by rw [roleEqFO_eq, beq_iff_eq] at hg; exact hg
    have hBv : BitVecPrimEqns env := hprim.2.1 hrole
    by_cases hs : (natLitSupportedIdx final limit && boolCtorsSupportedIdx final limit) = true
    · rw [if_pos hs] at h
      have hnat : natLitSupported env = true := by
        rw [← natLitSupportedIdx_eq hag]; exact (Bool.and_eq_true _ _ |>.mp hs).1
      cases ha : extractNatFastP prim fuel final limit d a with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok optW =>
        simp only [ha] at h
        cases optW with
        | none => exact nomatch h
        | some w =>
          dsimp only at h
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at h
            cases hb : extractBvOfNatFastP prim fuel final limit d w b with
            | error _ => simp only [hb] at h; exact nomatch h
            | ok optL =>
              simp only [hb] at h
              cases optL with
              | none => exact nomatch h
              | some l =>
                cases hc : extractBvOfNatFastP prim fuel final limit d w c with
                | error _ => simp only [hc] at h; exact nomatch h
                | ok optR =>
                  simp only [hc] at h
                  cases optR with
                  | none => exact nomatch h
                  | some rVal =>
                    obtain rfl := Option.some.inj (SilentM.ok.inj h)
                    have hif : (if primBitVecUlt w l rVal then (boolTrueName : Key md) else boolFalseName) =
                        (if l % 2 ^ w < rVal % 2 ^ w then boolTrueName else boolFalseName) := by
                      rw [primBitVecUlt_eq w l rVal]
                      by_cases hlt : l % 2 ^ w < rVal % 2 ^ w
                      · rw [if_pos (decide_eq_true hlt), if_pos hlt]
                      · rw [if_neg (by rw [decide_eq_false hlt]; decide), if_neg hlt]
                    rw [hif]
                    exact .trans (.appFn (.appFn (.appArg (ih.extractNat d a w hnat ha))))
                      (.trans (.appFn (.appArg (ih.extractBvOfNat d w b l hnat hb)))
                        (.trans (.appArg (ih.extractBvOfNat d w c rVal hnat hc))
                          (hBv.bitVecUlt d w l rVal (Nat.le_of_ble_eq_true hcap) hfind)))
          · rw [if_neg hcap] at h; exact nomatch h
    · rw [if_neg hs] at h; exact nomatch h
  rw [if_neg hg] at h; exact nomatch h

private theorem step_reducePrim (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e out, reducePrimFastP prim (fuel + 1) final limit d e = .ok (some out) →
      Red env d e out := by
  intro d e out h
  unfold reducePrimFastP at h
  cases hcl : classifyPrimRedFO prim e with
  | none => simp only [hcl] at h; exact nomatch h
  | un1 r a =>
    simp only [hcl] at h
    obtain ⟨rfl, hrole⟩ := classifyPrimRedFO_un1 hcl
    by_cases hf : (indexedFind? final limit (.role r)).isSome = true
    · rw [if_pos hf] at h
      rw [hag (.role r)] at hf
      exact ih.reducePrimUn1 d r a out hrole hf h
    · rw [if_neg hf] at h; exact nomatch h
  | bin2 r a b =>
    simp only [hcl] at h
    obtain ⟨rfl, hrole⟩ := classifyPrimRedFO_bin2 hcl
    by_cases hf : (indexedFind? final limit (.role r)).isSome = true
    · rw [if_pos hf] at h
      rw [hag (.role r)] at hf
      exact ih.reducePrimBin2 d r a b out hrole hf h
    · rw [if_neg hf] at h; exact nomatch h
  | tri3 r a b c =>
    simp only [hcl] at h
    obtain ⟨rfl, hrole⟩ := classifyPrimRedFO_tri3 hcl
    by_cases hf : (indexedFind? final limit (.role r)).isSome = true
    · rw [if_pos hf] at h
      rw [hag (.role r)] at hf
      exact ih.reducePrimTri3 d r a b c out hrole hf h
    · rw [if_neg hf] at h; exact nomatch h

private theorem step_iotaCertsSpine (ih : CoreFastSound prim final limit env fuel) :
    ∀ d lic tySpine subsRev args,
      allBVarClosedFO subsRev = true →
      iotaCertsSpineFastP prim (fuel + 1) final limit d lic tySpine subsRev args = .ok true →
      Certs env d lic (tySpine.instantiateList subsRev 0) args := by
  intro d lic tySpine subsRev args hsubs h
  unfold iotaCertsSpineFastP at h
  cases args with
  | nil => exact .nil
  | cons arg rest =>
    dsimp only at h
    cases hp : exprAsForall? tySpine with
    | none => simp only [hp] at h; exact nomatch h
    | some p =>
      simp only [hp] at h
      have hty := exprAsForall?_eq_some hp; subst hty
      by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
      · rw [if_pos hbb] at h
        have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
          simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
        by_cases hsk : (lic && p.bmeta.pw.isNever) = true
        · rw [if_pos hsk] at h
          obtain ⟨hlic, hnev⟩ := Bool.and_eq_true _ _ |>.mp hsk
          have hnext := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest hsubs' h
          rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
          rw [Expr.instantiateList]
          exact .skip hlic hnev hnext
        · rw [if_neg hsk] at h
          cases hta : inferIOFastP prim fuel final limit d arg with
          | error _ => simp only [hta] at h; exact nomatch h
          | ok ta =>
            simp only [hta] at h
            rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
            cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok b =>
              simp only [hde] at h
              cases b with
              | false => exact nomatch h
              | true =>
                have hnext := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest hsubs' h
                rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
                rw [Expr.instantiateList]
                exact .cert (ih.inferIO d arg ta hta) (ih.defeq d true ta _ hde) hnext
      · rw [if_neg hbb] at h; exact nomatch h

private theorem step_defEqList (ih : CoreFastSound prim final limit env fuel) :
    ∀ d as bs, defEqListFastP prim (fuel + 1) final limit d as bs = .ok true →
      DefEqList env d as bs := by
  intro d as bs h
  unfold defEqListFastP at h
  cases as with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons _ _ => exact nomatch h
  | cons a as' =>
    cases bs with
    | nil => exact nomatch h
    | cons b bs' =>
      dsimp only at h
      cases h1 : defeqFastP prim fuel final limit d true a b with
      | error _ => simp only [h1] at h; exact nomatch h
      | ok ok1 =>
        simp only [h1] at h
        cases ok1 with
        | false => exact nomatch h
        | true => exact .cons (ih.defeq d true a b h1) (ih.defEqList d as' bs' h)

private theorem step_proofIrrel (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d a b, proofIrrelFastP prim (fuel + 1) final limit d a b = .ok true → DefEq env d a b := by
  intro d a b h
  unfold proofIrrelFastP at h
  cases hta : inferIOFastP prim fuel final limit d a with
  | error _ => simp only [hta] at h; exact nomatch h
  | ok ta =>
    simp only [hta] at h
    cases hwta : whnfFastP prim fuel final limit d ta with
    | error _ => simp only [hwta] at h; exact nomatch h
    | ok wta =>
      simp only [hwta] at h
      by_cases hu : isUnitLikeTyIdx final limit wta = true
      · rw [if_pos hu] at h
        rw [isUnitLikeTyIdx_eq hag] at hu
        cases htb : inferIOFastP prim fuel final limit d b with
        | error _ => simp only [htb] at h; exact nomatch h
        | ok tb =>
          simp only [htb] at h
          cases hwtb : whnfFastP prim fuel final limit d tb with
          | error _ => simp only [hwtb] at h; exact nomatch h
          | ok wtb =>
            simp only [hwtb] at h
            have hub : isUnitLikeTy env wtb = true := by
              rw [← isUnitLikeTyIdx_eq hag]; exact SilentM.ok.inj h
            exact .unitLike (ih.inferIO d a ta hta) (ih.whnf d ta wta hwta) hu
              (ih.inferIO d b tb htb) (ih.whnf d tb wtb hwtb) hub
      · rw [if_neg hu] at h
        cases htta : inferIOFastP prim fuel final limit d ta with
        | error _ => simp only [htta] at h; exact nomatch h
        | ok tta =>
          simp only [htta] at h
          cases hwa : whnfFastP prim fuel final limit d tta with
          | error _ => simp only [hwa] at h; exact nomatch h
          | ok wa =>
            simp only [hwa] at h
            cases hsa : exprAsSort? wa with
            | none => simp only [hsa] at h; exact nomatch h
            | some uT =>
              simp only [hsa] at h
              have hwaS := exprAsSort?_eq_some hsa; subst hwaS
              cases hokA : liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
              | error _ => simp only [hokA] at h; exact nomatch h
              | ok okA =>
                simp only [hokA] at h
                cases okA with
                | false => exact nomatch h
                | true =>
                  cases htb : inferIOFastP prim fuel final limit d b with
                  | error _ => simp only [htb] at h; exact nomatch h
                  | ok tb =>
                    simp only [htb] at h
                    cases httb : inferIOFastP prim fuel final limit d tb with
                    | error _ => simp only [httb] at h; exact nomatch h
                    | ok ttb =>
                      simp only [httb] at h
                      cases hwb : whnfFastP prim fuel final limit d ttb with
                      | error _ => simp only [hwb] at h; exact nomatch h
                      | ok wb =>
                        simp only [hwb] at h
                        cases hsb : exprAsSort? wb with
                        | none => simp only [hsb] at h; exact nomatch h
                        | some vT =>
                          simp only [hsb] at h
                          have hwbS := exprAsSort?_eq_some hsb; subst hwbS
                          exact .proofIrrel (ih.inferIO d a ta hta) (ih.inferIO d ta tta htta)
                            (ih.whnf d tta (.sort uT) hwa)
                            (Level.isEquivPure_zero_sound (liftOptSilent_ok hokA))
                            (ih.inferIO d b tb htb) (ih.inferIO d tb ttb httb)
                            (ih.whnf d ttb (.sort vT) hwb)
                            (Level.isEquivPure_zero_sound (liftOptSilent_ok h))

private theorem step_propIrrel (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d a b, propIrrelFastP prim (fuel + 1) final limit d a b = .ok true → DefEq env d a b := by
  intro d a b h
  unfold propIrrelFastP at h
  by_cases hnp : (notProofIdx final limit a || notProofIdx final limit b) = true
  · rw [if_pos hnp] at h; exact nomatch h
  rw [if_neg hnp] at h
  by_cases hip : (isProofIdx final limit a && isProofIdx final limit b) = true
  · rw [isProofIdx_eq hag, isProofIdx_eq hag] at hip
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp hip
    exact .proofFast ha hb
  rw [if_neg hip] at h
  cases hta : inferIOFastP prim fuel final limit d a with
  | error _ => simp only [hta] at h; exact nomatch h
  | ok ta =>
    simp only [hta] at h
    cases htta : inferIOFastP prim fuel final limit d ta with
    | error _ => simp only [htta] at h; exact nomatch h
    | ok tta =>
      simp only [htta] at h
      cases hwa : whnfFastP prim fuel final limit d tta with
      | error _ => simp only [hwa] at h; exact nomatch h
      | ok wa =>
        simp only [hwa] at h
        cases hsa : exprAsSort? wa with
        | none => simp only [hsa] at h; exact nomatch h
        | some uT =>
          simp only [hsa] at h
          have hwaS := exprAsSort?_eq_some hsa; subst hwaS
          cases hokA : liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
          | error _ => simp only [hokA] at h; exact nomatch h
          | ok okA =>
            simp only [hokA] at h
            cases okA with
            | false => exact nomatch h
            | true =>
              cases htb : inferIOFastP prim fuel final limit d b with
              | error _ => simp only [htb] at h; exact nomatch h
              | ok tb =>
                simp only [htb] at h
                cases httb : inferIOFastP prim fuel final limit d tb with
                | error _ => simp only [httb] at h; exact nomatch h
                | ok ttb =>
                  simp only [httb] at h
                  cases hwb : whnfFastP prim fuel final limit d ttb with
                  | error _ => simp only [hwb] at h; exact nomatch h
                  | ok wb =>
                    simp only [hwb] at h
                    cases hsb : exprAsSort? wb with
                    | none => simp only [hsb] at h; exact nomatch h
                    | some vT =>
                      simp only [hsb] at h
                      have hwbS := exprAsSort?_eq_some hsb; subst hwbS
                      exact .proofIrrel (ih.inferIO d a ta hta) (ih.inferIO d ta tta htta)
                        (ih.whnf d tta (.sort uT) hwa)
                        (Level.isEquivPure_zero_sound (liftOptSilent_ok hokA))
                        (ih.inferIO d b tb htb) (ih.inferIO d tb ttb httb)
                        (ih.whnf d ttb (.sort vT) hwb)
                        (Level.isEquivPure_zero_sound (liftOptSilent_ok h))

private theorem step_structEtaProjCerts (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d T us' targs b lpsT idxs,
      structEtaProjCertsFastP prim (fuel + 1) final limit d T us' targs b lpsT idxs = .ok true →
      EtaProjCerts env d T us' targs b lpsT idxs := by
  intro d T us' targs b lpsT idxs h
  unfold structEtaProjCertsFastP at h
  simp only [natListEqFO_eq, stripPisFO_eq, exprInstLevelParamsFO_eq] at h
  cases idxs with
  | nil => exact .nil
  | cons i rest =>
    dsimp only at h
    rw [hag (projFnName T i)] at h
    cases hf : env.find? (projFnName T i) with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      cases hrp : ciAsRecInfo? ci with
      | none => simp only [hrp] at h; exact nomatch h
      | some rp =>
        simp only [hrp] at h
        have hci := ciAsRecInfo?_eq_some hrp; subst hci
        by_cases hcond : (rp.cv.levelParams == lpsT &&
            (rp.cv.type.stripPis (targs.length + 1)).isSome) = true
        · rw [if_pos hcond] at h
          obtain ⟨hlp, hsp⟩ := Bool.and_eq_true _ _ |>.mp hcond
          cases hic : iotaCertsSpineFastP prim fuel final limit d false
              (rp.cv.type.instantiateLevelParams rp.cv.levelParams us') [] (targs ++ [b]) with
          | error _ => simp only [hic] at h; exact nomatch h
          | ok ok1 =>
            simp only [hic] at h
            cases ok1 with
            | false => exact nomatch h
            | true =>
              have hcerts := ih.iotaCertsSpine d false _ [] (targs ++ [b]) rfl hic
              rw [Expr.instantiateList_nil] at hcerts
              exact .cons hf (eq_of_beq hlp) hsp hcerts
                (ih.structEtaProjCerts d T us' targs b lpsT rest h)
        · rw [if_neg hcond] at h; exact nomatch h

private theorem step_structEtaCertWith_both (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel)
    {d : Nat} {a b wtb : Expr md}
    (h : structEtaCertWithFastP prim (fuel + 1) final limit d a b wtb = .ok true) :
    ∃ c us cvc cnP cnF T us' cvT caps,
      a.getAppFn = .const c us ∧
      env.find? c = some (.ctorInfo cvc cnP cnF) ∧
      a.getAppArgs.length = cnP + cnF ∧
      wtb.getAppFn = .const T us' ∧
      env.find? T = some (.indInfo cvT caps) ∧
      caps.eta = true ∧ caps.etaCtor = some c ∧
      reservedBasisNames.contains T = false ∧
      reservedBasisNames.contains c = false ∧
      wtb.getAppArgs.length = caps.etaParams ∧
      us'.length = cvT.levelParams.length ∧
      cvc.levelParams = cvT.levelParams ∧
      (towerSlotsAll env T caps.etaFields || recSlotsAll env T caps.etaFields) = true ∧
      (∀ φ, Level.EvalEqList φ us us') ∧
      Certs env d false (cvT.type.instantiateLevelParams cvT.levelParams us') wtb.getAppArgs ∧
      (towerSlotsAll env T caps.etaFields = false →
        EtaProjCerts env d T us' wtb.getAppArgs b cvT.levelParams (List.range caps.etaFields)) ∧
      DefEqList env d (a.getAppArgs.take caps.etaParams) wtb.getAppArgs ∧
      DefEqList env d (a.getAppArgs.drop caps.etaParams)
        (etaProjs env T us' wtb.getAppArgs b caps.etaFields) := by
  unfold structEtaCertWithFastP at h
  cases hhd : structEtaHeadIdx final limit a wtb with
  | none => simp only [hhd] at h; exact nomatch h
  | some hd =>
    simp only [hhd, exprInstLevelParamsFO_eq, towerSlotsAllIdx_eq hag, etaProjsIdx_eq hag] at h
    obtain ⟨c, cvc, cnP, cnF, hafn, hfc, haArgs, hal, hwfn, hfT, hwArgs,
      heta, hctor, hrT, hrc, hwl, husl, hclps, hslots⟩ := structEtaHeadIdx_spec hag hhd
    rw [haArgs, hwArgs] at h
    cases hlev : liftOptSilent (md := md) (Level.isEquivListPure fuel hd.us hd.us') with
    | error _ => simp only [hlev] at h; exact nomatch h
    | ok bok =>
      simp only [hlev] at h
      cases bok with
      | false => exact nomatch h
      | true =>
        cases hic : iotaCertsSpineFastP prim fuel final limit d false
            (hd.cvT.type.instantiateLevelParams hd.cvT.levelParams hd.us') [] wtb.getAppArgs with
        | error _ => simp only [hic] at h; exact nomatch h
        | ok okic =>
          simp only [hic] at h
          cases okic with
          | false => exact nomatch h
          | true =>
            have hproj :
                (towerSlotsAll env hd.T hd.caps.etaFields = false →
                  EtaProjCerts env d hd.T hd.us' wtb.getAppArgs b hd.cvT.levelParams
                    (List.range hd.caps.etaFields)) ∧
                (match defEqListFastP prim fuel final limit d
                    (a.getAppArgs.take hd.caps.etaParams) wtb.getAppArgs with
                 | .error _ => .error ()
                 | .ok okd =>
                   match okd with
                   | false => .ok false
                   | true =>
                     defEqListFastP prim fuel final limit d
                       (a.getAppArgs.drop hd.caps.etaParams)
                       (etaProjs env hd.T hd.us' wtb.getAppArgs b hd.caps.etaFields) :
                   SilentM md Bool) = .ok true := by
              by_cases hts : towerSlotsAll env hd.T hd.caps.etaFields = true
              · rw [if_pos hts] at h
                exact ⟨fun hf => absurd hts (by rw [hf]; decide), h⟩
              · rw [if_neg hts] at h
                cases hp : structEtaProjCertsFastP prim fuel final limit d hd.T hd.us'
                    wtb.getAppArgs b hd.cvT.levelParams (List.range hd.caps.etaFields) with
                | error _ => simp only [hp] at h; exact nomatch h
                | ok okp =>
                  simp only [hp] at h
                  cases okp with
                  | false => exact nomatch h
                  | true =>
                    exact ⟨fun _ => ih.structEtaProjCerts d hd.T hd.us' wtb.getAppArgs b
                      hd.cvT.levelParams (List.range hd.caps.etaFields) hp, h⟩
            obtain ⟨hprojC, hrest⟩ := hproj
            cases hdp : defEqListFastP prim fuel final limit d
                (a.getAppArgs.take hd.caps.etaParams) wtb.getAppArgs with
            | error _ => simp only [hdp] at hrest; exact nomatch hrest
            | ok okp =>
              simp only [hdp] at hrest
              cases okp with
              | false => exact nomatch hrest
              | true =>
                have hcerts := ih.iotaCertsSpine d false _ [] wtb.getAppArgs rfl hic
                rw [Expr.instantiateList_nil] at hcerts
                exact ⟨c, hd.us, cvc, cnP, cnF, hd.T, hd.us', hd.cvT, hd.caps,
                  hafn, hfc, hal, hwfn, hfT, heta, hctor, hrT, hrc,
                  hwl, husl, hclps, hslots,
                  Level.isEquivListPure_sound (liftOptSilent_ok hlev),
                  hcerts, hprojC,
                  ih.defEqList d _ _ hdp, ih.defEqList d _ _ hrest⟩

private theorem step_structUnitCert (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d a b, structUnitCertFastP prim (fuel + 1) final limit d a b = .ok true → DefEq env d a b := by
  intro d a b h
  unfold structUnitCertFastP at h
  cases hta : inferIOFastP prim fuel final limit d a with
  | error _ => simp only [hta] at h; exact nomatch h
  | ok ta =>
    simp only [hta] at h
    cases hwta : whnfFastP prim fuel final limit d ta with
    | error _ => simp only [hwta] at h; exact nomatch h
    | ok wta =>
      simp only [hwta] at h
      cases hhd : structUnitHeadIdx final limit wta with
      | none => simp only [hhd] at h; exact nomatch h
      | some hd =>
        simp only [hhd, exprInstLevelParamsFO_eq] at h
        obtain ⟨T, caps, hfn, hfT, hwArgs, hul, hrT, hlen, husl⟩ :=
          structUnitHeadIdx_spec hag hhd
        rw [hwArgs] at h
        cases htb : inferIOFastP prim fuel final limit d b with
        | error _ => simp only [htb] at h; exact nomatch h
        | ok tb =>
          simp only [htb] at h
          cases hwtb : whnfFastP prim fuel final limit d tb with
          | error _ => simp only [hwtb] at h; exact nomatch h
          | ok wtb =>
            simp only [hwtb] at h
            cases hde : defeqFastP prim fuel final limit d true wta wtb with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok okd =>
              simp only [hde] at h
              cases okd with
              | false => exact nomatch h
              | true =>
                have hcerts := ih.iotaCertsSpine d false _ [] wta.getAppArgs rfl h
                rw [Expr.instantiateList_nil] at hcerts
                exact .structUnit (ih.inferIO d a ta hta) (ih.whnf d ta wta hwta)
                  hfn hfT hul hrT hlen husl
                  (ih.inferIO d b tb htb) (ih.whnf d tb wtb hwtb)
                  (ih.defeq d true wta wtb hde) hcerts

private theorem step_etaCert (ih : CoreFastSound prim final limit env fuel) :
    ∀ d ty₁ body₁ m₁ b,
      etaCertFastP prim (fuel + 1) final limit d ty₁ body₁ m₁ b = .ok true →
      DefEq env d (.lam ty₁ body₁ m₁) b := by
  intro d ty₁ body₁ m₁ b h
  unfold etaCertFastP at h
  simp only [pwEqFO_eq, instantiate1FO_eq] at h
  cases htb : inferIOFastP prim fuel final limit d b with
  | error _ => simp only [htb] at h; exact nomatch h
  | ok tb =>
    simp only [htb] at h
    cases hwtb : whnfFastP prim fuel final limit d tb with
    | error _ => simp only [hwtb] at h; exact nomatch h
    | ok wtb =>
      simp only [hwtb] at h
      cases hp : exprAsForall? wtb with
      | none => simp only [hp] at h; exact nomatch h
      | some p =>
        simp only [hp] at h
        have hw := exprAsForall?_eq_some hp; subst hw
        cases hty : defeqFastP prim fuel final limit d true p.ty ty₁ with
        | error _ => simp only [hty] at h; exact nomatch h
        | ok ok1 =>
          simp only [hty] at h
          cases ok1 with
          | false => exact nomatch h
          | true =>
            cases hbd : defeqFastP prim fuel final limit (d + 1) true
                (body₁.instantiate1 (.fvar d ty₁)) (.app b (.fvar d ty₁)) with
            | error _ => simp only [hbd] at h; exact nomatch h
            | ok ok2 =>
              simp only [hbd] at h
              cases ok2 with
              | false => exact nomatch h
              | true =>
                by_cases hpw : (m₁.pw == p.bmeta.pw) = true
                · exact .eta (ih.inferIO d b tb htb)
                    (ih.whnf d tb (.forallE p.ty p.body p.bmeta) hwtb)
                    (ih.defeq d true p.ty ty₁ hty) (ih.defeq (d + 1) true _ _ hbd) (eq_of_beq hpw)
                · rw [if_neg hpw] at h; exact nomatch h

private theorem step_stuckIrrel (ih : CoreFastSound prim final limit env fuel) :
    ∀ d a b, stuckIrrelFastP prim (fuel + 1) final limit d a b = .ok true → DefEq env d a b := by
  intro d a b h
  unfold stuckIrrelFastP at h
  dsimp only at h
  have hTail :
      (match structUnitCertFastP prim fuel final limit d a b with
       | .error _ => .error ()
       | .ok okU =>
         match okU with
         | true => .ok true
         | false => proofIrrelFastP prim fuel final limit d a b : SilentM md Bool) = .ok true →
      DefEq env d a b := by
    intro ht
    cases h3 : structUnitCertFastP prim fuel final limit d a b with
    | error _ => simp only [h3] at ht; exact nomatch ht
    | ok ok3 =>
      simp only [h3] at ht
      cases ok3 with
      | true => exact ih.structUnitCert d a b h3
      | false => exact ih.proofIrrel d a b ht
  have hAfterL :
      (match (if etaCtorShapeIdx final limit b then
          match inferIOFastP prim fuel final limit d a with
          | .error _ => .error ()
          | .ok ta =>
            match whnfFastP prim fuel final limit d ta with
            | .error _ => .error ()
            | .ok wta => structEtaCertWithFastP prim fuel final limit d b a wta
          else .ok false : SilentM md Bool) with
       | .error _ => .error ()
       | .ok okR =>
         match okR with
         | true => .ok true
         | false =>
           match structUnitCertFastP prim fuel final limit d a b with
           | .error _ => .error ()
           | .ok okU =>
             match okU with
             | true => .ok true
             | false => proofIrrelFastP prim fuel final limit d a b : SilentM md Bool) = .ok true →
      DefEq env d a b := by
    intro hR
    by_cases hsh : etaCtorShapeIdx final limit b = true
    · rw [if_pos hsh] at hR
      cases hta : inferIOFastP prim fuel final limit d a with
      | error _ => simp only [hta] at hR; exact nomatch hR
      | ok ta =>
        simp only [hta] at hR
        cases hwta : whnfFastP prim fuel final limit d ta with
        | error _ => simp only [hwta] at hR; exact nomatch hR
        | ok wta =>
          simp only [hwta] at hR
          cases hse : structEtaCertWithFastP prim fuel final limit d b a wta with
          | error _ => simp only [hse] at hR; exact nomatch hR
          | ok okR =>
            simp only [hse] at hR
            cases okR with
            | true =>
              exact .symm (ih.structEtaCertWith d b a ta wta (ih.inferIO d a ta hta)
                (ih.whnf d ta wta hwta) hse)
            | false => exact hTail hR
    · rw [if_neg hsh] at hR
      exact hTail hR
  by_cases hsh : etaCtorShapeIdx final limit a = true
  · rw [if_pos hsh] at h
    cases htb : inferIOFastP prim fuel final limit d b with
    | error _ => simp only [htb] at h; exact nomatch h
    | ok tb =>
      simp only [htb] at h
      cases hwtb : whnfFastP prim fuel final limit d tb with
      | error _ => simp only [hwtb] at h; exact nomatch h
      | ok wtb =>
        simp only [hwtb] at h
        cases hse : structEtaCertWithFastP prim fuel final limit d a b wtb with
        | error _ => simp only [hse] at h; exact nomatch h
        | ok okL =>
          simp only [hse] at h
          cases okL with
          | true =>
            exact ih.structEtaCertWith d a b tb wtb (ih.inferIO d b tb htb)
              (ih.whnf d tb wtb hwtb) hse
          | false => exact hAfterL h
  · rw [if_neg hsh] at h
    exact hAfterL h

private theorem step_majorToCtor (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d recName cv mI rP rules major out,
      env.find? recName = some (.recInfo cv mI rP rules) →
      majorToCtorFastP prim (fuel + 1) final limit d rules major = .ok out →
      Red env d major out := by
  intro d recName cv mI rP rules major out hrec h
  unfold majorToCtorFastP at h
  simp only [keyEqFO_eq, natBeq_eq_beq, capsNeverZeroFO_eq, exprInstLevelParamsFO_eq,
    collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args, looseBVarsBoundedFO_eq] at h
  cases hpl : rescuePlanIdx final limit rules major with
  | none => simp only [hpl] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | k rl cvj cnP T =>
    simp only [hpl] at h
    obtain ⟨cnF, tus, cvT, caps, rfl, hk, hfc, hpi, hfT⟩ := rescuePlanIdx_k hag hpl
    cases htm : inferIOFastP prim fuel final limit d major with
    | error _ => simp only [htm] at h; exact nomatch h
    | ok tm =>
      simp only [htm] at h
      cases hwtm : whnfFastP prim fuel final limit d tm with
      | error _ => simp only [hwtm] at h; exact nomatch h
      | ok tmaj =>
        simp only [hwtm] at h
        cases hhd : exprAsConst? tmaj.getAppFn with
        | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .refl
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          by_cases hc1 : (hd.name == T && cvj.levelParams.length == hd.levels.length &&
              Nat.ble cnP tmaj.getAppArgs.length) = true
          · rw [if_pos hc1] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc1
            obtain ⟨⟨hTT, hlps⟩, hleB⟩ := hc1
            have hle : cnP ≤ tmaj.getAppArgs.length := Nat.le_of_ble_eq_true hleB
            rw [hTT] at hfn
            generalize hfab : Expr.mkAppN (.const rl.ctor hd.levels) (tmaj.getAppArgs.take cnP) = fab at h
            by_cases hsc : (exprListWscopedFO d (tmaj.getAppArgs.take cnP) &&
                fab.looseBVarsBounded 0 &&
                exprListFvarLeavesSubFO major (tmaj.getAppArgs.take cnP)) = true
            · rw [if_pos hsc] at h
              simp only [Bool.and_eq_true] at hsc
              obtain ⟨⟨hws0, hlb⟩, hlv0⟩ := hsc
              have hws : fab.wscopedB d = true := by
                rw [← hfab]
                exact wscopedB_mkAppN d _ (.const rl.ctor hd.levels)
                  (by simp only [Expr.wscopedB]) ((exprListWscopedFO_iff d _).mp hws0)
              have hlv : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
                apply fvarLeaves_all_contains_of_sub
                intro l hl
                rw [← hfab] at hl
                rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with
                  hconst | ⟨a, ha, hla⟩
                · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
                · exact (exprListFvarLeavesSubFO_iff major _).mp hlv0 a ha l hla
              cases hic : iotaCertsSpineFastP prim fuel final limit d false
                  (cvj.type.instantiateLevelParams cvj.levelParams hd.levels) []
                  (tmaj.getAppArgs.take cnP) with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => obtain rfl := SilentM.ok.inj h; exact .refl
                | true =>
                  cases htf : inferIOFastP prim fuel final limit d fab with
                  | error _ => simp only [htf] at h; exact nomatch h
                  | ok tf =>
                    simp only [htf] at h
                    cases hde : defeqFastP prim fuel final limit d true tmaj tf with
                    | error _ => simp only [hde] at h; exact nomatch h
                    | ok okde =>
                      simp only [hde] at h
                      cases okde with
                      | false => obtain rfl := SilentM.ok.inj h; exact .refl
                      | true =>
                        cases hpi' : proofIrrelFastP prim fuel final limit d fab major with
                        | error _ => simp only [hpi'] at h; exact nomatch h
                        | ok okpi =>
                          simp only [hpi'] at h
                          cases okpi with
                          | false => obtain rfl := SilentM.ok.inj h; exact .refl
                          | true =>
                            have hcerts := ih.iotaCertsSpine d false _ [] _ rfl hic
                            rw [Expr.instantiateList_nil] at hcerts
                            have hinfF := ih.inferIO d fab tf htf
                            have hpirrel := ih.proofIrrel d fab major hpi'
                            obtain rfl := SilentM.ok.inj h
                            exact .rescueK hrec hk hfc hpi hfT
                              (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm)
                              hfn hlps hle hfab.symm hws hlb hlv
                              hcerts hinfF
                              (ih.defeq d true tmaj tf hde) hpirrel
            · rw [if_neg hsc] at h; obtain rfl := SilentM.ok.inj h; exact .refl
          · rw [if_neg hc1] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | eta rl cvj T cvT caps =>
    simp only [hpl] at h
    obtain ⟨cnP, cnF, tus, rfl, heta, hfc, hpi, hfT⟩ := rescuePlanIdx_eta hag hpl
    cases htm : inferIOFastP prim fuel final limit d major with
    | error _ => simp only [htm] at h; exact nomatch h
    | ok tm =>
      simp only [htm] at h
      cases hwtm : whnfFastP prim fuel final limit d tm with
      | error _ => simp only [hwtm] at h; exact nomatch h
      | ok tmaj =>
        simp only [hwtm] at h
        cases hhd : exprAsConst? tmaj.getAppFn with
        | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .refl
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          rw [etaFabArgsEIdx_eq hag, towerSlotsAllIdx_eq hag, recSlotsAllIdx_eq hag] at h
          by_cases hc2 : (hd.name == T && tmaj.getAppArgs.length == caps.etaParams &&
              hd.levels.length == cvT.levelParams.length &&
              capsNeverZero cvT.levelParams hd.levels caps &&
              (towerSlotsAll env T caps.etaFields || recSlotsAll env T caps.etaFields)) = true
          · rw [if_pos hc2] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc2
            obtain ⟨⟨⟨⟨hTT, hplen⟩, husl⟩, hnz⟩, _⟩ := hc2
            rw [hTT] at hfn
            generalize hfabArgs : etaFabArgsE env T hd.levels tmaj.getAppArgs major caps.etaFields = fabArgs at h
            generalize hfab : Expr.mkAppN (.const rl.ctor hd.levels) fabArgs = fab at h
            by_cases hsc : (((caps.etaFields == 0) || wscopedFO d major) &&
                exprListWscopedFO d tmaj.getAppArgs && fab.looseBVarsBounded 0 &&
                exprListFvarLeavesSubFO major tmaj.getAppArgs) = true
            · rw [if_pos hsc] at h
              simp only [Bool.and_eq_true] at hsc
              obtain ⟨⟨⟨hmws, haws⟩, hlb⟩, hlv0⟩ := hsc
              have hws : fab.wscopedB d = true := by
                rw [← hfab, ← hfabArgs]
                exact wscopedB_mkAppN d _ (.const rl.ctor hd.levels)
                  (by simp only [Expr.wscopedB]) (wscopedB_etaFabArgsE hmws haws)
              have hlv : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
                apply fvarLeaves_all_contains_of_sub
                intro l hl
                rw [← hfab, ← hfabArgs] at hl
                rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with
                  hconst | ⟨a, ha, hla⟩
                · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
                · exact fvarLeaves_etaFabArgsE hlv0 a ha l hla
              cases hic : iotaCertsSpineFastP prim fuel final limit d false
                  (cvj.type.instantiateLevelParams cvj.levelParams hd.levels) [] fabArgs with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => obtain rfl := SilentM.ok.inj h; exact .refl
                | true =>
                  have hcerts := ih.iotaCertsSpine d false _ [] fabArgs rfl hic
                  rw [Expr.instantiateList_nil] at hcerts
                  cases hse : structEtaCertWithFastP prim fuel final limit d fab major tmaj with
                  | error _ => simp only [hse] at h; exact nomatch h
                  | ok okse =>
                    simp only [hse] at h
                    cases okse with
                    | true =>
                      have hde := ih.structEtaCertWith d fab major tm tmaj
                        (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm) hse
                      have hproj : towerSlotsAll env T caps.etaFields = false →
                          EtaProjCerts env d T hd.levels tmaj.getAppArgs major
                            cvT.levelParams (List.range caps.etaFields) :=
                        fun hts => ih.structEtaCertWith_proj d fab major tmaj
                          T hd.levels cvT caps hfn hfT hts hse
                      obtain rfl := SilentM.ok.inj h
                      subst fabArgs
                      exact .rescueEta hrec heta hfc hpi hfT
                        (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm)
                        hfn hplen husl hnz hfab.symm hws hlb hlv
                        hcerts hproj hde
                    | false =>
                      by_cases hz : (caps.etaFields == 0) = true
                      · rw [if_pos hz] at h
                        have hz0 : caps.etaFields = 0 := eq_of_beq hz
                        cases hpi' : proofIrrelFastP prim fuel final limit d fab major with
                        | error _ => simp only [hpi'] at h; exact nomatch h
                        | ok okpi =>
                          simp only [hpi'] at h
                          cases okpi with
                          | false => obtain rfl := SilentM.ok.inj h; exact .refl
                          | true =>
                            have hpirrel := ih.proofIrrel d fab major hpi'
                            obtain rfl := SilentM.ok.inj h
                            subst fabArgs
                            exact .rescueEta hrec heta hfc hpi hfT
                              (ih.inferIO d major tm htm) (ih.whnf d tm tmaj hwtm)
                              hfn hplen husl hnz hfab.symm hws hlb hlv
                              hcerts
                              (fun _ => by rw [hz0]; exact .nil) hpirrel
                      · rw [if_neg hz] at h; obtain rfl := SilentM.ok.inj h; exact .refl
            · rw [if_neg hsc] at h; obtain rfl := SilentM.ok.inj h; exact .refl
          · rw [if_neg hc2] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | andR rl cvj cnP =>
    simp only [hpl] at h
    obtain ⟨cnF, tus, cvT, caps, rfl, hfc, hpi, hfT⟩ := rescuePlanIdx_andR hag hpl
    cases htm : inferIOFastP prim fuel final limit d major with
    | error _ => simp only [htm] at h; exact nomatch h
    | ok tm =>
      simp only [htm] at h
      cases hwtm : whnfFastP prim fuel final limit d tm with
      | error _ => simp only [hwtm] at h; exact nomatch h
      | ok tmaj =>
        simp only [hwtm] at h
        cases hhd : exprAsConst? tmaj.getAppFn with
        | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .refl
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          by_cases hc3 : (hd.name == andName && tmaj.getAppArgs.length == cnP &&
              cvj.levelParams.length == hd.levels.length &&
              andRescueSlotsPure fuel final limit rl.ctor cnP hd.levels) = true
          · rw [if_pos hc3] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc3
            obtain ⟨⟨⟨hTT, hplen⟩, hlps⟩, hslots⟩ := hc3
            rw [hTT] at hfn
            generalize hfabArgs : tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major] = fabArgs at h
            generalize hfab : Expr.mkAppN (.const rl.ctor hd.levels) fabArgs = fab at h
            by_cases hsc : (wscopedFO d major && exprListWscopedFO d tmaj.getAppArgs &&
                fab.looseBVarsBounded 0 && exprListFvarLeavesSubFO major tmaj.getAppArgs) = true
            · rw [if_pos hsc] at h
              simp only [Bool.and_eq_true] at hsc
              obtain ⟨⟨⟨hmws, haws⟩, hlb⟩, hlv0⟩ := hsc
              have hws : fab.wscopedB d = true := by
                rw [← hfab, ← hfabArgs]
                apply wscopedB_mkAppN d _ (.const rl.ctor hd.levels) (by simp only [Expr.wscopedB])
                intro a ha
                rcases List.mem_append.mp ha with h1 | h2
                · exact (exprListWscopedFO_iff d _).mp haws a h1
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rw [wscopedFO_eq] at hmws
                  rcases h2 with rfl | rfl <;> simp only [Expr.wscopedB, hmws]
              have hlv : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true := by
                apply fvarLeaves_all_contains_of_sub
                intro l hl
                rw [← hfab, ← hfabArgs] at hl
                rcases mem_fvarLeaves_mkAppN _ (.const rl.ctor hd.levels) l hl with
                  hconst | ⟨a, ha, hla⟩
                · simp only [Expr.fvarLeaves, List.not_mem_nil] at hconst
                · rcases List.mem_append.mp ha with h1 | h2
                  · exact (exprListFvarLeavesSubFO_iff major _).mp hlv0 a h1 l hla
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                    rcases h2 with rfl | rfl <;> (simp only [Expr.fvarLeaves] at hla; exact hla)
              cases hic : iotaCertsSpineFastP prim fuel final limit d false
                  (cvj.type.instantiateLevelParams cvj.levelParams hd.levels) [] fabArgs with
              | error _ => simp only [hic] at h; exact nomatch h
              | ok okic =>
                simp only [hic] at h
                cases okic with
                | false => obtain rfl := SilentM.ok.inj h; exact .refl
                | true =>
                  have hcerts := ih.iotaCertsSpine d false _ [] fabArgs rfl hic
                  rw [Expr.instantiateList_nil] at hcerts
                  cases htf : inferIOFastP prim fuel final limit d fab with
                  | error _ => simp only [htf] at h; exact nomatch h
                  | ok tf =>
                    simp only [htf] at h
                    cases hde : defeqFastP prim fuel final limit d true tmaj tf with
                    | error _ => simp only [hde] at h; exact nomatch h
                    | ok okde =>
                      simp only [hde] at h
                      cases okde with
                      | false => obtain rfl := SilentM.ok.inj h; exact .refl
                      | true =>
                        cases hpi' : proofIrrelFastP prim fuel final limit d fab major with
                        | error _ => simp only [hpi'] at h; exact nomatch h
                        | ok okpi =>
                          simp only [hpi'] at h
                          cases okpi with
                          | false => obtain rfl := SilentM.ok.inj h; exact .refl
                          | true =>
                            have hinfF := ih.inferIO d fab tf htf
                            have hpirrel := ih.proofIrrel d fab major hpi'
                            obtain rfl := SilentM.ok.inj h
                            subst fabArgs
                            exact .rescueAnd hrec hfc hpi hfT
                              (ih.inferIO d major tm htm)
                              (ih.whnf d tm tmaj hwtm)
                              hfn hplen hlps
                              (andRescueSlotsPure_sem hag hslots)
                              hfab.symm hws hlb hlv
                              hcerts hinfF
                              (ih.defeq d true tmaj tf hde) hpirrel
            · rw [if_neg hsc] at h; obtain rfl := SilentM.ok.inj h; exact .refl
          · rw [if_neg hc3] at h; obtain rfl := SilentM.ok.inj h; exact .refl

private theorem step_iotaRec (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e out, iotaRecFastP prim (fuel + 1) final limit d e = .ok (some out) → Red env d e out := by
  intro d e out h
  unfold iotaRecFastP at h
  simp only [natBeq_eq_beq, recRuleKFO_eq, strLitToConstructorFO_eq, recRuleFireIsInertFO_eq,
    recFireComparandsFO_eq, exprInstLevelParamsFO_eq, piResidualFO_eq] at h
  cases hhd : iotaRecHeadIdx final limit e with
  | none => simp only [hhd] at h; exact nomatch h
  | some hd =>
    simp only [hhd] at h
    obtain ⟨hfn, hfc, hargs, halen, husl⟩ := iotaRecHeadIdx_spec hag hhd
    rw [hargs] at h
    have hAfterPrep : ∀ (major : Expr md),
        Red env d (e.getAppArgs.getD hd.majorIdx (.bvar 0)) major →
        (match iotaMajorRuleIdx final limit hd.rules major with
         | none => .ok none
         | some mr =>
           if mr.rule.fire == .inert then .error ()
           else
             let comps := recFireComparands mr.rule hd.cv.levelParams hd.us
               mr.cvj.levelParams e.getAppArgs hd.ruleParams
             match liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj comps.1) with
             | .error _ => .error ()
             | .ok oklev =>
               match oklev with
               | false => .ok none
               | true =>
                 let paramOk : SilentM md Bool :=
                   if mr.rule.compareParams then
                     defEqListFastP prim fuel final limit d
                       (mr.margs.take mr.rule.ctorParams) comps.2
                   else .ok true
                 match paramOk with
                 | .error _ => .error ()
                 | .ok okp =>
                   match okp with
                   | false => .ok none
                   | true =>
                     match iotaCertsSpineFastP prim fuel final limit d true
                         (hd.cv.type.instantiateLevelParams hd.cv.levelParams hd.us) []
                         (e.getAppArgs.take hd.majorIdx ++ [major]) with
                     | .error _ => .error ()
                     | .ok ok1 =>
                       match ok1 with
                       | false => .ok none
                       | true =>
                         match iotaCertsSpineFastP prim fuel final limit d true
                             (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj) []
                             mr.margs with
                         | .error _ => .error ()
                         | .ok ok2 =>
                           match ok2 with
                           | false => .ok none
                           | true =>
                             let idxOk : SilentM md Bool :=
                               if hd.majorIdx == hd.ruleParams then .ok true
                               else
                                 match piResidual
                                     (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj)
                                     mr.margs with
                                 | some residual =>
                                   defEqListFastP prim fuel final limit d
                                     (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                     ((e.getAppArgs.take hd.majorIdx).drop hd.ruleParams)
                                 | none => .ok false
                             match idxOk with
                             | .error _ => .error ()
                             | .ok oki =>
                               match oki with
                               | false => .ok none
                               | true =>
                                 .ok (some (Expr.mkAppN
                                   (mr.rule.rhs.instantiateLevelParams hd.cv.levelParams hd.us)
                                   (e.getAppArgs.take hd.ruleParams ++
                                     mr.margs.drop mr.rule.ctorParams))) :
          SilentM md (Option (Expr md))) = .ok (some out) →
        Red env d e out := by
      intro major hredMaj h
      cases hmr : iotaMajorRuleIdx final limit hd.rules major with
      | none => simp only [hmr] at h; exact nomatch h
      | some mr =>
        simp only [hmr] at h
        obtain ⟨cnP, cnF, hmfn, hfcj, hrl, hmargs, hmlen⟩ := iotaMajorRuleIdx_spec hag hmr
        rw [hmargs] at h
        by_cases hinert : (mr.rule.fire == .inert) = true
        · rw [if_pos hinert] at h; exact nomatch h
        rw [if_neg hinert] at h
        have hneInert : mr.rule.fire ≠ .inert := fun heq => hinert (beq_iff_eq.mpr heq)
        cases hlev : liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj
            (recFireComparands mr.rule hd.cv.levelParams hd.us mr.cvj.levelParams
              e.getAppArgs hd.ruleParams).1) with
        | error _ => simp only [hlev] at h; exact nomatch h
        | ok oklev =>
          simp only [hlev] at h
          cases oklev with
          | false => exact nomatch h
          | true =>
            have hparam :
                (mr.rule.compareParams = true →
                  DefEqList env d (major.getAppArgs.take mr.rule.ctorParams)
                    (recFireComparands mr.rule hd.cv.levelParams hd.us mr.cvj.levelParams
                      e.getAppArgs hd.ruleParams).2) ∧
                ((match iotaCertsSpineFastP prim fuel final limit d true
                    (hd.cv.type.instantiateLevelParams hd.cv.levelParams hd.us) []
                    (e.getAppArgs.take hd.majorIdx ++ [major]) with
                 | .error _ => .error ()
                 | .ok ok1 =>
                   match ok1 with
                   | false => .ok none
                   | true =>
                     match iotaCertsSpineFastP prim fuel final limit d true
                         (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj) []
                         major.getAppArgs with
                     | .error _ => .error ()
                     | .ok ok2 =>
                       match ok2 with
                       | false => .ok none
                       | true =>
                         match ((if hd.majorIdx == hd.ruleParams then .ok true
                           else match piResidual
                               (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj)
                               major.getAppArgs with
                             | some residual =>
                               defEqListFastP prim fuel final limit d
                                 (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                 ((e.getAppArgs.take hd.majorIdx).drop hd.ruleParams)
                             | none => .ok false) : SilentM md Bool) with
                         | .error _ => .error ()
                         | .ok oki =>
                           match oki with
                           | false => .ok none
                           | true =>
                             .ok (some (Expr.mkAppN
                               (mr.rule.rhs.instantiateLevelParams hd.cv.levelParams hd.us)
                               (e.getAppArgs.take hd.ruleParams ++
                                 major.getAppArgs.drop mr.rule.ctorParams)))) :
                   SilentM md (Option (Expr md))) = .ok (some out) := by
              by_cases hcp : mr.rule.compareParams = true
              · rw [if_pos hcp] at h
                cases hdl : defEqListFastP prim fuel final limit d
                    (major.getAppArgs.take mr.rule.ctorParams)
                    (recFireComparands mr.rule hd.cv.levelParams hd.us mr.cvj.levelParams
                      e.getAppArgs hd.ruleParams).2 with
                | error _ => simp only [hdl] at h; exact nomatch h
                | ok okdl =>
                  simp only [hdl] at h
                  cases okdl with
                  | false => exact nomatch h
                  | true => exact ⟨fun _ => ih.defEqList d _ _ hdl, h⟩
              · rw [if_neg hcp] at h
                exact ⟨fun hc => absurd hc hcp, h⟩
            obtain ⟨hparamOk, hrest1⟩ := hparam
            cases hic1 : iotaCertsSpineFastP prim fuel final limit d true
                (hd.cv.type.instantiateLevelParams hd.cv.levelParams hd.us) []
                (e.getAppArgs.take hd.majorIdx ++ [major]) with
            | error _ => simp only [hic1] at hrest1; exact nomatch hrest1
            | ok ok1 =>
              simp only [hic1] at hrest1
              cases ok1 with
              | false => exact nomatch hrest1
              | true =>
                have hcerts1 := ih.iotaCertsSpine d true _ [] _ rfl hic1
                rw [Expr.instantiateList_nil] at hcerts1
                cases hic2 : iotaCertsSpineFastP prim fuel final limit d true
                    (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj) []
                    major.getAppArgs with
                | error _ => simp only [hic2] at hrest1; exact nomatch hrest1
                | ok ok2 =>
                  simp only [hic2] at hrest1
                  cases ok2 with
                  | false => exact nomatch hrest1
                  | true =>
                    have hcerts2 := ih.iotaCertsSpine d true _ [] _ rfl hic2
                    rw [Expr.instantiateList_nil] at hcerts2
                    by_cases hmrEq : (hd.majorIdx == hd.ruleParams) = true
                    · rw [if_pos hmrEq] at hrest1
                      have heqmr : hd.majorIdx = hd.ruleParams := eq_of_beq hmrEq
                      obtain rfl := Option.some.inj (SilentM.ok.inj hrest1)
                      exact .iota (residual := .bvar 0) hfn hfc halen husl hredMaj
                        hmfn hfcj hrl hmlen hneInert
                        (Level.isEquivListPure_sound (liftOptSilent_ok hlev))
                        hparamOk hcerts1 hcerts2
                        (fun hne => absurd heqmr hne)
                        (fun hne => absurd heqmr hne)
                    · rw [if_neg hmrEq] at hrest1
                      cases hres : piResidual
                          (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj)
                          major.getAppArgs with
                      | none => simp only [hres] at hrest1; exact nomatch hrest1
                      | some residual =>
                        simp only [hres] at hrest1
                        rw [Expr.getAppArgsFast_eq] at hrest1
                        cases hidx : defEqListFastP prim fuel final limit d
                            (residual.getAppArgs.drop mr.rule.ctorParams)
                            ((e.getAppArgs.take hd.majorIdx).drop hd.ruleParams) with
                        | error _ => simp only [hidx] at hrest1; exact nomatch hrest1
                        | ok okidx =>
                          simp only [hidx] at hrest1
                          cases okidx with
                          | false => exact nomatch hrest1
                          | true =>
                            obtain rfl := Option.some.inj (SilentM.ok.inj hrest1)
                            exact .iota hfn hfc halen husl hredMaj
                              hmfn hfcj hrl hmlen hneInert
                              (Level.isEquivListPure_sound (liftOptSilent_ok hlev))
                              hparamOk hcerts1 hcerts2
                              (fun _ => hres)
                              (fun _ => ih.defEqList d _ _ hidx)
    by_cases hk : recRuleK hd.rules = true
    · rw [if_pos hk] at h
      cases hm1 : majorToCtorFastP prim fuel final limit d hd.rules (e.getAppArgs.getD hd.majorIdx (.bvar 0)) with
      | error _ => simp only [hm1] at h; exact nomatch h
      | ok majorK =>
        simp only [hm1] at h
        cases hm2 : whnfFastP prim fuel final limit d majorK with
        | error _ => simp only [hm2] at h; exact nomatch h
        | ok major₀ =>
          simp only [hm2] at h
          have hpre := Red.trans
            (ih.majorToCtor d hd.recName hd.cv hd.majorIdx hd.ruleParams hd.rules _ majorK hfc hm1)
            (ih.whnf d majorK major₀ hm2)
          cases hcl : classifyLitFO major₀ with
          | strExpand s =>
            simp only [hcl] at h
            have hm0 := classifyLitFO_str hcl
            by_cases hs : strLitSupportedIdx final limit = true
            · rw [if_pos hs] at h
              cases hws : whnfFastP prim fuel final limit d (strLitToConstructor s) with
              | error _ => simp only [hws] at h; exact nomatch h
              | ok major =>
                simp only [hws] at h
                rw [strLitSupportedIdx_eq hag] at hs
                exact hAfterPrep major (.trans hpre (hm0 ▸ .strLitWhnf hs (ih.whnf d _ major hws))) h
            · rw [if_neg hs] at h
              exact hAfterPrep major₀ hpre h
          | natCtor n =>
            simp only [hcl] at h
            have hm0 := classifyLitFO_nat hcl
            have hlit : Red env d major₀ (litToCtorIfNatIdx final limit (.lit (.natVal n))) := by
              rw [hm0, litToCtorIfNatIdx_eq hag]; exact .litToCtorIfNat (.lit (.natVal n))
            exact hAfterPrep _ (.trans hpre hlit) h
          | keep =>
            simp only [hcl] at h
            exact hAfterPrep major₀ hpre h
    · rw [if_neg hk] at h
      cases hm1 : whnfFastP prim fuel final limit d (e.getAppArgs.getD hd.majorIdx (.bvar 0)) with
      | error _ => simp only [hm1] at h; exact nomatch h
      | ok major₀ =>
        simp only [hm1] at h
        have hAfterLit : ∀ (major₁ : Expr md), Red env d major₀ major₁ →
            (match majorToCtorFastP prim fuel final limit d hd.rules major₁ with
             | .error _ => .error ()
             | .ok major =>
               match iotaMajorRuleIdx final limit hd.rules major with
               | none => .ok none
               | some mr =>
                 if mr.rule.fire == .inert then .error ()
                 else
                   let comps := recFireComparands mr.rule hd.cv.levelParams hd.us
                     mr.cvj.levelParams e.getAppArgs hd.ruleParams
                   match liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj comps.1) with
                   | .error _ => .error ()
                   | .ok oklev =>
                     match oklev with
                     | false => .ok none
                     | true =>
                       let paramOk : SilentM md Bool :=
                         if mr.rule.compareParams then
                           defEqListFastP prim fuel final limit d
                             (mr.margs.take mr.rule.ctorParams) comps.2
                         else .ok true
                       match paramOk with
                       | .error _ => .error ()
                       | .ok okp =>
                         match okp with
                         | false => .ok none
                         | true =>
                           match iotaCertsSpineFastP prim fuel final limit d true
                               (hd.cv.type.instantiateLevelParams hd.cv.levelParams hd.us) []
                               (e.getAppArgs.take hd.majorIdx ++ [major]) with
                           | .error _ => .error ()
                           | .ok ok1 =>
                             match ok1 with
                             | false => .ok none
                             | true =>
                               match iotaCertsSpineFastP prim fuel final limit d true
                                   (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj) []
                                   mr.margs with
                               | .error _ => .error ()
                               | .ok ok2 =>
                                 match ok2 with
                                 | false => .ok none
                                 | true =>
                                   let idxOk : SilentM md Bool :=
                                     if hd.majorIdx == hd.ruleParams then .ok true
                                     else
                                       match piResidual
                                           (mr.cvj.type.instantiateLevelParams mr.cvj.levelParams mr.usj)
                                           mr.margs with
                                       | some residual =>
                                         defEqListFastP prim fuel final limit d
                                           (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                           ((e.getAppArgs.take hd.majorIdx).drop hd.ruleParams)
                                       | none => .ok false
                                   match idxOk with
                                   | .error _ => .error ()
                                   | .ok oki =>
                                     match oki with
                                     | false => .ok none
                                     | true =>
                                       .ok (some (Expr.mkAppN
                                         (mr.rule.rhs.instantiateLevelParams hd.cv.levelParams hd.us)
                                         (e.getAppArgs.take hd.ruleParams ++
                                           mr.margs.drop mr.rule.ctorParams))) :
              SilentM md (Option (Expr md))) = .ok (some out) →
            Red env d e out := by
          intro major₁ hred1 h'
          cases hm2 : majorToCtorFastP prim fuel final limit d hd.rules major₁ with
          | error _ => simp only [hm2] at h'; exact nomatch h'
          | ok major =>
            simp only [hm2] at h'
            exact hAfterPrep major
              (.trans (ih.whnf d _ major₀ hm1)
                (.trans hred1
                  (ih.majorToCtor d hd.recName hd.cv hd.majorIdx hd.ruleParams hd.rules major₁ major hfc hm2))) h'
        cases hcl : classifyLitFO major₀ with
        | strExpand s =>
          simp only [hcl] at h
          have hm0 := classifyLitFO_str hcl
          by_cases hs : strLitSupportedIdx final limit = true
          · rw [if_pos hs] at h
            cases hws : whnfFastP prim fuel final limit d (strLitToConstructor s) with
            | error _ => simp only [hws] at h; exact nomatch h
            | ok major₁ =>
              simp only [hws] at h
              rw [strLitSupportedIdx_eq hag] at hs
              exact hAfterLit major₁ (hm0 ▸ .strLitWhnf hs (ih.whnf d _ major₁ hws)) h
          · rw [if_neg hs] at h
            exact hAfterLit major₀ .refl h
        | natCtor n =>
          simp only [hcl] at h
          have hm0 := classifyLitFO_nat hcl
          have hlit : Red env d major₀ (litToCtorIfNatIdx final limit (.lit (.natVal n))) := by
            rw [hm0, litToCtorIfNatIdx_eq hag]; exact .litToCtorIfNat (.lit (.natVal n))
          exact hAfterLit _ hlit h
        | keep =>
          simp only [hcl] at h
          exact hAfterLit major₀ .refl h

private theorem step_whnfCore (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e out, whnfCoreFastP prim (fuel + 1) final limit d e = .ok out → Red env d e out := by
  intro d e out h
  unfold whnfCoreFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq, strLitToConstructorFO_eq, keyEqFO_eq,
    exprInstLevelParamsFO_eq, collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args,
    collectAppSpineAcc_singleton_fn, collectAppSpineAcc_singleton_args] at h
  have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
      (hk : (if Nat.blt (clampDepthFO d e₀) d then
        match whnfCoreFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
        | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
        | .error _ => .error ()
      else kCont) = .ok out)
      (hfall : kCont = .ok out → Red env d e₀ out) : Red env d e₀ out := by
    by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
    · rw [if_pos hreb] at hk
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : whnfCoreFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
      | error _ => simp only [h0] at hk; exact nomatch hk
      | ok r0 =>
        simp only [h0] at hk
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
        · rw [if_pos hrz] at hk
          obtain rfl := SilentM.ok.inj hk
          exact red_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.whnfCore _ e₀ r0 h0)
        · rw [if_neg hrz] at hk; exact nomatch hk
    · rw [if_neg hreb] at hk
      exact hfall hk
  cases e with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | letE _ _ _ _ | bvar _ => exact nomatch h
  | app f a =>
    dsimp only at h
    refine hrebStep (e₀ := .app f a) h fun h => ?_
    cases hfn : (Expr.app f a).getAppFn with
    | lam ty body mb =>
      simp only [hfn] at h
      have hmk : Expr.mkAppN (.lam ty body mb) (Expr.app f a).getAppArgs = .app f a := by
        rw [← hfn]; exact Expr.mkAppN_getApp' (.app f a)
      have hred := ih.whnfBetaSpine d (.lam ty body mb) [] (Expr.app f a).getAppArgs out rfl h
      rw [Expr.instantiateList_nil, hmk] at hred
      exact hred
    | const n us =>
      simp only [hfn] at h
      cases hra : recArityIdx final limit n us (Expr.app f a).getAppArgs.length with
      | none => simp only [hra] at h; obtain rfl := SilentM.ok.inj h; exact .refl
      | some need =>
        simp only [hra] at h
        by_cases hlen : ((Expr.app f a).getAppArgs.length == need) = true
        · rw [if_pos hlen] at h
          cases hiota : iotaRecFastP prim fuel final limit d (.app f a) with
          | error _ => simp only [hiota] at h; exact nomatch h
          | ok opt =>
            simp only [hiota] at h
            cases opt with
            | none => obtain rfl := SilentM.ok.inj h; exact .refl
            | some r =>
              dsimp only at h; rw [if_pos hlen] at h
              exact .trans (ih.iotaRec d _ r hiota) (ih.whnfCore d r out h)
        · rw [if_neg hlen] at h
          cases hiota : iotaRecFastP prim fuel final limit d
              (Expr.mkAppN (.const n us) ((Expr.app f a).getAppArgs.take need)) with
          | error _ => simp only [hiota] at h; exact nomatch h
          | ok opt =>
            simp only [hiota] at h
            cases opt with
            | none => obtain rfl := SilentM.ok.inj h; exact .refl
            | some r =>
              dsimp only at h; rw [if_neg hlen] at h
              have hmk : Expr.mkAppN (.const n us) (Expr.app f a).getAppArgs = .app f a := by
                rw [← hfn]; exact Expr.mkAppN_getApp' (.app f a)
              have hred1 := red_mkAppN_fn (ih.iotaRec d _ r hiota)
                ((Expr.app f a).getAppArgs.drop need)
              rw [← mkAppN_append_eq, List.take_append_drop, hmk] at hred1
              exact .trans hred1 (ih.whnfCore d _ out h)
    | proj sn i pe =>
      simp only [hfn] at h
      have hmk : Expr.mkAppN (.proj sn i pe) (Expr.app f a).getAppArgs = .app f a := by
        rw [← hfn]; exact Expr.mkAppN_getApp' (.app f a)
      cases hwc : whnfCoreFastP prim fuel final limit d (.proj sn i pe) with
      | error _ => simp only [hwc] at h; exact nomatch h
      | ok fn' =>
        simp only [hwc] at h
        have hredFn : Red env d (.app f a) (Expr.mkAppN fn' (Expr.app f a).getAppArgs) := by
          have hr := red_mkAppN_fn (ih.whnfCore d _ fn' hwc) (Expr.app f a).getAppArgs
          rwa [hmk] at hr
        cases hcl : classifyProjHeadFO fn' (Expr.app f a).getAppArgs with
        | beta lamFn bArgs =>
          simp only [hcl] at h
          obtain ⟨rfl, rfl⟩ := classifyProjHeadFO_beta hcl
          have hred2 := ih.whnfBetaSpine d lamFn [] (Expr.app f a).getAppArgs out rfl h
          rw [Expr.instantiateList_nil] at hred2
          exact .trans hredFn hred2
        | constSpine n us cArgs =>
          simp only [hcl] at h
          have hcs := classifyProjHeadFO_constSpine hcl
          cases hra : recArityIdx final limit n us cArgs.length with
          | none => simp only [hra] at h; obtain rfl := SilentM.ok.inj h; exact hredFn
          | some need =>
            simp only [hra] at h
            cases hiota : iotaRecFastP prim fuel final limit d
                (Expr.mkAppN (.const n us) (cArgs.take need)) with
            | error _ => simp only [hiota] at h; exact nomatch h
            | ok opt =>
              simp only [hiota] at h
              cases opt with
              | none => obtain rfl := SilentM.ok.inj h; exact hredFn
              | some r =>
                have hredI := red_mkAppN_fn (ih.iotaRec d _ r hiota) (cArgs.drop need)
                rw [← mkAppN_append_eq, List.take_append_drop, hcs] at hredI
                exact .trans hredFn (.trans hredI (ih.whnfCore d _ out h))
        | stuck =>
          simp only [hcl] at h; obtain rfl := SilentM.ok.inj h; exact hredFn
    | fvar _ _ | sort _ | forallE _ _ _ | lit _ | app _ _ =>
      simp only [hfn] at h; obtain rfl := SilentM.ok.inj h; exact .refl
    | letE _ _ _ _ | bvar _ =>
      simp only [hfn] at h; exact nomatch h
  | proj sn i pe =>
    dsimp only at h
    refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
    cases hpe : whnfFastP prim fuel final limit d pe with
    | error _ => simp only [hpe] at h; exact nomatch h
    | ok e₀ =>
      simp only [hpe] at h
      have hAfterLit : ∀ (e' : Expr md), Red env d pe e' →
          (match indexedFindProj? final limit sn i with
           | none => .ok (.proj sn i e₀)
           | some entry =>
             match exprAsConst? e'.getAppFn with
             | none => .ok (.proj sn i e₀)
             | some hd =>
               if hd.name == entry.ctor && decide (i < entry.numFields) &&
                   e'.getAppArgs.length == entry.numParams + entry.numFields &&
                   hd.levels.length == entry.levelParams.length &&
                   entry.fireOkPure fuel hd.levels then
                 match indexedFind? final limit hd.name with
                 | none => .ok (.proj sn i e₀)
                 | some ci =>
                   match ciAsCtorInfo? ci with
                   | none => .ok (.proj sn i e₀)
                   | some cp =>
                     match iotaCertsSpineFastP prim fuel final limit d true
                         (cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels) []
                         e'.getAppArgs with
                     | .error _ => .error ()
                     | .ok okic =>
                       match okic with
                       | true =>
                         whnfCoreFastP prim fuel final limit d
                           (e'.getAppArgs.getD (entry.numParams + i) (.bvar 0))
                       | false => .ok (.proj sn i e₀)
               else .ok (.proj sn i e₀) : SilentM md (Expr md)) = .ok out →
          Red env d (.proj sn i pe) out := by
        intro e' hredPe h
        rw [hag.findProj?_eq] at h
        cases hfp : env.findProj? sn i with
        | none => simp only [hfp] at h; obtain rfl := SilentM.ok.inj h; exact .projArg (ih.whnf d pe e₀ hpe)
        | some entry =>
          simp only [hfp] at h
          cases hhd : exprAsConst? e'.getAppFn with
          | none => simp only [hhd] at h; obtain rfl := SilentM.ok.inj h; exact .projArg (ih.whnf d pe e₀ hpe)
          | some hd =>
            simp only [hhd] at h
            have hfn := exprAsConst?_eq_some hhd
            by_cases hcond : (hd.name == entry.ctor && decide (i < entry.numFields) &&
                e'.getAppArgs.length == entry.numParams + entry.numFields &&
                hd.levels.length == entry.levelParams.length &&
                entry.fireOkPure fuel hd.levels) = true
            · rw [if_pos hcond] at h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨⟨hname, hi⟩, hlen⟩, husl⟩, hfire⟩ := hcond
              rw [hname] at hfn h
              rw [hag entry.ctor] at h
              cases hfc : env.find? entry.ctor with
              | none => simp only [hfc] at h; obtain rfl := SilentM.ok.inj h; exact .projArg (ih.whnf d pe e₀ hpe)
              | some ci =>
                simp only [hfc] at h
                cases hcp : ciAsCtorInfo? ci with
                | none => simp only [hcp] at h; obtain rfl := SilentM.ok.inj h; exact .projArg (ih.whnf d pe e₀ hpe)
                | some cp =>
                  simp only [hcp] at h
                  have hci := ciAsCtorInfo?_eq_some hcp; subst hci
                  cases hic : iotaCertsSpineFastP prim fuel final limit d true
                      (cp.cv.type.instantiateLevelParams cp.cv.levelParams hd.levels) []
                      e'.getAppArgs with
                  | error _ => simp only [hic] at h; exact nomatch h
                  | ok okic =>
                    simp only [hic] at h
                    cases okic with
                    | false => obtain rfl := SilentM.ok.inj h; exact .projArg (ih.whnf d pe e₀ hpe)
                    | true =>
                      have hcerts := ih.iotaCertsSpine d true _ [] e'.getAppArgs rfl hic
                      rw [Expr.instantiateList_nil] at hcerts
                      exact .trans (.projArg hredPe)
                        (.trans (.proj hfp hfn hi hlen husl (fireOkPure_sem hfire) hfc hcerts)
                          (ih.whnfCore d _ out h))
            · rw [if_neg hcond] at h; obtain rfl := SilentM.ok.inj h; exact .projArg (ih.whnf d pe e₀ hpe)
      cases hsl : exprAsStrLit? e₀ with
      | none => simp only [hsl] at h; exact hAfterLit e₀ (ih.whnf d pe e₀ hpe) h
      | some s =>
        simp only [hsl] at h
        have he0 := exprAsStrLit?_eq_some hsl
        by_cases hs : strLitSupportedIdx final limit = true
        · rw [if_pos hs] at h
          cases hws : whnfFastP prim fuel final limit d (strLitToConstructor s) with
          | error _ => simp only [hws] at h; exact nomatch h
          | ok e' =>
            simp only [hws] at h
            rw [strLitSupportedIdx_eq hag] at hs
            exact hAfterLit e' (.trans (ih.whnf d pe e₀ hpe) (he0 ▸ .strLitWhnf hs (ih.whnf d _ e' hws))) h
        · rw [if_neg hs] at h
          exact hAfterLit e₀ (ih.whnf d pe e₀ hpe) h

private theorem step_whnf (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e out, whnfFastP prim (fuel + 1) final limit d e = .ok out → Red env d e out := by
  intro d e out h
  unfold whnfFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq] at h
  cases hk : classifyWhnfKind e with
  | val => simp only [hk] at h; obtain rfl := SilentM.ok.inj h; exact .refl
  | err => simp only [hk] at h; exact nomatch h
  | constHead =>
    simp only [hk] at h
    have hfv : e.hasFvar = false := classifyWhnfKind_const hk
    by_cases hnz : (!(d == 0)) = true
    · rw [if_pos hnz] at h
      cases h0 : whnfFastP prim fuel final limit 0 e with
      | error _ => simp only [h0] at h; exact nomatch h
      | ok r0 =>
        simp only [h0] at h
        by_cases hrz : (!r0.hasFvar) = true
        · rw [if_pos hrz] at h
          obtain rfl := SilentM.ok.inj h
          exact red_lift_closed hSC hfv (not_eq_true_imp_false hrz) (ih.whnf 0 e r0 h0)
        · rw [if_neg hrz] at h; exact nomatch h
    · rw [if_neg hnz] at h
      have hd0 : d = 0 := by
        cases hq : (d == 0) with
        | true => exact eq_of_beq hq
        | false => exact absurd (by simp [hq]) hnz
      subst hd0
      cases hud : unfoldConstHeadIdx final limit e with
      | none => simp only [hud] at h; obtain rfl := SilentM.ok.inj h; exact .refl
      | some e₂ =>
        simp only [hud] at h
        exact .trans (.delta (unfoldConstHeadIdx_eq hag hud)) (ih.whnf 0 e₂ out h)
  | redex =>
    simp only [hk] at h
    by_cases hreb : Nat.blt (clampDepthFO d e) d = true
    · rw [if_pos hreb] at h
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : whnfFastP prim fuel final limit (clampDepthFO d e) e with
      | error _ => simp only [h0] at h; exact nomatch h
      | ok r0 =>
        simp only [h0] at h
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e) r0 = true
        · rw [if_pos hrz] at h
          obtain rfl := SilentM.ok.inj h
          exact red_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.whnf _ e r0 h0)
        · rw [if_neg hrz] at h; exact nomatch h
    · rw [if_neg hreb] at h
      cases hwc : whnfCoreFastP prim fuel final limit d e with
      | error _ => simp only [hwc] at h; exact nomatch h
      | ok e₁ =>
        simp only [hwc] at h
        cases hnat : (if prim.any && isPrimRedCandidate prim e₁ then
            reducePrimFastP prim fuel final limit d e₁
          else if isNatRedCandidate e₁ then
            reduceNatFastP prim fuel final limit d e₁
          else .ok none) with
        | error _ => simp only [hnat] at h; exact nomatch h
        | ok res =>
          simp only [hnat] at h
          cases res with
          | some e₂ =>
            by_cases hpc : (prim.any && isPrimRedCandidate prim e₁) = true
            · rw [if_pos hpc] at hnat
              exact .trans (ih.whnfCore d e e₁ hwc)
                (.trans (ih.reducePrim d e₁ e₂ hnat) (ih.whnf d e₂ out h))
            · rw [if_neg hpc] at hnat
              by_cases hcand : isNatRedCandidate e₁ = true
              · rw [if_pos hcand] at hnat
                exact .trans (ih.whnfCore d e e₁ hwc)
                  (.trans (ih.reduceNat d e₁ e₂ hnat) (ih.whnf d e₂ out h))
              · rw [if_neg hcand] at hnat; exact nomatch hnat
          | none =>
            rw [unfoldDefinitionIdx_eq hag] at h
            cases hud : unfoldDefinition env e₁ with
            | none => simp only [hud] at h; obtain rfl := SilentM.ok.inj h; exact ih.whnfCore d e e₁ hwc
            | some e₂ =>
              simp only [hud] at h
              exact .trans (ih.whnfCore d e e₁ hwc)
                (.trans (.delta hud) (ih.whnf d e₂ out h))

private theorem step_inferIO (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e t, inferIOFastP prim (fuel + 1) final limit d e = .ok t → Infer env .io d e t := by
  intro d e t h
  unfold inferIOFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq, bvarBoundFO_eq, fvarBoundFO_eq,
    exprMetaFO_bvarBound, exprMetaFO_fvarBound, clampDepthWithFO_fvarRange,
    exprInstLevelParamsFO_eq, pwEqFO_eq, keyEqFO_eq, instantiate1FO_eq, abstract1FO_eq,
    collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args,
    collectAppSpineAcc_singleton_fn, collectAppSpineAcc_singleton_args] at h
  have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
      (hk : (if Nat.blt (clampDepthFO d e₀) d then
        match inferIOFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
        | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
        | .error _ => .error ()
      else kCont) = .ok t)
      (hfall : kCont = .ok t → Infer env .io d e₀ t) : Infer env .io d e₀ t := by
    by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
    · rw [if_pos hreb] at hk
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : inferIOFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
      | error _ => simp only [h0] at hk; exact nomatch hk
      | ok r0 =>
        simp only [h0] at hk
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
        · rw [if_pos hrz] at hk
          obtain rfl := SilentM.ok.inj hk
          exact infer_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.inferIO _ e₀ r0 h0)
        · rw [if_neg hrz] at hk; exact nomatch hk
    · rw [if_neg hreb] at hk
      exact hfall hk
  cases e with
  | sort u => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .sort
  | fvar idx ty =>
    dsimp only at h
    by_cases hlt : idx < d
    · rw [if_pos hlt] at h; obtain rfl := SilentM.ok.inj h; exact .fvar hlt
    · rw [if_neg hlt] at h; exact nomatch h
  | const n us =>
    dsimp only at h
    rw [hag n] at h
    cases hf : env.find? n with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      by_cases htw : ci.isTowerEntry = true
      · rw [if_pos htw] at h; exact nomatch h
      rw [if_neg htw] at h
      have htwF : ci.isTowerEntry = false := by
        cases h1 : ci.isTowerEntry with
        | false => rfl
        | true => exact absurd h1 htw
      by_cases hlen : (us.length == ci.toConstantVal.levelParams.length) = true
      · rw [if_pos hlen] at h; obtain rfl := SilentM.ok.inj h
        exact .const hf htwF (eq_of_beq hlen)
      · rw [if_neg hlen] at h; exact nomatch h
  | lit l =>
    cases l with
    | natVal n =>
      dsimp only at h
      rw [natLitSupportedIdx_eq hag] at h
      by_cases hs : natLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h; exact .natLit hs
      · rw [if_neg hs] at h; exact nomatch h
    | strVal s =>
      dsimp only at h
      rw [strLitSupportedIdx_eq hag] at h
      by_cases hs : strLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h; exact .strLit hs
      · rw [if_neg hs] at h; exact nomatch h
  | forallE ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .forallE ty body mb) h fun h => ?_
    cases hty : inferIOFastP prim fuel final limit d ty with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          cases hb : inferIOForallTeleFastP prim fuel final limit (d + 1) body [.fvar d ty] with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok v =>
            simp only [hb] at h
            by_cases hpw : (Level.zeronessOf v == mb.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferIOForallTele (d + 1) body [.fvar d ty] v rfl hb
              rw [Expr.instantiateList_cons, Expr.instantiateList_nil] at hsb
              exact .forallE (ih.inferIO d ty sty hty) (ih.whnf d sty (.sort u) hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | lam ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .lam ty body mb) h fun h => ?_
    by_cases htele : ((Expr.lam ty body mb).bvarBound == 0 &&
        Nat.ble (Expr.lam ty body mb).fvarRange d) = true
    · rw [if_pos htele] at h
      obtain ⟨hbbB, hfvB⟩ := Bool.and_eq_true _ _ |>.mp htele
      have hbb : (Expr.lam ty body mb).bvarBound ≤ 0 := Nat.le_of_eq (eq_of_beq hbbB)
      have hfv : (Expr.lam ty body mb).fvarRange ≤ d := Nat.le_of_ble_eq_true hfvB
      obtain ⟨rawTy, hinf, ht⟩ := ih.inferIOLamTele d 0 (.lam ty body mb) [] t rfl trivial hfv hbb h
      rw [Expr.instantiateList_nil] at hinf
      rw [abstractRange_zero] at ht
      subst ht
      exact hinf
    · rw [if_neg htele] at h
      cases hb : inferIOFastP prim fuel final limit (d + 1) (body.instantiate1 (.fvar d ty) 0) with
      | error _ => simp only [hb] at h; exact nomatch h
      | ok bt =>
        simp only [hb] at h
        cases hlpw : body.lamPw with
        | some pwI =>
          simp only [hlpw] at h
          by_cases hpw : (mb.pw == pwI) = true
          · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
            exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
              (fun h' => nomatch h') (fun h' => nomatch h')
              (ih.inferIO (d + 1) _ bt hb)
              (fun pw' h' => by simp only [hlpw] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
              (fun h' => by simp only [hlpw] at h'; exact nomatch h')
              (fun h' => by simp only [hlpw] at h'; exact nomatch h')
              (fun h' => by simp only [hlpw] at h'; exact nomatch h')
          · rw [if_neg hpw] at h; exact nomatch h
        | none =>
          simp only [hlpw] at h
          cases hbtt : inferIOFastP prim fuel final limit (d + 1) bt with
          | error _ => simp only [hbtt] at h; exact nomatch h
          | ok btt =>
            simp only [hbtt] at h
            cases hwb : whnfFastP prim fuel final limit (d + 1) btt with
            | error _ => simp only [hwb] at h; exact nomatch h
            | ok wb =>
              simp only [hwb] at h
              cases hsv : exprAsSort? wb with
              | none => simp only [hsv] at h; exact nomatch h
              | some vb =>
                simp only [hsv] at h
                have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                by_cases hpw : (Level.zeronessOf vb == mb.pw) = true
                · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                  exact .lam (s := .bvar 0) (u := .zero)
                    (fun h' => nomatch h') (fun h' => nomatch h')
                    (ih.inferIO (d + 1) _ bt hb)
                    (fun _ h' => by simp only [hlpw] at h'; exact nomatch h')
                    (fun _ => ih.inferIO (d + 1) bt btt hbtt)
                    (fun _ => ih.whnf (d + 1) btt (.sort vb) hwb)
                    (fun _ => eq_of_beq hpw)
                · rw [if_neg hpw] at h; exact nomatch h
  | app f a =>
    dsimp only at h
    refine hrebStep (e₀ := .app f a) h fun h => ?_
    cases hf : inferIOFastP prim fuel final limit d (Expr.app f a).getAppFn with
    | error _ => simp only [hf] at h; exact nomatch h
    | ok tf =>
      simp only [hf] at h
      have htf : Infer env .io d (Expr.app f a).getAppFn (tf.instantiateList [] 0) := by
        rw [Expr.instantiateList_nil]; exact ih.inferIO d _ tf hf
      have hres := ih.inferIOAppSpine d (Expr.app f a).getAppFn tf [] (Expr.app f a).getAppArgs t rfl htf h
      rwa [Expr.mkAppN_getApp'] at hres
  | proj sn i pe =>
    dsimp only at h
    refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
    cases hpe : inferIOFastP prim fuel final limit d pe with
    | error _ => simp only [hpe] at h; exact nomatch h
    | ok tpe =>
      simp only [hpe] at h
      cases hw : whnfFastP prim fuel final limit d tpe with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok te =>
        simp only [hw] at h
        cases hhd : exprAsConst? te.getAppFn with
        | none => simp only [hhd] at h; exact nomatch h
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          rw [hag.findProj?_eq] at h
          cases hfp : env.findProj? hd.name i with
          | none => simp only [hfp] at h; exact nomatch h
          | some entry =>
            simp only [hfp] at h
            by_cases hcond : (hd.name == sn && te.getAppArgs.length == entry.numParams &&
                hd.levels.length == entry.levelParams.length &&
                entry.fireOkPure fuel hd.levels) = true
            · rw [if_pos hcond] at h
              have hres := projEntryTypeAtClosedFO?_eq_some (liftOptSilent_ok h)
              subst hres
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨hname, hlen⟩, husl⟩, hfire⟩ := hcond
              rw [hname] at hfn hfp
              exact .proj (ih.inferIO d pe tpe hpe) (ih.whnf d tpe te hw)
                hfn hfp hlen husl (fireOkPure_sem hfire)
            · rw [if_neg hcond] at h; exact nomatch h
  | letE _ _ _ _ | bvar _ => exact nomatch h

private theorem step_defeqStuck (hag : EnvAgree final limit env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d a' b', defeqStuckFastP prim (fuel + 1) final limit d a' b' = .ok true → DefEq env d a' b' := by
  intro d a' b' h
  unfold defeqStuckFastP at h
  simp only [pwEqFO_eq, strLitToConstructorFO_eq] at h
  have hspec := classifyStuckFO_spec env d a' b'
  cases hact : classifyStuckFO a' b' with
  | okTrue => rw [hact] at hspec; exact hspec
  | okFalse => simp only [hact] at h; exact nomatch h
  | eqLevel u v =>
    simp only [hact] at h hspec
    exact hspec (Level.isEquivPure_sound (liftOptSilent_ok h))
  | eqConst us us' =>
    simp only [hact] at h hspec
    cases hl : liftOptSilent (md := md) (Level.isEquivListPure fuel us us') with
    | error _ => simp only [hl] at h; exact nomatch h
    | ok bl =>
      simp only [hl] at h
      cases bl with
      | true => exact hspec (Level.isEquivListPure_sound (liftOptSilent_ok hl))
      | false => exact ih.stuckIrrel d a' b' h
  | defeqPair x y =>
    simp only [hact] at h hspec
    exact hspec (ih.defeq d true x y h)
  | strLitL st =>
    simp only [hact] at h hspec
    rw [strLitSupportedIdx_eq hag] at h
    by_cases hs : strLitSupported env = true
    · rw [if_pos hs] at h
      exact hspec hs (ih.defeq d true _ b' h)
    · rw [if_neg hs] at h
      exact ih.stuckIrrel d a' b' h
  | strLitR st =>
    simp only [hact] at h hspec
    rw [strLitSupportedIdx_eq hag] at h
    by_cases hs : strLitSupported env = true
    · rw [if_pos hs] at h
      exact hspec hs (ih.defeq d true a' _ h)
    · rw [if_neg hs] at h
      exact ih.stuckIrrel d a' b' h
  | binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
    simp only [hact] at h hspec
    cases h1 : defeqFastP prim fuel final limit d true ty₁ ty₂ with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok b1 =>
      simp only [h1] at h
      cases b1 with
      | false => exact nomatch h
      | true =>
        cases h2 : defeqTeleFastP prim fuel final limit (d + 1) isForall body₁ body₂ [.fvar d ty₂] with
        | error _ => simp only [h2] at h; exact nomatch h
        | ok b2 =>
          simp only [h2] at h
          cases b2 with
          | false => exact nomatch h
          | true =>
            by_cases hpw : (m₁.pw == m₂.pw) = true
            · have hde2 := ih.defeqTele (d + 1) isForall body₁ body₂ [.fvar d ty₂] rfl h2
              rw [Expr.instantiateList_cons, Expr.instantiateList_nil,
                Expr.instantiateList_cons, Expr.instantiateList_nil] at hde2
              exact hspec (ih.defeq d true ty₁ ty₂ h1) hde2 (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | appApp fn₁ fn₂ as₁ as₂ =>
    simp only [hact] at h hspec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hspec
    cases hfn : defeqFastP prim fuel final limit d true a'.getAppFn b'.getAppFn with
    | error _ => simp only [hfn] at h; exact nomatch h
    | ok bfn =>
      simp only [hfn] at h
      cases bfn with
      | false => exact ih.stuckIrrel d a' b' h
      | true =>
        cases hargs : defEqListFastP prim fuel final limit d a'.getAppArgs b'.getAppArgs with
        | error _ => simp only [hargs] at h; exact nomatch h
        | ok bargs =>
          simp only [hargs] at h
          cases bargs with
          | true => exact .spine (ih.defeq d true _ _ hfn) (ih.defEqList d _ _ hargs)
          | false => exact ih.stuckIrrel d a' b' h
  | projSub e₁ e₂ =>
    simp only [hact] at h hspec
    cases he1 : defeqFastP prim fuel final limit d true e₁ e₂ with
    | error _ => simp only [he1] at h; exact nomatch h
    | ok be1 =>
      simp only [he1] at h
      cases be1 with
      | true => exact hspec (ih.defeq d true e₁ e₂ he1)
      | false => exact ih.stuckIrrel d a' b' h
  | etaL ty₁ body₁ m₁ =>
    simp only [hact] at h hspec
    cases he : etaCertFastP prim fuel final limit d ty₁ body₁ m₁ b' with
    | error _ => simp only [he] at h; exact nomatch h
    | ok be =>
      simp only [he] at h
      cases be with
      | true => rw [hspec]; exact ih.etaCert d ty₁ body₁ m₁ b' he
      | false => exact ih.stuckIrrel d a' b' h
  | etaR ty₂ body₂ m₂ =>
    simp only [hact] at h hspec
    cases he : etaCertFastP prim fuel final limit d ty₂ body₂ m₂ a' with
    | error _ => simp only [he] at h; exact nomatch h
    | ok be =>
      simp only [he] at h
      cases be with
      | true => rw [hspec]; exact .symm (ih.etaCert d ty₂ body₂ m₂ a' he)
      | false => exact ih.stuckIrrel d a' b' h
  | irrel =>
    simp only [hact] at h
    exact ih.stuckIrrel d a' b' h

private theorem step_defeqCore (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d pi a' b', defeqCoreFastP prim (fuel + 1) final limit d pi a' b' = .ok true → DefEq env d a' b' := by
  intro d pi a' b' h
  unfold defeqCoreFastP at h
  simp only [exprEqFO_eq, natBeq_eq_beq, hasFvarFO_eq, exprQuickPairFO_eq,
    reducibilityHintLtFO_eq] at h
  by_cases heq' : (a' == b') = true
  · obtain rfl := eq_of_beq heq'; exact .refl
  rw [if_neg heq'] at h
  by_cases hreb : Nat.blt (clampDepthPairFO d a' b') d = true
  · rw [if_pos hreb] at h
    obtain ⟨hlt, haD, hbD⟩ := clampDepthPairFO_lt hreb
    exact defeq_lift_open hSC (Nat.le_of_lt hlt) haD hbD (ih.defeqCore _ pi a' b' h)
  rw [if_neg hreb] at h
  have hAfterSH :
      (match (if pi && !a'.quickPair b' then
           propIrrelFastP prim fuel final limit d a' b' else .ok false : SilentM md Bool) with
       | .error _ => .error ()
       | .ok bpr =>
         match bpr with
         | true => .ok true
         | false =>
           match (if d == 0 then
               if prim.any && isPrimRedCandidate prim a' then
                 reducePrimFastP prim fuel final limit d a'
               else if isNatRedCandidate a' then
                 reduceNatFastP prim fuel final limit d a'
               else .ok none
             else .ok none : SilentM md (Option (Expr md))) with
           | .error _ => .error ()
           | .ok resL =>
             match resL with
             | some a₂ =>
               match whnfCoreFastP prim fuel final limit d a₂ with
               | .error _ => .error ()
               | .ok a₂' => defeqCoreFastP prim fuel final limit d true a₂' b'
             | none =>
               match (if d == 0 then
                   if prim.any && isPrimRedCandidate prim b' then
                     reducePrimFastP prim fuel final limit d b'
                   else if isNatRedCandidate b' then
                     reduceNatFastP prim fuel final limit d b'
                   else .ok none
                 else .ok none : SilentM md (Option (Expr md))) with
               | .error _ => .error ()
               | .ok resR =>
                 match resR with
                 | some b₂ =>
                   match whnfCoreFastP prim fuel final limit d b₂ with
                   | .error _ => .error ()
                   | .ok b₂' => defeqCoreFastP prim fuel final limit d true a' b₂'
                 | none =>
                   match unfoldInfoIdx final limit a' with
                   | some infoA =>
                     match unfoldInfoIdx final limit b' with
                     | some infoB =>
                       if ReducibilityHint.lt infoB.hint infoA.hint then
                         match whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoA a') with
                         | .error _ => .error ()
                         | .ok a₂' => defeqCoreFastP prim fuel final limit d false a₂' b'
                       else if ReducibilityHint.lt infoA.hint infoB.hint then
                         match whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoB b') with
                         | .error _ => .error ()
                         | .ok b₂' => defeqCoreFastP prim fuel final limit d false a' b₂'
                       else
                         defeqFastP prim fuel final limit d false
                           (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                     | none =>
                       match whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoA a') with
                       | .error _ => .error ()
                       | .ok a₂' => defeqCoreFastP prim fuel final limit d false a₂' b'
                   | none =>
                     match unfoldInfoIdx final limit b' with
                     | some infoB =>
                       match whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoB b') with
                       | .error _ => .error ()
                       | .ok b₂' => defeqCoreFastP prim fuel final limit d false a' b₂'
                     | none =>
                       defeqStuckFastP prim fuel final limit d a' b' : SilentM md Bool) = .ok true →
      DefEq env d a' b' := by
    intro h
    cases hpr : (if pi && !a'.quickPair b' then
        propIrrelFastP prim fuel final limit d a' b' else .ok false) with
    | error _ => simp only [hpr] at h; exact nomatch h
    | ok bpr =>
      simp only [hpr] at h
      cases bpr with
      | true =>
        by_cases hpc : (pi && !a'.quickPair b') = true
        · rw [if_pos hpc] at hpr; exact ih.propIrrel d a' b' hpr
        · rw [if_neg hpc] at hpr; exact nomatch hpr
      | false =>
        cases hrl : (if d == 0 then
            if prim.any && isPrimRedCandidate prim a' then
              reducePrimFastP prim fuel final limit d a'
            else if isNatRedCandidate a' then
              reduceNatFastP prim fuel final limit d a'
            else .ok none
          else .ok none) with
        | error _ => simp only [hrl] at h; exact nomatch h
        | ok resL =>
          simp only [hrl] at h
          cases resL with
          | some a₂ =>
            have hredA : Red env d a' a₂ := by
              by_cases hd0 : (d == 0) = true
              · rw [if_pos hd0] at hrl
                by_cases hpc : (prim.any && isPrimRedCandidate prim a') = true
                · rw [if_pos hpc] at hrl; exact ih.reducePrim d a' a₂ hrl
                · rw [if_neg hpc] at hrl
                  by_cases hnc : isNatRedCandidate a' = true
                  · rw [if_pos hnc] at hrl; exact ih.reduceNat d a' a₂ hrl
                  · rw [if_neg hnc] at hrl; exact nomatch hrl
              · rw [if_neg hd0] at hrl; exact nomatch hrl
            cases hwa : whnfCoreFastP prim fuel final limit d a₂ with
            | error _ => simp only [hwa] at h; exact nomatch h
            | ok a₂' =>
              simp only [hwa] at h
              exact .redL (.trans hredA (ih.whnfCore d a₂ a₂' hwa))
                (ih.defeqCore d true a₂' b' h)
          | none =>
            cases hrr : (if d == 0 then
                if prim.any && isPrimRedCandidate prim b' then
                  reducePrimFastP prim fuel final limit d b'
                else if isNatRedCandidate b' then
                  reduceNatFastP prim fuel final limit d b'
                else .ok none
              else .ok none) with
            | error _ => simp only [hrr] at h; exact nomatch h
            | ok resR =>
              simp only [hrr] at h
              cases resR with
              | some b₂ =>
                have hredB : Red env d b' b₂ := by
                  by_cases hd0 : (d == 0) = true
                  · rw [if_pos hd0] at hrr
                    by_cases hpc : (prim.any && isPrimRedCandidate prim b') = true
                    · rw [if_pos hpc] at hrr; exact ih.reducePrim d b' b₂ hrr
                    · rw [if_neg hpc] at hrr
                      by_cases hnc : isNatRedCandidate b' = true
                      · rw [if_pos hnc] at hrr; exact ih.reduceNat d b' b₂ hrr
                      · rw [if_neg hnc] at hrr; exact nomatch hrr
                  · rw [if_neg hd0] at hrr; exact nomatch hrr
                cases hwb : whnfCoreFastP prim fuel final limit d b₂ with
                | error _ => simp only [hwb] at h; exact nomatch h
                | ok b₂' =>
                  simp only [hwb] at h
                  exact .redR (.trans hredB (ih.whnfCore d b₂ b₂' hwb))
                    (ih.defeqCore d true a' b₂' h)
              | none =>
                cases hua : unfoldInfoIdx final limit a' with
                | some infoA =>
                  simp only [hua] at h
                  have hda := unfoldInfoIdx_unfold_eq hag hua
                  cases hub : unfoldInfoIdx final limit b' with
                  | some infoB =>
                    simp only [hub] at h
                    have hdb := unfoldInfoIdx_unfold_eq hag hub
                    by_cases hlt1 : ReducibilityHint.lt infoB.hint infoA.hint = true
                    · rw [if_pos hlt1] at h
                      cases hwa : whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoA a') with
                      | error _ => simp only [hwa] at h; exact nomatch h
                      | ok a₂' =>
                        simp only [hwa] at h
                        exact .redL (.trans (.delta hda) (ih.whnfCore d _ a₂' hwa))
                          (ih.defeqCore d false a₂' b' h)
                    rw [if_neg hlt1] at h
                    by_cases hlt2 : ReducibilityHint.lt infoA.hint infoB.hint = true
                    · rw [if_pos hlt2] at h
                      cases hwb : whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoB b') with
                      | error _ => simp only [hwb] at h; exact nomatch h
                      | ok b₂' =>
                        simp only [hwb] at h
                        exact .redR (.trans (.delta hdb) (ih.whnfCore d _ b₂' hwb))
                          (ih.defeqCore d false a' b₂' h)
                    rw [if_neg hlt2] at h
                    exact .deltaBoth hda hdb (ih.defeq d false _ _ h)
                  | none =>
                    simp only [hub] at h
                    cases hwa : whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoA a') with
                    | error _ => simp only [hwa] at h; exact nomatch h
                    | ok a₂' =>
                      simp only [hwa] at h
                      exact .redL (.trans (.delta hda) (ih.whnfCore d _ a₂' hwa))
                        (ih.defeqCore d false a₂' b' h)
                | none =>
                  simp only [hua] at h
                  cases hub : unfoldInfoIdx final limit b' with
                  | some infoB =>
                    simp only [hub] at h
                    have hdb := unfoldInfoIdx_unfold_eq hag hub
                    cases hwb : whnfCoreFastP prim fuel final limit d (applyUnfoldInfo infoB b') with
                    | error _ => simp only [hwb] at h; exact nomatch h
                    | ok b₂' =>
                      simp only [hwb] at h
                      exact .redR (.trans (.delta hdb) (ih.whnfCore d _ b₂' hwb))
                        (ih.defeqCore d false a' b₂' h)
                  | none =>
                    simp only [hub] at h
                    exact ih.defeqStuck d a' b' h
  cases hsm : sameHeadMatchFO a' b' with
  | none => simp only [hsm] at h; exact hAfterSH h
  | constEq us us' as bs =>
    simp only [hsm] at h
    obtain ⟨n, haf, hbf, rfl, rfl⟩ := sameHeadMatchFO_const hsm
    cases hlv : Level.isEquivListPure fuel us us' with
    | none => simp only [hlv] at h; exact hAfterSH h
    | some blv =>
      simp only [hlv] at h
      cases blv with
      | false => exact hAfterSH h
      | true =>
        cases hdl : defEqListFastP prim fuel final limit d a'.getAppArgs b'.getAppArgs with
        | error _ => simp only [hdl] at h; exact nomatch h
        | ok bsh =>
          simp only [hdl] at h
          cases bsh with
          | true =>
            exact .constSpine haf hbf (Level.isEquivListPure_sound hlv)
              (ih.defEqList d _ _ hdl)
          | false => exact hAfterSH h
  | fvarEq as bs =>
    simp only [hsm] at h
    obtain ⟨i, ty₁, ty₂, haf, hbf, rfl, rfl⟩ := sameHeadMatchFO_fvar hsm
    cases hdl : defEqListFastP prim fuel final limit d a'.getAppArgs b'.getAppArgs with
    | error _ => simp only [hdl] at h; exact nomatch h
    | ok bsh =>
      simp only [hdl] at h
      cases bsh with
      | true => exact .spine (by rw [haf, hbf]; exact .fvar) (ih.defEqList d _ _ hdl)
      | false => exact hAfterSH h

private theorem step_defeq (hSC : StoreClosed env)
    (ih : CoreFastSound prim final limit env fuel) :
    ∀ d pi a b, defeqFastP prim (fuel + 1) final limit d pi a b = .ok true → DefEq env d a b := by
  intro d pi a b h
  unfold defeqFastP at h
  simp only [exprEqFO_eq, natBeq_eq_beq, hasFvarFO_eq, exprIsBoolTrueFO_eq] at h
  by_cases heq : (a == b) = true
  · obtain rfl := eq_of_beq heq; exact .refl
  rw [if_neg heq] at h
  by_cases hreb : Nat.blt (clampDepthPairFO d a b) d = true
  · rw [if_pos hreb] at h
    obtain ⟨hlt, haD, hbD⟩ := clampDepthPairFO_lt hreb
    exact defeq_lift_open hSC (Nat.le_of_lt hlt) haD hbD (ih.defeq _ pi a b h)
  rw [if_neg hreb] at h
  by_cases hc : (pi && b.isBoolTrue && d == 0) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true] at hc
    have hbT : b = .const boolTrueName [] := by
      cases b with
      | const c us =>
        cases us with
        | nil =>
          have hbt2 := hc.1.2
          simp only [Expr.isBoolTrue, beq_iff_eq] at hbt2
          rw [hbt2]
        | cons _ _ => exact nomatch hc.1.2
      | _ => exact nomatch hc.1.2
    cases hw : whnfFastP prim fuel final limit d a with
    | error _ => simp only [hw] at h; exact nomatch h
    | ok w =>
      simp only [hw] at h
      by_cases hwt : w.isBoolTrue = true
      · rw [hbT]
        exact .boolTrue (ih.whnf d a w hw) hwt
      · rw [if_neg hwt] at h
        exact .redL (ih.whnf d a w hw) (ih.defeqCore d pi w b h)
  · rw [if_neg hc] at h
    cases hwa : whnfCoreFastP prim fuel final limit d a with
    | error _ => simp only [hwa] at h; exact nomatch h
    | ok a' =>
      simp only [hwa] at h
      cases hwb : whnfCoreFastP prim fuel final limit d b with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok b' =>
        simp only [hwb] at h
        exact .redBoth (ih.whnfCore d a a' hwa) (ih.whnfCore d b b' hwb)
          (ih.defeqCore d pi a' b' h)

private theorem step_whnfBetaSpine (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e subsRev args out,
      allBVarClosedFO subsRev = true →
      whnfBetaSpineFastP prim (fuel + 1) final limit d e subsRev args = .ok out →
      Red env d (Expr.mkAppN (e.instantiateList subsRev 0) args) out := by
  intro d e subsRev args out hsubs h
  unfold whnfBetaSpineFastP at h
  cases args with
  | nil =>
    dsimp only [Expr.mkAppN] at h ⊢
    rw [instantiateListClosedFO_eq e subsRev hsubs 0] at h
    cases hlam : exprAsLam? (e.instantiateList subsRev 0) with
    | some _ => simp only [hlam] at h; obtain rfl := SilentM.ok.inj h; exact .refl
    | none => simp only [hlam] at h; exact ih.whnfCore d _ out h
  | cons arg rest =>
    dsimp only at h
    cases hlam : exprAsLam? e with
    | none =>
      simp only [hlam] at h
      rw [instantiateListClosedFO_eq e subsRev hsubs 0] at h
      exact ih.whnfCore d _ out h
    | some p =>
      simp only [hlam] at h
      have he := exprAsLam?_eq_some hlam; subst he
      by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
      · rw [if_pos hbb] at h
        have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
          simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
        by_cases hnev : p.bmeta.pw.isNever = true
        · rw [if_pos hnev] at h
          have hnext := ih.whnfBetaSpine d p.body (arg :: subsRev) rest out hsubs' h
          rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
          dsimp only [Expr.mkAppN]
          rw [Expr.instantiateList]
          exact .trans (red_mkAppN_fn (.betaGate hnev) rest) hnext
        · rw [if_neg hnev] at h
          cases hta : inferIOFastP prim fuel final limit d arg with
          | error _ => simp only [hta] at h; exact nomatch h
          | ok ta =>
            simp only [hta] at h
            rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
            cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok okd =>
              simp only [hde] at h
              cases okd with
              | true =>
                have hnext := ih.whnfBetaSpine d p.body (arg :: subsRev) rest out hsubs' h
                rw [Expr.instantiateList_cons subsRev p.body arg 0] at hnext
                dsimp only [Expr.mkAppN]
                rw [Expr.instantiateList]
                exact .trans (red_mkAppN_fn (.beta (ih.inferIO d arg ta hta)
                  (ih.defeq d true ta _ hde)) rest) hnext
              | false =>
                rw [instantiateListClosedFO_eq (.lam p.ty p.body p.bmeta) subsRev hsubs 0] at h
                obtain rfl := SilentM.ok.inj h
                exact .refl
      · rw [if_neg hbb] at h
        rw [instantiateListClosedFO_eq (.lam p.ty p.body p.bmeta) subsRev hsubs 0] at h
        obtain rfl := SilentM.ok.inj h
        exact .refl

private theorem step_inferIOAppSpine (ih : CoreFastSound prim final limit env fuel) :
    ∀ d f tySpine subsRev args out,
      allBVarClosedFO subsRev = true →
      Infer env .io d f (tySpine.instantiateList subsRev 0) →
      inferIOAppSpineFastP prim (fuel + 1) final limit d tySpine subsRev args = .ok out →
      Infer env .io d (Expr.mkAppN f args) out := by
  intro d f tySpine subsRev args out hsubs hf h
  unfold inferIOAppSpineFastP at h
  cases args with
  | nil =>
    dsimp only [Expr.mkAppN] at h ⊢
    rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
    obtain rfl := SilentM.ok.inj h
    exact hf
  | cons arg rest =>
    dsimp only [Expr.mkAppN] at h ⊢
    by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
    · rw [if_pos hbb] at h
      have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
        simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
      cases hp : exprAsForall? tySpine with
      | some p =>
        simp only [hp] at h
        have hty := exprAsForall?_eq_some hp; subst hty
        rw [Expr.instantiateList] at hf
        by_cases hnev : p.bmeta.pw.isNever = true
        · rw [if_pos hnev] at h
          have hfa : Infer env .io d (.app f arg)
              ((p.body.instantiateList subsRev 1).instantiate1 arg 0) :=
            .appSkip hf .refl hnev
          rw [← Expr.instantiateList_cons subsRev p.body arg 0] at hfa
          exact ih.inferIOAppSpine d (.app f arg) p.body (arg :: subsRev) rest out hsubs' hfa h
        · rw [if_neg hnev] at h
          cases hta : inferIOFastP prim fuel final limit d arg with
          | error _ => simp only [hta] at h; exact nomatch h
          | ok ta =>
            simp only [hta] at h
            rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
            cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok okd =>
              simp only [hde] at h
              cases okd with
              | false => exact nomatch h
              | true =>
                have hfa : Infer env .io d (.app f arg)
                    ((p.body.instantiateList subsRev 1).instantiate1 arg 0) :=
                  .app hf .refl (ih.inferIO d arg ta hta) (ih.defeq d true ta _ hde)
                rw [← Expr.instantiateList_cons subsRev p.body arg 0] at hfa
                exact ih.inferIOAppSpine d (.app f arg) p.body (arg :: subsRev) rest out hsubs' hfa h
      | none =>
        simp only [hp] at h
        rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
        cases hwf : whnfFastP prim fuel final limit d (tySpine.instantiateList subsRev 0) with
        | error _ => simp only [hwf] at h; exact nomatch h
        | ok wf =>
          simp only [hwf] at h
          cases hp2 : exprAsForall? wf with
          | none => simp only [hp2] at h; exact nomatch h
          | some p =>
            simp only [hp2] at h
            have hwfF := exprAsForall?_eq_some hp2; subst hwfF
            have hsubs1 : allBVarClosedFO [arg] = true := by
              simp only [allBVarClosedFO, hbb, Bool.and_true]
            by_cases hnev : p.bmeta.pw.isNever = true
            · rw [if_pos hnev] at h
              have hfa : Infer env .io d (.app f arg) (p.body.instantiate1 arg 0) :=
                .appSkip hf (ih.whnf d _ _ hwf) hnev
              have hfa' : Infer env .io d (.app f arg) (p.body.instantiateList [arg] 0) := by
                rwa [Expr.instantiateList_cons, Expr.instantiateList_nil]
              exact ih.inferIOAppSpine d (.app f arg) p.body [arg] rest out hsubs1 hfa' h
            · rw [if_neg hnev] at h
              cases hta : inferIOFastP prim fuel final limit d arg with
              | error _ => simp only [hta] at h; exact nomatch h
              | ok ta =>
                simp only [hta] at h
                cases hde : defeqFastP prim fuel final limit d true ta p.ty with
                | error _ => simp only [hde] at h; exact nomatch h
                | ok okd =>
                  simp only [hde] at h
                  cases okd with
                  | false => exact nomatch h
                  | true =>
                    have hfa : Infer env .io d (.app f arg) (p.body.instantiate1 arg 0) :=
                      .app hf (ih.whnf d _ _ hwf) (ih.inferIO d arg ta hta)
                        (ih.defeq d true ta p.ty hde)
                    have hfa' : Infer env .io d (.app f arg) (p.body.instantiateList [arg] 0) := by
                      rwa [Expr.instantiateList_cons, Expr.instantiateList_nil]
                    exact ih.inferIOAppSpine d (.app f arg) p.body [arg] rest out hsubs1 hfa' h
    · rw [if_neg hbb] at h; exact nomatch h

private theorem step_inferIOForallTele (ih : CoreFastSound prim final limit env fuel) :
    ∀ d e fvsRev u,
      allBVarClosedFO fvsRev = true →
      inferIOForallTeleFastP prim (fuel + 1) final limit d e fvsRev = .ok u →
      ∃ sb, Infer env .io d (e.instantiateList fvsRev 0) sb ∧ Red env d sb (.sort u) := by
  intro d e fvsRev u hsubs h
  unfold inferIOForallTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hp : exprAsForall? e with
  | some p =>
    simp only [hp] at h
    have he := exprAsForall?_eq_some hp; subst he
    rw [instantiateListClosedFO_eq p.ty fvsRev hsubs 0] at h
    cases hty : inferIOFastP prim fuel final limit d (p.ty.instantiateList fvsRev 0) with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u₀ =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          have hsubs' : allBVarClosedFO (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) = true := by
            simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and, hsubs]
          cases hrec : inferIOForallTeleFastP prim fuel final limit (d + 1) p.body
              (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) with
          | error _ => simp only [hrec] at h; exact nomatch h
          | ok v =>
            simp only [hrec] at h
            by_cases hpw : (Level.zeronessOf v == p.bmeta.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferIOForallTele (d + 1) p.body _ v hsubs' hrec
              rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hsb
              refine ⟨.sort (.imax u₀ v), ?_, .refl⟩
              rw [Expr.instantiateList]
              exact .forallE (ih.inferIO d _ sty hty) (ih.whnf d sty (.sort u₀) hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | none =>
    simp only [hp] at h
    rw [instantiateListClosedFO_eq e fvsRev hsubs 0] at h
    cases hsb : inferIOFastP prim fuel final limit d (e.instantiateList fvsRev 0) with
    | error _ => simp only [hsb] at h; exact nomatch h
    | ok sb =>
      simp only [hsb] at h
      cases hwb : whnfFastP prim fuel final limit d sb with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok wb =>
        simp only [hwb] at h
        cases hsv : exprAsSort? wb with
        | none => simp only [hsv] at h; exact nomatch h
        | some v =>
          simp only [hsv] at h
          have hwbS := exprAsSort?_eq_some hsv; subst hwbS
          obtain rfl := SilentM.ok.inj h
          exact ⟨sb, ih.inferIO d _ sb hsb, ih.whnf d sb (.sort v) hwb⟩

private theorem step_inferIOLamTele (ih : CoreFastSound prim final limit env fuel) :
    ∀ baseDepth k e fvsRev res,
      fvsRev.length = k →
      IsFvarChain baseDepth fvsRev →
      e.fvarRange ≤ baseDepth →
      e.bvarBound ≤ k →
      inferIOLamTeleFastP prim (fuel + 1) final limit baseDepth k e fvsRev = .ok res →
      ∃ rawTy, Infer env .io (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
        res = rawTy.abstractRange baseDepth k 0 := by
  intro baseDepth k e fvsRev res hlen hchain hfv hbb h
  unfold inferIOLamTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hlam : exprAsLam? e with
  | none => simp only [hlam] at h; exact nomatch h
  | some p =>
    simp only [hlam] at h
    have he := exprAsLam?_eq_some hlam; subst he
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [instantiateListClosedFO_eq p.ty fvsRev hchain.allBVarClosed 0] at h
    have hlen' : (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev).length = k + 1 := by
      simp [hlen]
    have hchain' : IsFvarChain baseDepth
        (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) :=
      ⟨⟨_, by rw [hlen]⟩, hchain⟩
    have hdom : (p.ty.instantiateList fvsRev 0).abstractRange baseDepth k 0 = p.ty := by
      rw [← hlen]
      exact abstractRange_instantiateList_fvarChain hchain p.ty 0 hfv.1 (by omega)
    cases hlpw : p.body.lamPw with
    | some pwI =>
      simp only [hlpw] at h
      have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = some pwI :=
        (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
      by_cases hpw : (p.bmeta.pw == pwI) = true
      · rw [if_pos hpw] at h
        cases hrec : inferIOLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body
            (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok resBody =>
          simp only [hrec] at h
          obtain rfl := SilentM.ok.inj h
          obtain ⟨bt, hbt, hresBody⟩ :=
            ih.inferIOLamTele baseDepth (k + 1) p.body _ resBody hlen' hchain' hfv.2 (by omega) hrec
          rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
          refine ⟨.forallE (p.ty.instantiateList fvsRev 0) (bt.abstract1 (baseDepth + k) 0) p.bmeta,
            ?_, ?_⟩
          · rw [Expr.instantiateList]
            exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
              (fun h' => nomatch h') (fun h' => nomatch h') hbt
              (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
              (fun h' => by rw [hlpw'] at h'; exact nomatch h')
              (fun h' => by rw [hlpw'] at h'; exact nomatch h')
              (fun h' => by rw [hlpw'] at h'; exact nomatch h')
          · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0, ← hresBody]
      · rw [if_neg hpw] at h; exact nomatch h
    | none =>
      simp only [hlpw] at h
      have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = none :=
        (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
      rw [instantiateListClosedFO_eq p.body _ hchain'.allBVarClosed 0] at h
      cases hbt0 : inferIOFastP prim fuel final limit (baseDepth + k + 1)
          (p.body.instantiateList (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) 0) with
      | error _ => simp only [hbt0] at h; exact nomatch h
      | ok bt =>
        simp only [hbt0] at h
        cases hbtt : inferIOFastP prim fuel final limit (baseDepth + k + 1) bt with
        | error _ => simp only [hbtt] at h; exact nomatch h
        | ok btt =>
          simp only [hbtt] at h
          cases hwb : whnfFastP prim fuel final limit (baseDepth + k + 1) btt with
          | error _ => simp only [hwb] at h; exact nomatch h
          | ok wb =>
            simp only [hwb] at h
            cases hsv : exprAsSort? wb with
            | none => simp only [hsv] at h; exact nomatch h
            | some vb =>
              simp only [hsv] at h
              have hwbS := exprAsSort?_eq_some hsv; subst hwbS
              by_cases hpw : (Level.zeronessOf vb == p.bmeta.pw) = true
              · rw [if_pos hpw, abstractRangeFO_eq] at h
                obtain rfl := SilentM.ok.inj h
                have hbt := ih.inferIO (baseDepth + k + 1) _ bt hbt0
                rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                  (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                · rw [Expr.instantiateList]
                  exact .lam (s := .bvar 0) (u := .zero)
                    (fun h' => nomatch h') (fun h' => nomatch h') hbt
                    (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                    (fun _ => ih.inferIO (baseDepth + k + 1) bt btt hbtt)
                    (fun _ => ih.whnf (baseDepth + k + 1) btt (.sort vb) hwb)
                    (fun _ => eq_of_beq hpw)
                · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0]
              · rw [if_neg hpw] at h; exact nomatch h

private theorem step_defeqTele (ih : CoreFastSound prim final limit env fuel) :
    ∀ d isForall a b fvsRev,
      allBVarClosedFO fvsRev = true →
      defeqTeleFastP prim (fuel + 1) final limit d isForall a b fvsRev = .ok true →
      DefEq env d (a.instantiateList fvsRev 0) (b.instantiateList fvsRev 0) := by
  intro d isForall a b fvsRev hsubs h
  unfold defeqTeleFastP at h
  simp only [exprEqFO_eq, pwEqFO_eq] at h
  by_cases heq : (a == b) = true
  · obtain rfl := eq_of_beq heq; exact .refl
  rw [if_neg heq] at h
  cases hbp : extractBinderPair isForall a b with
  | none =>
    simp only [hbp] at h
    rw [instantiateListClosedFO_eq a fvsRev hsubs 0,
      instantiateListClosedFO_eq b fvsRev hsubs 0] at h
    exact ih.defeq d true _ _ h
  | some bp =>
    simp only [hbp] at h
    rw [instantiateListClosedFO_eq bp.ty₁ fvsRev hsubs 0,
      instantiateListClosedFO_eq bp.ty₂ fvsRev hsubs 0] at h
    cases h1 : defeqFastP prim fuel final limit d true
        (bp.ty₁.instantiateList fvsRev 0) (bp.ty₂.instantiateList fvsRev 0) with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok b1 =>
      simp only [h1] at h
      cases b1 with
      | false => exact nomatch h
      | true =>
        have hsubs' : allBVarClosedFO (.fvar d (bp.ty₂.instantiateList fvsRev 0) :: fvsRev) = true := by
          simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and, hsubs]
        cases h2 : defeqTeleFastP prim fuel final limit (d + 1) isForall bp.body₁ bp.body₂
            (.fvar d (bp.ty₂.instantiateList fvsRev 0) :: fvsRev) with
        | error _ => simp only [h2] at h; exact nomatch h
        | ok b2 =>
          simp only [h2] at h
          cases b2 with
          | false => exact nomatch h
          | true =>
            by_cases hpw : (bp.m₁.pw == bp.m₂.pw) = true
            · have hde2 := ih.defeqTele (d + 1) isForall bp.body₁ bp.body₂ _ hsubs' h2
              rw [Expr.instantiateList_cons fvsRev bp.body₁ _ 0,
                Expr.instantiateList_cons fvsRev bp.body₂ _ 0] at hde2
              cases isForall with
              | true =>
                obtain ⟨rfl, rfl⟩ := extractBinderPair_true hbp
                rw [Expr.instantiateList, Expr.instantiateList]
                exact .forallE (ih.defeq d true _ _ h1) hde2 (eq_of_beq hpw)
              | false =>
                obtain ⟨rfl, rfl⟩ := extractBinderPair_false hbp
                rw [Expr.instantiateList, Expr.instantiateList]
                exact .lam (ih.defeq d true _ _ h1) hde2 (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h

end Steps

/-! ## Master fuel induction and public soundness corollaries -/

private theorem coreFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat}
    {env : Env md} (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    (hprim : PrimEnableValid prim env) :
    ∀ fuel : Nat, CoreFastSound prim final limit env fuel
  | 0 =>
    { reduceNat := fun _ _ _ h => by unfold reduceNatFastP at h; exact nomatch h
      extractNat := fun _ _ _ _ h => by unfold extractNatFastP at h; exact nomatch h
      extractInt := fun _ _ _ _ h => by unfold extractIntFastP at h; exact nomatch h
      extractBvOfNat := fun _ _ _ _ _ h => by unfold extractBvOfNatFastP at h; exact nomatch h
      extractChar := fun _ _ _ _ h => by unfold extractCharFastP at h; exact nomatch h
      foldCharList := fun _ _ _ _ h => by unfold foldCharListFastP at h; exact nomatch h
      reducePrimUn1 := fun _ _ _ _ _ _ h => by unfold reducePrimUn1FastP at h; exact nomatch h
      reducePrimBin2 := fun _ _ _ _ _ _ _ h => by unfold reducePrimBin2FastP at h; exact nomatch h
      reducePrimTri3 := fun _ _ _ _ _ _ _ _ h => by unfold reducePrimTri3FastP at h; exact nomatch h
      reducePrim := fun _ _ _ h => by unfold reducePrimFastP at h; exact nomatch h
      iotaRec := fun _ _ _ h => by unfold iotaRecFastP at h; exact nomatch h
      majorToCtor := fun _ _ _ _ _ _ _ _ _ h => by unfold majorToCtorFastP at h; exact nomatch h
      structEtaCertWith := fun _ _ _ _ _ _ _ h => by unfold structEtaCertWithFastP at h; exact nomatch h
      structEtaCertWith_proj := fun _ _ _ _ _ _ _ _ _ _ _ h => by unfold structEtaCertWithFastP at h; exact nomatch h
      defeqCore := fun _ _ _ _ h => by unfold defeqCoreFastP at h; exact nomatch h
      whnfCore := fun _ _ _ h => by unfold whnfCoreFastP at h; exact nomatch h
      inferIO := fun _ _ _ h => by unfold inferIOFastP at h; exact nomatch h
      structUnitCert := fun _ _ _ h => by unfold structUnitCertFastP at h; exact nomatch h
      proofIrrel := fun _ _ _ h => by unfold proofIrrelFastP at h; exact nomatch h
      propIrrel := fun _ _ _ h => by unfold propIrrelFastP at h; exact nomatch h
      stuckIrrel := fun _ _ _ h => by unfold stuckIrrelFastP at h; exact nomatch h
      defeqStuck := fun _ _ _ h => by unfold defeqStuckFastP at h; exact nomatch h
      whnf := fun _ _ _ h => by unfold whnfFastP at h; exact nomatch h
      iotaCertsSpine := fun _ _ _ _ _ _ h => by unfold iotaCertsSpineFastP at h; exact nomatch h
      structEtaProjCerts := fun _ _ _ _ _ _ _ h => by unfold structEtaProjCertsFastP at h; exact nomatch h
      etaCert := fun _ _ _ _ _ h => by unfold etaCertFastP at h; exact nomatch h
      defEqList := fun _ _ _ h => by unfold defEqListFastP at h; exact nomatch h
      defeq := fun _ _ _ _ h => by unfold defeqFastP at h; exact nomatch h
      whnfBetaSpine := fun _ _ _ _ _ _ h => by unfold whnfBetaSpineFastP at h; exact nomatch h
      inferIOAppSpine := fun _ _ _ _ _ _ _ _ h => by unfold inferIOAppSpineFastP at h; exact nomatch h
      inferIOForallTele := fun _ _ _ _ _ h => by unfold inferIOForallTeleFastP at h; exact nomatch h
      inferIOLamTele := fun _ _ _ _ _ _ _ _ _ h => by unfold inferIOLamTeleFastP at h; exact nomatch h
      defeqTele := fun _ _ _ _ _ _ h => by unfold defeqTeleFastP at h; exact nomatch h }
  | fuel + 1 =>
    let ih := coreFast_soundP hag hSC hprim fuel
    { reduceNat := step_reduceNat hag ih
      extractNat := step_extractNat ih
      extractInt := step_extractInt ih
      extractBvOfNat := step_extractBvOfNat hag ih
      extractChar := step_extractChar hag ih
      foldCharList := step_foldCharList ih
      reducePrimUn1 := step_reducePrimUn1 hag hprim ih
      reducePrimBin2 := step_reducePrimBin2 hag hprim ih
      reducePrimTri3 := step_reducePrimTri3 hag hprim ih
      reducePrim := step_reducePrim hag ih
      iotaRec := step_iotaRec hag ih
      majorToCtor := step_majorToCtor hag ih
      structEtaCertWith := fun d a b tb wtb htb hred h => by
        obtain ⟨c, us, cvc, cnP, cnF, T, us', cvT, caps, hafn, hfc, hal, hwfn, hfT,
          heta, hctor, hrT, hrc, hwl, husl, hclps, hslots, hlev, hic, hproj, hdp, hdf⟩ :=
          step_structEtaCertWith_both hag ih h
        exact .structEta htb hred hafn hfc hal hwfn hfT heta hctor hrT hrc hwl husl
          hclps hslots hlev hic hproj hdp hdf
      structEtaCertWith_proj := fun d a b wtb T us' cvT caps hwfn hfT hts h => by
        obtain ⟨_, _, _, _, _, T₀, us'₀, cvT₀, caps₀, _, _, _, hwfn₀, hfT₀,
          _, _, _, _, _, _, _, _, _, _, hproj, _, _⟩ :=
          step_structEtaCertWith_both hag ih h
        obtain ⟨rfl, rfl⟩ := Expr.const.inj (hwfn₀.symm.trans hwfn)
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hfT₀.symm.trans hfT))
        exact hproj hts
      defeqCore := step_defeqCore hag hSC ih
      whnfCore := step_whnfCore hag hSC ih
      inferIO := step_inferIO hag hSC ih
      structUnitCert := step_structUnitCert hag ih
      proofIrrel := step_proofIrrel hag ih
      propIrrel := step_propIrrel hag ih
      stuckIrrel := step_stuckIrrel ih
      defeqStuck := step_defeqStuck hag ih
      whnf := step_whnf hag hSC ih
      iotaCertsSpine := step_iotaCertsSpine ih
      structEtaProjCerts := step_structEtaProjCerts hag ih
      etaCert := step_etaCert ih
      defEqList := step_defEqList ih
      defeq := step_defeq hSC ih
      whnfBetaSpine := step_whnfBetaSpine ih
      inferIOAppSpine := step_inferIOAppSpine ih
      inferIOForallTele := step_inferIOForallTele ih
      inferIOLamTele := step_inferIOLamTele ih
      defeqTele := step_defeqTele ih }

/-- Soundness of `whnfCoreFastP` into `Rules.Red`. -/
theorem whnfCoreFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfCoreFastP prim fuel final limit d e = .ok out) :
    Rules.Red env d e out :=
  (coreFast_soundP hag hSC hprim fuel).whnfCore d e out h

/-- Soundness of `whnfFastP` into `Rules.Red`. -/
theorem whnfFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfFastP prim fuel final limit d e = .ok out) :
    Rules.Red env d e out :=
  (coreFast_soundP hag hSC hprim fuel).whnf d e out h

/-- Soundness of `ensureSortFastP` into `Rules.Red env d e (.sort u)`. -/
theorem ensureSortFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {e : Expr md} {u : Level}
    (h : ensureSortFastP prim fuel final limit d e = .ok u) :
    Rules.Red env d e (.sort u) := by
  unfold ensureSortFastP at h
  cases hw : whnfFastP prim fuel final limit d e with
  | error _ => simp only [hw] at h; exact nomatch h
  | ok w =>
    simp only [hw] at h
    cases hs : exprAsSort? w with
    | none => simp only [hs] at h; exact nomatch h
    | some v =>
      simp only [hs] at h
      have hws := exprAsSort?_eq_some hs; subst hws
      obtain rfl := SilentM.ok.inj h
      exact whnfFast_soundP hag hSC hprim hw

/-- Soundness of `inferIOFastP` into `Rules.Infer env .io`. -/
theorem inferIOFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {e t : Expr md}
    (h : inferIOFastP prim fuel final limit d e = .ok t) :
    Rules.Infer env .io d e t :=
  (coreFast_soundP hag hSC hprim fuel).inferIO d e t h

/-- Soundness of `defeqFastP` into `Rules.DefEq`. -/
theorem defeqFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {pi : Bool} {a b : Expr md}
    (h : defeqFastP prim fuel final limit d pi a b = .ok true) :
    Rules.DefEq env d a b :=
  (coreFast_soundP hag hSC hprim fuel).defeq d pi a b h

/-- Soundness of `isDefEqFastP` into `Rules.DefEq`. -/
theorem isDefEqFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {a b : Expr md}
    (h : isDefEqFastP prim fuel final limit d a b = .ok true) :
    Rules.DefEq env d a b :=
  defeqFast_soundP hag hSC hprim h

private structure InferFastSound (prim : PrimEnable) (final : FinalTrie md) (limit : Nat) (env : Env md)
    (fuel : Nat) : Prop where
  infer : ∀ d e t, inferFastP prim fuel final limit d e = .ok t → Infer env .full d e t
  inferAppSpine : ∀ d f tySpine subsRev args out,
    allBVarClosedFO subsRev = true →
    Infer env .full d f (tySpine.instantiateList subsRev 0) →
    inferAppSpineFastP prim fuel final limit d tySpine subsRev args = .ok out →
    Infer env .full d (Expr.mkAppN f args) out
  inferForallTele : ∀ d e fvsRev u,
    allBVarClosedFO fvsRev = true →
    inferForallTeleFastP prim fuel final limit d e fvsRev = .ok u →
    ∃ sb, Infer env .full d (e.instantiateList fvsRev 0) sb ∧ Red env d sb (.sort u)
  inferLamTele : ∀ baseDepth k e fvsRev res,
    fvsRev.length = k →
    IsFvarChain baseDepth fvsRev →
    e.fvarRange ≤ baseDepth →
    e.bvarBound ≤ k →
    inferLamTeleFastP prim fuel final limit baseDepth k e fvsRev = .ok res →
    ∃ rawTy, Infer env .full (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
      res = rawTy.abstractRange baseDepth k 0

private theorem step_inferFull {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    (ih : InferFastSound prim final limit env fuel) :
    ∀ d e t, inferFastP prim (fuel + 1) final limit d e = .ok t → Infer env .full d e t := by
  intro d e t h
  unfold inferFastP at h
  simp only [natBeq_eq_beq, hasFvarFO_eq, bvarBoundFO_eq, fvarBoundFO_eq,
    exprMetaFO_bvarBound, exprMetaFO_fvarBound, clampDepthWithFO_fvarRange,
    exprInstLevelParamsFO_eq, pwEqFO_eq, keyEqFO_eq, instantiate1FO_eq, abstract1FO_eq,
    collectAppSpineAcc_nil_fn, collectAppSpineAcc_nil_args,
    collectAppSpineAcc_singleton_fn, collectAppSpineAcc_singleton_args] at h
  have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
      (hk : (if Nat.blt (clampDepthFO d e₀) d then
        match inferFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
        | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
        | .error _ => .error ()
      else kCont) = .ok t)
      (hfall : kCont = .ok t → Infer env .full d e₀ t) : Infer env .full d e₀ t := by
    by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
    · rw [if_pos hreb] at hk
      obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
      cases h0 : inferFastP prim fuel final limit (clampDepthFO d e₀) e₀ with
      | error _ => simp only [h0] at hk; exact nomatch hk
      | ok r0 =>
        simp only [h0] at hk
        by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
        · rw [if_pos hrz] at hk
          obtain rfl := SilentM.ok.inj hk
          exact infer_lift_open hSC (Nat.le_of_lt hlt) heD
            (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih.infer _ e₀ r0 h0)
        · rw [if_neg hrz] at hk; exact nomatch hk
    · rw [if_neg hreb] at hk
      exact hfall hk
  cases e with
  | sort u => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .sort
  | fvar idx ty =>
    dsimp only at h
    by_cases hlt : idx < d
    · rw [if_pos hlt] at h; obtain rfl := SilentM.ok.inj h; exact .fvar hlt
    · rw [if_neg hlt] at h; exact nomatch h
  | const n us =>
    dsimp only at h
    rw [hag n] at h
    cases hf : env.find? n with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      by_cases htw : ci.isTowerEntry = true
      · rw [if_pos htw] at h; exact nomatch h
      rw [if_neg htw] at h
      have htwF : ci.isTowerEntry = false := by
        cases h1 : ci.isTowerEntry with
        | false => rfl
        | true => exact absurd h1 htw
      by_cases hlen : (us.length == ci.toConstantVal.levelParams.length) = true
      · rw [if_pos hlen] at h; obtain rfl := SilentM.ok.inj h
        exact .const hf htwF (eq_of_beq hlen)
      · rw [if_neg hlen] at h; exact nomatch h
  | lit l =>
    cases l with
    | natVal n =>
      dsimp only at h
      rw [natLitSupportedIdx_eq hag] at h
      by_cases hs : natLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h; exact .natLit hs
      · rw [if_neg hs] at h; exact nomatch h
    | strVal s =>
      dsimp only at h
      rw [strLitSupportedIdx_eq hag] at h
      by_cases hs : strLitSupported env = true
      · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h; exact .strLit hs
      · rw [if_neg hs] at h; exact nomatch h
  | forallE ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .forallE ty body mb) h fun h => ?_
    cases hty : inferFastP prim fuel final limit d ty with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          cases hb : inferForallTeleFastP prim fuel final limit (d + 1) body [.fvar d ty] with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok v =>
            simp only [hb] at h
            by_cases hpw : (Level.zeronessOf v == mb.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferForallTele (d + 1) body [.fvar d ty] v rfl hb
              rw [Expr.instantiateList_cons, Expr.instantiateList_nil] at hsb
              exact .forallE (ih.infer d ty sty hty) (whnfFast_soundP hag hSC hprim hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | lam ty body mb =>
    dsimp only at h
    refine hrebStep (e₀ := .lam ty body mb) h fun h => ?_
    by_cases htele : ((Expr.lam ty body mb).bvarBound == 0 &&
        Nat.ble (Expr.lam ty body mb).fvarRange d) = true
    · rw [if_pos htele] at h
      obtain ⟨hbbB, hfvB⟩ := Bool.and_eq_true _ _ |>.mp htele
      have hbb : (Expr.lam ty body mb).bvarBound ≤ 0 := Nat.le_of_eq (eq_of_beq hbbB)
      have hfv : (Expr.lam ty body mb).fvarRange ≤ d := Nat.le_of_ble_eq_true hfvB
      obtain ⟨rawTy, hinf, ht⟩ := ih.inferLamTele d 0 (.lam ty body mb) [] t rfl trivial hfv hbb h
      rw [Expr.instantiateList_nil] at hinf
      rw [abstractRange_zero] at ht
      subst ht
      exact hinf
    · rw [if_neg htele] at h
      cases hty : inferFastP prim fuel final limit d ty with
      | error _ => simp only [hty] at h; exact nomatch h
      | ok sty =>
        simp only [hty] at h
        cases hwty : whnfFastP prim fuel final limit d sty with
        | error _ => simp only [hwty] at h; exact nomatch h
        | ok wty =>
          simp only [hwty] at h
          cases hsu : exprAsSort? wty with
          | none => simp only [hsu] at h; exact nomatch h
          | some u =>
            simp only [hsu] at h
            have hw := exprAsSort?_eq_some hsu; subst hw
            cases hb : inferFastP prim fuel final limit (d + 1) (body.instantiate1 (.fvar d ty) 0) with
            | error _ => simp only [hb] at h; exact nomatch h
            | ok bt =>
              simp only [hb] at h
              cases hlpw : body.lamPw with
              | some pwI =>
                simp only [hlpw] at h
                by_cases hpw : (mb.pw == pwI) = true
                · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                  exact .lam (btt := .bvar 0) (v := .zero)
                    (fun _ => ih.infer d ty sty hty)
                    (fun _ => whnfFast_soundP hag hSC hprim hwty)
                    (ih.infer (d + 1) _ bt hb)
                    (fun pw' h' => by simp only [hlpw] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
                    (fun h' => by simp only [hlpw] at h'; exact nomatch h')
                    (fun h' => by simp only [hlpw] at h'; exact nomatch h')
                    (fun h' => by simp only [hlpw] at h'; exact nomatch h')
                · rw [if_neg hpw] at h; exact nomatch h
              | none =>
                simp only [hlpw] at h
                cases hbtt : inferIOFastP prim fuel final limit (d + 1) bt with
                | error _ => simp only [hbtt] at h; exact nomatch h
                | ok btt =>
                  simp only [hbtt] at h
                  cases hwb : whnfFastP prim fuel final limit (d + 1) btt with
                  | error _ => simp only [hwb] at h; exact nomatch h
                  | ok wb =>
                    simp only [hwb] at h
                    cases hsv : exprAsSort? wb with
                    | none => simp only [hsv] at h; exact nomatch h
                    | some vb =>
                      simp only [hsv] at h
                      have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                      by_cases hpw : (Level.zeronessOf vb == mb.pw) = true
                      · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
                        exact .lam
                          (fun _ => ih.infer d ty sty hty)
                          (fun _ => whnfFast_soundP hag hSC hprim hwty)
                          (ih.infer (d + 1) _ bt hb)
                          (fun _ h' => by simp only [hlpw] at h'; exact nomatch h')
                          (fun _ => inferIOFast_soundP hag hSC hprim hbtt)
                          (fun _ => whnfFast_soundP hag hSC hprim hwb)
                          (fun _ => eq_of_beq hpw)
                      · rw [if_neg hpw] at h; exact nomatch h
  | app f a =>
    dsimp only at h
    refine hrebStep (e₀ := .app f a) h fun h => ?_
    cases hf : inferFastP prim fuel final limit d (Expr.app f a).getAppFn with
    | error _ => simp only [hf] at h; exact nomatch h
    | ok tf =>
      simp only [hf] at h
      have htf : Infer env .full d (Expr.app f a).getAppFn (tf.instantiateList [] 0) := by
        rw [Expr.instantiateList_nil]; exact ih.infer d _ tf hf
      have hres := ih.inferAppSpine d (Expr.app f a).getAppFn tf [] (Expr.app f a).getAppArgs t rfl htf h
      rwa [Expr.mkAppN_getApp'] at hres
  | proj sn i pe =>
    dsimp only at h
    refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
    cases hpe : inferFastP prim fuel final limit d pe with
    | error _ => simp only [hpe] at h; exact nomatch h
    | ok tpe =>
      simp only [hpe] at h
      cases hw : whnfFastP prim fuel final limit d tpe with
      | error _ => simp only [hw] at h; exact nomatch h
      | ok te =>
        simp only [hw] at h
        cases hhd : exprAsConst? te.getAppFn with
        | none => simp only [hhd] at h; exact nomatch h
        | some hd =>
          simp only [hhd] at h
          have hfn := exprAsConst?_eq_some hhd
          rw [hag.findProj?_eq] at h
          cases hfp : env.findProj? hd.name i with
          | none => simp only [hfp] at h; exact nomatch h
          | some entry =>
            simp only [hfp] at h
            by_cases hcond : (hd.name == sn && te.getAppArgs.length == entry.numParams &&
                hd.levels.length == entry.levelParams.length &&
                entry.fireOkPure fuel hd.levels) = true
            · rw [if_pos hcond] at h
              have hres := projEntryTypeAtClosedFO?_eq_some (liftOptSilent_ok h)
              subst hres
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨hname, hlen⟩, husl⟩, hfire⟩ := hcond
              rw [hname] at hfn hfp
              exact .proj (ih.infer d pe tpe hpe) (whnfFast_soundP hag hSC hprim hw)
                hfn hfp hlen husl (fireOkPure_sem hfire)
            · rw [if_neg hcond] at h; exact nomatch h
  | letE _ _ _ _ | bvar _ => exact nomatch h

private theorem step_inferAppSpine {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    (ih : InferFastSound prim final limit env fuel) :
    ∀ d f tySpine subsRev args out,
      allBVarClosedFO subsRev = true →
      Infer env .full d f (tySpine.instantiateList subsRev 0) →
      inferAppSpineFastP prim (fuel + 1) final limit d tySpine subsRev args = .ok out →
      Infer env .full d (Expr.mkAppN f args) out := by
  intro d f tySpine subsRev args out hsubs hf h
  unfold inferAppSpineFastP at h
  cases args with
  | nil =>
    dsimp only [Expr.mkAppN] at h ⊢
    rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
    obtain rfl := SilentM.ok.inj h
    exact hf
  | cons arg rest =>
    dsimp only [Expr.mkAppN] at h ⊢
    by_cases hbb : Nat.beq (bvarBoundFO arg) 0 = true
    · rw [if_pos hbb] at h
      have hsubs' : allBVarClosedFO (arg :: subsRev) = true := by
        simp only [allBVarClosedFO, hbb, hsubs, Bool.and_self]
      cases hp : exprAsForall? tySpine with
      | some p =>
        simp only [hp] at h
        have hty := exprAsForall?_eq_some hp; subst hty
        rw [Expr.instantiateList] at hf
        cases hta : inferFastP prim fuel final limit d arg with
        | error _ => simp only [hta] at h; exact nomatch h
        | ok ta =>
          simp only [hta] at h
          rw [instantiateListClosedFO_eq p.ty subsRev hsubs 0] at h
          cases hde : defeqFastP prim fuel final limit d true ta (p.ty.instantiateList subsRev 0) with
          | error _ => simp only [hde] at h; exact nomatch h
          | ok okd =>
            simp only [hde] at h
            cases okd with
            | false => exact nomatch h
            | true =>
              have hfa : Infer env .full d (.app f arg)
                  ((p.body.instantiateList subsRev 1).instantiate1 arg 0) :=
                .app hf .refl (ih.infer d arg ta hta) (defeqFast_soundP hag hSC hprim hde)
              rw [← Expr.instantiateList_cons subsRev p.body arg 0] at hfa
              exact ih.inferAppSpine d (.app f arg) p.body (arg :: subsRev) rest out hsubs' hfa h
      | none =>
        simp only [hp] at h
        rw [instantiateListClosedFO_eq tySpine subsRev hsubs 0] at h
        cases hwf : whnfFastP prim fuel final limit d (tySpine.instantiateList subsRev 0) with
        | error _ => simp only [hwf] at h; exact nomatch h
        | ok wf =>
          simp only [hwf] at h
          cases hp2 : exprAsForall? wf with
          | none => simp only [hp2] at h; exact nomatch h
          | some p =>
            simp only [hp2] at h
            have hwfF := exprAsForall?_eq_some hp2; subst hwfF
            have hsubs1 : allBVarClosedFO [arg] = true := by
              simp only [allBVarClosedFO, hbb, Bool.and_true]
            cases hta : inferFastP prim fuel final limit d arg with
            | error _ => simp only [hta] at h; exact nomatch h
            | ok ta =>
              simp only [hta] at h
              cases hde : defeqFastP prim fuel final limit d true ta p.ty with
              | error _ => simp only [hde] at h; exact nomatch h
              | ok okd =>
                simp only [hde] at h
                cases okd with
                | false => exact nomatch h
                | true =>
                  have hfa : Infer env .full d (.app f arg) (p.body.instantiate1 arg 0) :=
                    .app hf (whnfFast_soundP hag hSC hprim hwf) (ih.infer d arg ta hta)
                      (defeqFast_soundP hag hSC hprim hde)
                  have hfa' : Infer env .full d (.app f arg) (p.body.instantiateList [arg] 0) := by
                    rwa [Expr.instantiateList_cons, Expr.instantiateList_nil]
                  exact ih.inferAppSpine d (.app f arg) p.body [arg] rest out hsubs1 hfa' h
    · rw [if_neg hbb] at h; exact nomatch h

private theorem step_inferForallTele {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    (ih : InferFastSound prim final limit env fuel) :
    ∀ d e fvsRev u,
      allBVarClosedFO fvsRev = true →
      inferForallTeleFastP prim (fuel + 1) final limit d e fvsRev = .ok u →
      ∃ sb, Infer env .full d (e.instantiateList fvsRev 0) sb ∧ Red env d sb (.sort u) := by
  intro d e fvsRev u hsubs h
  unfold inferForallTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hp : exprAsForall? e with
  | some p =>
    simp only [hp] at h
    have he := exprAsForall?_eq_some hp; subst he
    rw [instantiateListClosedFO_eq p.ty fvsRev hsubs 0] at h
    cases hty : inferFastP prim fuel final limit d (p.ty.instantiateList fvsRev 0) with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit d sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u₀ =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          have hsubs' : allBVarClosedFO (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) = true := by
            simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and, hsubs]
          cases hrec : inferForallTeleFastP prim fuel final limit (d + 1) p.body
              (.fvar d (p.ty.instantiateList fvsRev 0) :: fvsRev) with
          | error _ => simp only [hrec] at h; exact nomatch h
          | ok v =>
            simp only [hrec] at h
            by_cases hpw : (Level.zeronessOf v == p.bmeta.pw) = true
            · rw [if_pos hpw] at h; obtain rfl := SilentM.ok.inj h
              obtain ⟨sb, hsb, hred⟩ := ih.inferForallTele (d + 1) p.body _ v hsubs' hrec
              rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hsb
              refine ⟨.sort (.imax u₀ v), ?_, .refl⟩
              rw [Expr.instantiateList]
              exact .forallE (ih.infer d _ sty hty) (whnfFast_soundP hag hSC hprim hwty)
                hsb hred (eq_of_beq hpw)
            · rw [if_neg hpw] at h; exact nomatch h
  | none =>
    simp only [hp] at h
    rw [instantiateListClosedFO_eq e fvsRev hsubs 0] at h
    cases hsb : inferFastP prim fuel final limit d (e.instantiateList fvsRev 0) with
    | error _ => simp only [hsb] at h; exact nomatch h
    | ok sb =>
      simp only [hsb] at h
      cases hwb : whnfFastP prim fuel final limit d sb with
      | error _ => simp only [hwb] at h; exact nomatch h
      | ok wb =>
        simp only [hwb] at h
        cases hsv : exprAsSort? wb with
        | none => simp only [hsv] at h; exact nomatch h
        | some v =>
          simp only [hsv] at h
          have hwbS := exprAsSort?_eq_some hsv; subst hwbS
          obtain rfl := SilentM.ok.inj h
          exact ⟨sb, ih.infer d _ sb hsb, whnfFast_soundP hag hSC hprim hwb⟩

private theorem step_inferLamTele {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md} {fuel : Nat}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    (ih : InferFastSound prim final limit env fuel) :
    ∀ baseDepth k e fvsRev res,
      fvsRev.length = k →
      IsFvarChain baseDepth fvsRev →
      e.fvarRange ≤ baseDepth →
      e.bvarBound ≤ k →
      inferLamTeleFastP prim (fuel + 1) final limit baseDepth k e fvsRev = .ok res →
      ∃ rawTy, Infer env .full (baseDepth + k) (e.instantiateList fvsRev 0) rawTy ∧
        res = rawTy.abstractRange baseDepth k 0 := by
  intro baseDepth k e fvsRev res hlen hchain hfv hbb h
  unfold inferLamTeleFastP at h
  simp only [pwEqFO_eq] at h
  cases hlam : exprAsLam? e with
  | none => simp only [hlam] at h; exact nomatch h
  | some p =>
    simp only [hlam] at h
    have he := exprAsLam?_eq_some hlam; subst he
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [instantiateListClosedFO_eq p.ty fvsRev hchain.allBVarClosed 0] at h
    cases hty : inferFastP prim fuel final limit (baseDepth + k) (p.ty.instantiateList fvsRev 0) with
    | error _ => simp only [hty] at h; exact nomatch h
    | ok sty =>
      simp only [hty] at h
      cases hwty : whnfFastP prim fuel final limit (baseDepth + k) sty with
      | error _ => simp only [hwty] at h; exact nomatch h
      | ok wty =>
        simp only [hwty] at h
        cases hsu : exprAsSort? wty with
        | none => simp only [hsu] at h; exact nomatch h
        | some u =>
          simp only [hsu] at h
          have hw := exprAsSort?_eq_some hsu; subst hw
          have hlen' : (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev).length = k + 1 := by
            simp [hlen]
          have hchain' : IsFvarChain baseDepth
              (Expr.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) :=
            ⟨⟨_, by rw [hlen]⟩, hchain⟩
          have hdom : (p.ty.instantiateList fvsRev 0).abstractRange baseDepth k 0 = p.ty := by
            rw [← hlen]
            exact abstractRange_instantiateList_fvarChain hchain p.ty 0 hfv.1 (by omega)
          cases hlpw : p.body.lamPw with
          | some pwI =>
            simp only [hlpw] at h
            have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = some pwI :=
              (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
            by_cases hpw : (p.bmeta.pw == pwI) = true
            · rw [if_pos hpw] at h
              cases hrec : inferLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body
                  (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) with
              | error _ => simp only [hrec] at h; exact nomatch h
              | ok resBody =>
                simp only [hrec] at h
                obtain rfl := SilentM.ok.inj h
                obtain ⟨bt, hbt, hresBody⟩ :=
                  ih.inferLamTele baseDepth (k + 1) p.body _ resBody hlen' hchain' hfv.2 (by omega) hrec
                rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                  (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                · rw [Expr.instantiateList]
                  exact .lam (btt := .bvar 0) (v := .zero)
                    (fun _ => ih.infer (baseDepth + k) _ sty hty)
                    (fun _ => whnfFast_soundP hag hSC hprim hwty) hbt
                    (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact eq_of_beq hpw)
                    (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                    (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                    (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0,
                    ← hresBody]
            · rw [if_neg hpw] at h; exact nomatch h
          | none =>
            simp only [hlpw] at h
            have hlpw' : (p.body.instantiateList fvsRev 1).lamPw = none :=
              (lamPw_instantiateList_fvarChain hchain p.body 1).trans hlpw
            rw [instantiateListClosedFO_eq p.body _ hchain'.allBVarClosed 0] at h
            cases hbt0 : inferFastP prim fuel final limit (baseDepth + k + 1)
                (p.body.instantiateList (.fvar (baseDepth + k) (p.ty.instantiateList fvsRev 0) :: fvsRev) 0) with
            | error _ => simp only [hbt0] at h; exact nomatch h
            | ok bt =>
              simp only [hbt0] at h
              cases hbtt : inferIOFastP prim fuel final limit (baseDepth + k + 1) bt with
              | error _ => simp only [hbtt] at h; exact nomatch h
              | ok btt =>
                simp only [hbtt] at h
                cases hwb : whnfFastP prim fuel final limit (baseDepth + k + 1) btt with
                | error _ => simp only [hwb] at h; exact nomatch h
                | ok wb =>
                  simp only [hwb] at h
                  cases hsv : exprAsSort? wb with
                  | none => simp only [hsv] at h; exact nomatch h
                  | some vb =>
                    simp only [hsv] at h
                    have hwbS := exprAsSort?_eq_some hsv; subst hwbS
                    by_cases hpw : (Level.zeronessOf vb == p.bmeta.pw) = true
                    · rw [if_pos hpw, abstractRangeFO_eq] at h
                      obtain rfl := SilentM.ok.inj h
                      have hbt := ih.infer (baseDepth + k + 1) _ bt hbt0
                      rw [Expr.instantiateList_cons fvsRev p.body _ 0] at hbt
                      refine ⟨.forallE (p.ty.instantiateList fvsRev 0)
                        (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                      · rw [Expr.instantiateList]
                        exact .lam
                          (fun _ => ih.infer (baseDepth + k) _ sty hty)
                          (fun _ => whnfFast_soundP hag hSC hprim hwty) hbt
                          (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                          (fun _ => inferIOFast_soundP hag hSC hprim hbtt)
                          (fun _ => whnfFast_soundP hag hSC hprim hwb)
                          (fun _ => eq_of_beq hpw)
                      · simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0]
                    · rw [if_neg hpw] at h; exact nomatch h

private theorem inferFast_sound_allP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env) :
    ∀ fuel : Nat, InferFastSound prim final limit env fuel
  | 0 =>
    { infer := fun _ _ _ h => by unfold inferFastP at h; exact nomatch h
      inferAppSpine := fun _ _ _ _ _ _ _ _ h => by unfold inferAppSpineFastP at h; exact nomatch h
      inferForallTele := fun _ _ _ _ _ h => by unfold inferForallTeleFastP at h; exact nomatch h
      inferLamTele := fun _ _ _ _ _ _ _ _ _ h => by unfold inferLamTeleFastP at h; exact nomatch h }
  | fuel + 1 =>
    let ih := inferFast_sound_allP hag hSC hprim fuel
    { infer := step_inferFull hag hSC hprim ih
      inferAppSpine := step_inferAppSpine hag hSC hprim ih
      inferForallTele := step_inferForallTele hag hSC hprim ih
      inferLamTele := step_inferLamTele hag hSC hprim ih }

/-- Soundness of standalone `inferFast` into `Rules.Infer env .full`. -/
theorem inferFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) (hprim : PrimEnableValid prim env)
    {fuel d : Nat} {e t : Expr md}
    (h : inferFastP prim fuel final limit d e = .ok t) :
    Rules.Infer env .full d e t :=
  (inferFast_sound_allP hag hSC hprim fuel).infer d e t h

/-- Soundness of standalone `annotateFast` into `Rules.Annot` (for any `preAnnotated : Bool`). -/
theorem annotateFast_soundP {prim : PrimEnable} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (_hag : EnvAgree final limit env) (_hSC : StoreClosed env)
    {fuel : Nat} {pre : Bool} {d : Nat} {e e' : Expr md}
    (h : annotateFastP prim fuel final limit pre d e = .ok e') :
    Rules.Annot d e e' := by
  induction fuel generalizing d e e' with
  | zero => unfold annotateFastP at h; exact nomatch h
  | succ fuel ih =>
    unfold annotateFastP at h
    simp only [natBeq_eq_beq, hasFvarFO_eq, bvarBoundFO_eq, fvarBoundFO_eq,
      exprMetaFO_bvarBound, exprMetaFO_fvarBound, clampDepthWithFO_fvarRange, keyEqFO_eq,
      instantiate1FO_eq, abstract1FO_eq, collectAppSpineAcc_nil_fn,
      collectAppSpineAcc_nil_args] at h
    have hskipStep {e₀ : Expr md} {k : SilentM md (Expr md)}
        (hk : (if pre && !hasLetProjFO e₀ && (e₀.bvarBound == 0) &&
            Nat.ble e₀.fvarRange d then .ok e₀ else k) = .ok e')
        (hfall : k = .ok e' → Rules.Annot d e₀ e') : Rules.Annot d e₀ e' := by
      by_cases hsk : (pre && !hasLetProjFO e₀ && (e₀.bvarBound == 0) &&
          Nat.ble e₀.fvarRange d) = true
      · rw [if_pos hsk] at hk
        obtain rfl := SilentM.ok.inj hk
        simp only [Bool.and_eq_true, beq_iff_eq] at hsk
        exact annot_self_of_noLetProj (not_eq_true_imp_false hsk.1.1.2) hsk.1.2
          (Nat.le_of_ble_eq_true hsk.2)
      · rw [if_neg hsk] at hk
        exact hfall hk
    have hrebStep {e₀ : Expr md} {kCont : SilentM md (Expr md)}
        (hk : (if Nat.blt (clampDepthFO d e₀) d then
          match annotateFastP prim fuel final limit pre (clampDepthFO d e₀) e₀ with
          | .ok r => if fvarBoundDeepLeFO (clampDepthFO d e₀) r then .ok r else .error ()
          | .error _ => .error ()
        else kCont) = .ok e')
        (hfall : kCont = .ok e' → Rules.Annot d e₀ e') : Rules.Annot d e₀ e' := by
      by_cases hreb : Nat.blt (clampDepthFO d e₀) d = true
      · rw [if_pos hreb] at hk
        obtain ⟨hlt, heD⟩ := clampDepthFO_lt hreb
        cases h0 : annotateFastP prim fuel final limit pre (clampDepthFO d e₀) e₀ with
        | error _ => simp only [h0] at hk; exact nomatch hk
        | ok r0 =>
          simp only [h0] at hk
          by_cases hrz : fvarBoundDeepLeFO (clampDepthFO d e₀) r0 = true
          · rw [if_pos hrz] at hk
            obtain rfl := SilentM.ok.inj hk
            exact annot_lift_open_eq (Nat.le_of_lt hlt) heD
              (fvarsLtDeep_of_fvarBoundDeepLeFO hrz) (ih h0)
          · rw [if_neg hrz] at hk; exact nomatch hk
      · rw [if_neg hreb] at hk
        exact hfall hk
    cases e with
    | bvar _ => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .bvar
    | fvar idx ty =>
      dsimp only at h
      by_cases hlt : idx < d
      · rw [if_pos hlt] at h; obtain rfl := SilentM.ok.inj h; exact .fvar hlt
      · rw [if_neg hlt] at h; exact nomatch h
    | sort _ => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .sort
    | const _ _ => dsimp only at h; obtain rfl := SilentM.ok.inj h; exact .const
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h
        by_cases hs : natLitSupportedIdx final limit = true
        · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h; exact .lit
        · rw [if_neg hs] at h; exact nomatch h
      | strVal _ =>
        dsimp only at h
        by_cases hs : strLitSupportedIdx final limit = true
        · rw [if_pos hs] at h; obtain rfl := SilentM.ok.inj h; exact .lit
        · rw [if_neg hs] at h; exact nomatch h
    | app f a =>
      dsimp only at h
      refine hskipStep (e₀ := .app f a) h fun h => ?_
      refine hrebStep (e₀ := .app f a) h fun h => ?_
      cases hf : annotateFastP prim fuel final limit pre d f with
      | error _ => simp only [hf] at h; exact nomatch h
      | ok f' =>
        simp only [hf] at h
        cases ha : annotateFastP prim fuel final limit pre d a with
        | error _ => simp only [ha] at h; exact nomatch h
        | ok a' =>
          simp only [ha] at h; obtain rfl := SilentM.ok.inj h
          exact .app (ih hf) (ih ha)
    | forallE ty body mb =>
      dsimp only at h
      refine hskipStep (e₀ := .forallE ty body mb) h fun h => ?_
      refine hrebStep (e₀ := .forallE ty body mb) h fun h => ?_
      cases hty : annotateFastP prim fuel final limit pre d ty with
      | error _ => simp only [hty] at h; exact nomatch h
      | ok ty' =>
        simp only [hty] at h
        cases hb : annotateFastP prim fuel final limit pre (d + 1) (body.instantiate1 (.fvar d ty') 0) with
        | error _ => simp only [hb] at h; exact nomatch h
        | ok body' =>
          simp only [hb] at h
          by_cases hpre : (pre || pwWritten mb.pw) = true
          · rw [if_pos hpre] at h
            obtain rfl := SilentM.ok.inj h
            exact .forallE (ih hty) (ih hb)
          · rw [if_neg hpre] at h
            cases hts : typeSortPWIdx final limit body' with
            | some _ =>
              simp only [hts] at h
              obtain rfl := SilentM.ok.inj h
              exact .forallE (ih hty) (ih hb)
            | none =>
              simp only [hts] at h
              cases hinf : inferIOFastP prim fuel final limit (d + 1) body' with
              | error _ => simp only [hinf] at h; exact nomatch h
              | ok sb =>
                simp only [hinf] at h
                cases hwb : whnfFastP prim fuel final limit (d + 1) sb with
                | error _ => simp only [hwb] at h; exact nomatch h
                | ok wb =>
                  simp only [hwb] at h
                  cases hsv : exprAsSort? wb with
                  | none => simp only [hsv] at h; exact nomatch h
                  | some _ =>
                    simp only [hsv] at h
                    obtain rfl := SilentM.ok.inj h
                    exact .forallE (ih hty) (ih hb)
    | lam ty body mb =>
      dsimp only at h
      refine hskipStep (e₀ := .lam ty body mb) h fun h => ?_
      refine hrebStep (e₀ := .lam ty body mb) h fun h => ?_
      cases hty : annotateFastP prim fuel final limit pre d ty with
      | error _ => simp only [hty] at h; exact nomatch h
      | ok ty' =>
        simp only [hty] at h
        cases hb : annotateFastP prim fuel final limit pre (d + 1) (body.instantiate1 (.fvar d ty') 0) with
        | error _ => simp only [hb] at h; exact nomatch h
        | ok body' =>
          simp only [hb] at h
          by_cases hpre : (pre || pwWritten mb.pw) = true
          · rw [if_pos hpre] at h
            obtain rfl := SilentM.ok.inj h
            exact .lam (ih hty) (ih hb)
          · rw [if_neg hpre] at h
            cases hts : proofPWIdx final limit body' with
            | some _ =>
              simp only [hts] at h
              obtain rfl := SilentM.ok.inj h
              exact .lam (ih hty) (ih hb)
            | none =>
              simp only [hts] at h
              cases hinf : inferIOFastP prim fuel final limit (d + 1) body' with
              | error _ => simp only [hinf] at h; exact nomatch h
              | ok bt =>
                simp only [hinf] at h
                cases hinf2 : inferIOFastP prim fuel final limit (d + 1) bt with
                | error _ => simp only [hinf2] at h; exact nomatch h
                | ok btt =>
                  simp only [hinf2] at h
                  cases hwb : whnfFastP prim fuel final limit (d + 1) btt with
                  | error _ => simp only [hwb] at h; exact nomatch h
                  | ok wb =>
                    simp only [hwb] at h
                    cases hsv : exprAsSort? wb with
                    | none => simp only [hsv] at h; exact nomatch h
                    | some _ =>
                      simp only [hsv] at h
                      obtain rfl := SilentM.ok.inj h
                      exact .lam (ih hty) (ih hb)
    | letE ty v b lm =>
      dsimp only at h
      refine hrebStep (e₀ := .letE ty v b lm) h fun h => ?_
      cases hty : annotateFastP prim fuel final limit pre d ty with
      | error _ => simp only [hty] at h; exact nomatch h
      | ok ty' =>
        simp only [hty] at h
        cases hity : inferFastP prim fuel final limit d ty' with
        | error _ => simp only [hity] at h; exact nomatch h
        | ok sty =>
          simp only [hity] at h
          cases hsort : whnfFastP prim fuel final limit d sty with
          | error _ => simp only [hsort] at h; exact nomatch h
          | ok w =>
            simp only [hsort] at h
            cases hs : exprAsSort? w with
            | none => simp only [hs] at h; exact nomatch h
            | some _ =>
              simp only [hs] at h
              cases hv : annotateFastP prim fuel final limit pre d v with
              | error _ => simp only [hv] at h; exact nomatch h
              | ok v' =>
                simp only [hv] at h
                cases hiv : inferFastP prim fuel final limit d v' with
                | error _ => simp only [hiv] at h; exact nomatch h
                | ok tv =>
                  simp only [hiv] at h
                  cases hde : defeqFastP prim fuel final limit d true tv ty' with
                  | error _ => simp only [hde] at h; exact nomatch h
                  | ok bde =>
                    simp only [hde] at h
                    cases bde with
                    | false => exact nomatch h
                    | true => exact .letE (ih h)
    | proj sn i pe =>
      dsimp only at h
      refine hrebStep (e₀ := .proj sn i pe) h fun h => ?_
      cases hpe : annotateFastP prim fuel final limit pre d pe with
      | error _ => simp only [hpe] at h; exact nomatch h
      | ok pe' =>
        simp only [hpe] at h
        cases hinf : inferIOFastP prim fuel final limit d pe' with
        | error _ => simp only [hinf] at h; exact nomatch h
        | ok tpe =>
          simp only [hinf] at h
          cases hw : whnfFastP prim fuel final limit d tpe with
          | error _ => simp only [hw] at h; exact nomatch h
          | ok te =>
            simp only [hw] at h
            cases hhd : exprAsConst? te.getAppFn with
            | none => simp only [hhd] at h; exact nomatch h
            | some hd =>
              simp only [hhd] at h
              cases hfp : indexedFindProj? final limit hd.name i with
              | none => simp only [hfp] at h; exact nomatch h
              | some entry =>
                simp only [hfp] at h
                by_cases hcond : (hd.name == sn && te.getAppArgs.length == entry.numParams) = true
                · rw [if_pos hcond] at h; obtain rfl := SilentM.ok.inj h
                  exact .proj (ih hpe)
                · rw [if_neg hcond] at h; exact nomatch h

/-! ## Unparameterized (`PrimEnable.none`) soundness aliases -/

theorem whnfCoreFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfCoreFast fuel final limit d e = .ok out) :
    Rules.Red env d e out :=
  whnfCoreFast_soundP hag hSC (PrimEnableValid.none env) h

theorem whnfFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfFast fuel final limit d e = .ok out) :
    Rules.Red env d e out :=
  whnfFast_soundP hag hSC (PrimEnableValid.none env) h

theorem ensureSortFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {e : Expr md} {u : Level}
    (h : ensureSortFast fuel final limit d e = .ok u) :
    Rules.Red env d e (.sort u) :=
  ensureSortFast_soundP hag hSC (PrimEnableValid.none env) h

theorem inferIOFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {e t : Expr md}
    (h : inferIOFast fuel final limit d e = .ok t) :
    Rules.Infer env .io d e t :=
  inferIOFast_soundP hag hSC (PrimEnableValid.none env) h

theorem defeqFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {pi : Bool} {a b : Expr md}
    (h : defeqFast fuel final limit d pi a b = .ok true) :
    Rules.DefEq env d a b :=
  defeqFast_soundP hag hSC (PrimEnableValid.none env) h

theorem isDefEqFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {a b : Expr md}
    (h : isDefEqFast fuel final limit d a b = .ok true) :
    Rules.DefEq env d a b :=
  isDefEqFast_soundP hag hSC (PrimEnableValid.none env) h

theorem inferFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel d : Nat} {e t : Expr md}
    (h : inferFast fuel final limit d e = .ok t) :
    Rules.Infer env .full d e t :=
  inferFast_soundP hag hSC (PrimEnableValid.none env) h

theorem annotateFast_sound {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel : Nat} {pre : Bool} {d : Nat} {e e' : Expr md}
    (h : annotateFast fuel final limit pre d e = .ok e') :
    Rules.Annot d e e' :=
  annotateFast_soundP hag hSC h

end Ix.Kernel
