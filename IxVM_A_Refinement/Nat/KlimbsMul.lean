import IxVM_A_Refinement.Nat.Klimbs
import IxVM_A_Refinement.Nat.WordMul
import IxVM_A_Refinement.Core.RomBound

/-! # `KernelKlimbs`: multiplication, division, gcd, powers, shifts; the division helpers

Step lemmas of the limb functions built on multiplication and division, and of `IxVMCompat`'s
long division (`ordinary_div_mod`, `divide_grow`). Each reads its callees' registered specs
from the induction hypothesis: `klimbs_div_mod`'s quotient and remainder are those of
`ordinary_div_mod`, normalized (the circuit's own check of the pair is not needed for the
claim). The multiplier's shift counter is bounded by the multiplicand's length, which the
ROM bounds (`RomBound.bounded_length_lt`). -/

namespace IxVM.Refinement.Core

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open NatAux

set_option linter.unusedVariables false

namespace NatAux

theorem pow_even {n m : Nat} (h : m % 2 = 0) : (n * n) ^ (m / 2) = n ^ m := by
  rw [← pow_two, ← pow_mul]
  congr 1
  omega

theorem pow_odd {n m : Nat} (h : m % 2 = 1) : n * (n * n) ^ (m / 2) = n ^ m := by
  rw [← pow_two, ← pow_mul, ← pow_succ']
  congr 1
  omega

theorem gcd_step (n m : Nat) : Nat.gcd m (n % m) = Nat.gcd n m := by
  rw [Nat.gcd_comm n m, Nat.gcd_rec m n, Nat.gcd_comm]

/-- **One step of doubling division**: from the quotient and remainder by `2m`, those by
`m`. -/
theorem div_mod_double {n m : Nat} (hm : 0 < m) :
    (n % (m + m) < m → n / m = n / (m + m) + n / (m + m) ∧ n % m = n % (m + m)) ∧
      (m ≤ n % (m + m) →
        n / m = n / (m + m) + n / (m + m) + 1 ∧ n % m = n % (m + m) - m) := by
  have hd := Nat.div_add_mod n (m + m)
  have hlt := Nat.mod_lt n (show 0 < m + m by omega)
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · refine (Nat.div_mod_unique hm).mpr ⟨?_, hr⟩
    nlinarith [hd]
  · refine (Nat.div_mod_unique hm).mpr ⟨?_, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, n % (m + m) = m + e := ⟨n % (m + m) - m, by omega⟩
    rw [he, show m + e - m = e by omega]
    rw [he] at hd
    nlinarith [hd]

theorem pow40 : (2 : Nat) ^ 40 = 1099511627776 := by norm_num

theorem pow39 : (2 : Nat) ^ 39 = 549755813888 := by norm_num

end NatAux

/-! ## Multiplication -/

/-- `klimbs_mul_nzb(a, b)`: `a * b` by direct Horner recursion on `a`, skipping zero limbs and
avoiding shifting or adding zero high parts. -/
theorem klimbs_mul_nzb_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_mul_nzb" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_mul_nzb c args h r h' calls := by
  rintro a b hargs good n m ⟨la, hla, rfl⟩ hb
  subst hargs
  match Obs.«KernelKlimbs::klimbs_mul_nzb».obs ev with
  | .Nil ld hr hh _ =>
    obtain rfl := lrep_nil_of_load hla ld
    rw [hr, hh]
    exact ⟨[], hla, by simp [limbsVal_nil]⟩
  | .Cons_n1_Nil x_a_limb x_rest v_hi m_hi _ _ _ ld ev_rec ev_z ld_hi hr hh hc =>
    subst hc
    obtain ⟨x, la0, rfl, hx, hla0⟩ := lrep_cons_of_load hla ld
    have hhi := ih.get (.nat .klimbs_mul_nzb) (by nat_lt_calls) ev_rec x_rest b rfl
      (good.sub fun z hz => by simp [hz]) (limbsVal la0) m ⟨la0, hla0, rfl⟩ hb
    obtain ⟨hz, rfl⟩ := is_zero_word hx ev_z
    have hx0 : x.toNat = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    obtain ⟨lhi, hlhi, hvhi⟩ := hhi
    obtain rfl := lrep_nil_of_load hlhi ld_hi
    rw [hr, hh]
    refine ⟨[], hlhi, ?_⟩
    rw [limbsVal_nil] at hvhi ⊢
    rw [limbsVal_cons, hx0, Nat.zero_add, Nat.mul_assoc, ← hvhi, Nat.mul_zero]
  | .Cons_n1_other x_a_limb x_rest v_hi m_hi _ _ _ _ ld ev_rec ev_z _ _ hr hh hc =>
    subst hc
    obtain ⟨x, la0, rfl, hx, hla0⟩ := lrep_cons_of_load hla ld
    have hhi := ih.get (.nat .klimbs_mul_nzb) (by nat_lt_calls) ev_rec x_rest b rfl
      (good.sub fun z hz => by simp [hz]) (limbsVal la0) m ⟨la0, hla0, rfl⟩ hb
    obtain ⟨hz, rfl⟩ := is_zero_word hx ev_z
    have hx0 : x.toNat = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    obtain ⟨lhi, hlhi, hvhi⟩ := hhi
    obtain ⟨w0, hw0, hr0⟩ := word_zero m_hi
    rw [hr, hh]
    refine ⟨w0 :: lhi, lrep_store_cons hr0 hlhi, ?_⟩
    rw [limbsVal_cons, limbsVal_cons, hw0, hx0, hvhi]
    ring
  | .Cons_n0_Nil x_a_limb x_rest v_hi m_hi _ _ _ v_prod m_prod _ ld ev_rec ev_z ev_single
      ld_hi hr hh hc =>
    subst hc
    obtain ⟨x, la0, rfl, hx, hla0⟩ := lrep_cons_of_load hla ld
    have hhi := ih.get (.nat .klimbs_mul_nzb) (by nat_lt_calls) ev_rec x_rest b rfl
      (good.sub fun z hz => by simp [hz]) (limbsVal la0) m ⟨la0, hla0, rfl⟩ hb
    have e1 := ObsFn.heap_extends ev_rec
    obtain ⟨-, rfl⟩ := is_zero_word hx ev_z
    obtain ⟨w0, hw0, hr0⟩ := word_zero m_hi
    have hprod := ih.get (.nat .klimbs_mul_single) (by nat_lt_calls) ev_single x_a_limb b _ rfl
      (good.sub fun z hz => by simp [hz]) x w0 m hx hr0 (repLimbs_mono e1 hb)
    have e2 := ObsFn.heap_extends ev_single
    obtain ⟨lhi, hlhi, hvhi⟩ := repLimbs_mono e2 hhi
    obtain rfl := lrep_nil_of_load hlhi ld_hi
    rw [limbsVal_nil] at hvhi
    rw [hr, hh]
    have heq : x.toNat * m + w0.toNat = limbsVal (x :: la0) * m := by
      rw [limbsVal_cons, hw0, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, ← hvhi, Nat.mul_zero,
        Nat.add_zero]
    rwa [heq] at hprod
  | .Cons_n0_other x_a_limb x_rest v_hi m_hi _ _ _ v_prod m_prod _ _ m_cons _ ld ev_rec ev_z
      ev_single _ _ hm_cons ev_add hc =>
    subst hc
    obtain ⟨x, la0, rfl, hx, hla0⟩ := lrep_cons_of_load hla ld
    have hhi := ih.get (.nat .klimbs_mul_nzb) (by nat_lt_calls) ev_rec x_rest b rfl
      (good.sub fun z hz => by simp [hz]) (limbsVal la0) m ⟨la0, hla0, rfl⟩ hb
    have e1 := ObsFn.heap_extends ev_rec
    obtain ⟨-, rfl⟩ := is_zero_word hx ev_z
    obtain ⟨w0, hw0, hr0⟩ := word_zero m_hi
    have hprod := ih.get (.nat .klimbs_mul_single) (by nat_lt_calls) ev_single x_a_limb b _ rfl
      (good.sub fun z hz => by simp [hz]) x w0 m hx hr0 (repLimbs_mono e1 hb)
    have e2 := ObsFn.heap_extends ev_single
    obtain ⟨lhi, hlhi, hvhi⟩ := repLimbs_mono e2 hhi
    obtain ⟨w0', hw0', hr0'⟩ := word_zero m_prod
    have ext_cons : Heap.Extends m_prod m_cons := hm_cons ▸ Heap.Extends.snoc _ _
    have hshifted : RepLimbs m_cons (B64 * (limbsVal la0 * m))
        (.ptr (.enum limbListEnum) m_prod.length) := by
      rw [hm_cons]
      exact ⟨w0' :: lhi, lrep_store_cons hr0' hlhi, by rw [limbsVal_cons, hw0', hvhi, Nat.zero_add]⟩
    have hadd := ih.get (.nat .klimbs_add) (by nat_lt_calls) ev_add v_prod _ rfl
      (good.sub fun z hz => by simp [hz]) _ _ (repLimbs_mono ext_cons hprod) hshifted
    have heq : (x.toNat * m + w0.toNat) + B64 * (limbsVal la0 * m) = limbsVal (x :: la0) * m := by
      rw [limbsVal_cons, hw0]
      ring
    rwa [heq] at hadd

/-- `klimbs_mul(a, b)`: `a * b`, stripping low zero limbs of `b` before delegating to
`klimbs_mul_nzb`. -/
theorem klimbs_mul_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_mul" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_mul c args h r h' calls := by
  rintro a b hargs good n m ha ⟨lb, hlb, rfl⟩
  subst hargs
  match Obs.«KernelKlimbs::klimbs_mul».obs ev with
  | .Nil ld hr hh _ =>
    obtain rfl := lrep_nil_of_load hlb ld
    rw [hr, hh]
    exact ⟨[], hlb, by simp [limbsVal_nil]⟩
  | .Cons_n1_Nil x_b_limb x_b_rest _ _ v_hi m_hi _ ld ev_z ev_rec ld_hi hr hh hc =>
    subst hc
    obtain ⟨y, lb0, rfl, hy, hlb0⟩ := lrep_cons_of_load hlb ld
    obtain ⟨hz, rfl⟩ := is_zero_word hy ev_z
    have hy0 : y.toNat = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    have hhi := ih.get (.nat .klimbs_mul) (by nat_lt_calls) ev_rec a x_b_rest rfl
      (good.sub fun z hz => by simp [hz]) n (limbsVal lb0) ha ⟨lb0, hlb0, rfl⟩
    obtain ⟨lhi, hlhi, hvhi⟩ := hhi
    obtain rfl := lrep_nil_of_load hlhi ld_hi
    rw [hr, hh]
    refine ⟨[], hlhi, ?_⟩
    rw [limbsVal_nil] at hvhi ⊢
    rw [limbsVal_cons, hy0, Nat.zero_add, Nat.mul_left_comm, ← hvhi, Nat.mul_zero]
  | .Cons_n1_other x_b_limb x_b_rest _ _ v_hi m_hi _ _ ld ev_z ev_rec _ _ hr hh hc =>
    subst hc
    obtain ⟨y, lb0, rfl, hy, hlb0⟩ := lrep_cons_of_load hlb ld
    obtain ⟨hz, rfl⟩ := is_zero_word hy ev_z
    have hy0 : y.toNat = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    have hhi := ih.get (.nat .klimbs_mul) (by nat_lt_calls) ev_rec a x_b_rest rfl
      (good.sub fun z hz => by simp [hz]) n (limbsVal lb0) ha ⟨lb0, hlb0, rfl⟩
    obtain ⟨lhi, hlhi, hvhi⟩ := hhi
    obtain ⟨w0, hw0, hr0⟩ := word_zero m_hi
    rw [hr, hh]
    refine ⟨w0 :: lhi, lrep_store_cons hr0 hlhi, ?_⟩
    rw [limbsVal_cons, limbsVal_cons, hw0, hy0, hvhi]
    ring
  | .Cons_n0 x_b_limb x_b_rest _ _ _ ld ev_z ev_nzb hc =>
    subst hc
    obtain ⟨y, lb0, rfl, hy, hlb0⟩ := lrep_cons_of_load hlb ld
    obtain ⟨-, rfl⟩ := is_zero_word hy ev_z
    exact ih.get (.nat .klimbs_mul_nzb) (by nat_lt_calls) ev_nzb a b rfl
      (good.sub fun z hz => by simp [hz]) n (limbsVal (y :: lb0)) ha ⟨y :: lb0, hlb, rfl⟩

/-! ## Division -/

/-- `klimbs_div_mod(a, b)`: `(a / b, a % b)`, both canonical. -/
theorem klimbs_div_mod_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_div_mod" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_div_mod c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  rcases Obs.«KernelKlimbs::klimbs_div_mod».obs ev with
    ⟨m2, cs12, x_q_hint, x_r_hint, v44, m45, cs55, v66, m67, cs77, v88, m89, cs99, v118, m119,
      cs129, v132, m134, cs142, v161, m162, cs172, v194, m197, cs205, m232, cs243, v269, m272,
      cs280, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, heq1, ev9, ev10, heq2, rfl, rfl, hc⟩ |
    ⟨m2, cs12, x_q_hint, x_r_hint, v44, m45, cs55, v66, m67, cs77, v88, m89, cs99, v118, m119,
      cs129, v132, m134, cs142, v161, m162, cs172, v194, m197, cs205, m232, cs243, v335, m338,
      cs346, v349, m352, cs360, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, heq1, ev9, ev10, ev11,
      heq2, rfl, rfl, hc⟩
  · subst hc
    obtain ⟨q, rr, hpair, hq, hrr⟩ := ih.get (.nat .ordinary_div_mod) (by nat_lt_calls) ev1 a b rfl
      (good.sub fun x hx => by simp [hx]) n m ha hb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hq' := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev2 _ rfl
      (good.sub fun x hx => by simp [hx]) _ hq
    have hr' := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev3 _ rfl
      (good.sub fun x hx => by simp [hx]) _ (repLimbs_mono (ObsFn.heap_extends ev2) hrr)
    have ext := (ObsFn.heap_extends ev4).trans ((ObsFn.heap_extends ev5).trans
      ((ObsFn.heap_extends ev6).trans ((ObsFn.heap_extends ev7).trans
        ((ObsFn.heap_extends ev8).trans ((ObsFn.heap_extends ev9).trans
          (ObsFn.heap_extends ev10))))))
    exact ⟨_, _, rfl, repLimbsC_mono ((ObsFn.heap_extends ev3).trans ext) hq',
      repLimbsC_mono ext hr'⟩
  · subst hc
    obtain ⟨q, rr, hpair, hq, hrr⟩ := ih.get (.nat .ordinary_div_mod) (by nat_lt_calls) ev1 a b rfl
      (good.sub fun x hx => by simp [hx]) n m ha hb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hq' := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev2 _ rfl
      (good.sub fun x hx => by simp [hx]) _ hq
    have hr' := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev3 _ rfl
      (good.sub fun x hx => by simp [hx]) _ (repLimbs_mono (ObsFn.heap_extends ev2) hrr)
    have ext := (ObsFn.heap_extends ev4).trans ((ObsFn.heap_extends ev5).trans
      ((ObsFn.heap_extends ev6).trans ((ObsFn.heap_extends ev7).trans
        ((ObsFn.heap_extends ev8).trans ((ObsFn.heap_extends ev9).trans
          ((ObsFn.heap_extends ev10).trans (ObsFn.heap_extends ev11)))))))
    exact ⟨_, _, rfl, repLimbsC_mono ((ObsFn.heap_extends ev3).trans ext) hq',
      repLimbsC_mono ext hr'⟩

/-- `klimbs_div(a, b)`: `a / b`, canonical. -/
theorem klimbs_div_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_div" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_div c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  obtain ⟨m2, cs13, x_q, w38, ev1, rfl, rfl, hc⟩ := Obs.«KernelKlimbs::klimbs_div».obs ev
  subst hc
  obtain ⟨q, rr, hpair, hq, -⟩ := ih.get (.nat .klimbs_div_mod) (by nat_lt_calls) ev1 a b rfl
    (good.sub fun x hx => by simp [hx]) n m ha hb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, -⟩ := hpair
  exact hq

/-- `klimbs_mod(a, b)`: `a % b`, canonical. -/
theorem klimbs_mod_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_mod" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_mod c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  obtain ⟨m2, cs13, w38, x_r, ev1, rfl, rfl, hc⟩ := Obs.«KernelKlimbs::klimbs_mod».obs ev
  subst hc
  obtain ⟨q, rr, hpair, -, hrr⟩ := ih.get (.nat .klimbs_div_mod) (by nat_lt_calls) ev1 a b rfl
    (good.sub fun x hx => by simp [hx]) n m ha hb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨-, rfl⟩ := hpair
  exact hrr

/-- `klimbs_gcd(a, b)`: `Nat.gcd a b`. -/
theorem klimbs_gcd_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_gcd" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_gcd c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  rcases Obs.«KernelKlimbs::klimbs_gcd».obs ev with
    ⟨m2, cs13, ev1, hr, hh, hc⟩ |
    ⟨m2, cs13, cs40, v44, m53, cs61, ev1, ev2, ev3, hc⟩
  · subst hc
    have hz := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev1 b rfl
      (good.sub fun x hx => by simp [hx]) m hb
    have hm0 : m = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    rw [hr, hh, hm0, Nat.gcd_zero_right]
    exact repLimbs_mono (ObsFn.heap_extends ev1) ha
  · subst hc
    have hz := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev1 b rfl
      (good.sub fun x hx => by simp [hx]) m hb
    have hm0 : m ≠ 0 := by
      intro h0
      rw [ite_eq_left h0] at hz
      exact field_one_ne_zero hz.symm
    have e1 := ObsFn.heap_extends ev1
    have hmod := ih.get (.nat .klimbs_mod) (by nat_lt_calls) ev2 a b rfl
      (good.sub fun x hx => by simp [hx]) n m (repLimbs_mono e1 ha) (repLimbs_mono e1 hb)
    have e2 := ObsFn.heap_extends ev2
    have hg := ih.get (.nat .klimbs_gcd) (by nat_lt_calls) ev3 b v44 rfl
      (good.sub fun x hx => by simp [hx]) m (n % m) (repLimbs_mono (e1.trans e2) hb)
      (RepLimbsC.toRepLimbs hmod)
    rwa [gcd_step] at hg

/-! ## Division by 2, powers and shifts -/

private theorem div2_var_eval {locals : Environment F Nat} {v : String} {val r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == v) = some (v, val))
    (d : ObsExpr W [] locals (.var v) h r h' cs) :
    r = val ∧ h' = h ∧ cs = [] := by
  obtain ⟨lf, rfl, rfl⟩ := d.var_inv
  rw [hl, Option.some.injEq, Prod.mk.injEq] at lf
  exact ⟨lf.2.symm, rfl, rfl⟩

private theorem div2_scaled_eval {locals : Environment F Nat} {k : F} {v : String} {a : F}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hl : locals.find? (·.1 == v) = some (v, .field a))
    (d : ObsExpr W [] locals (.binary .mul (.literal k) (.var v)) h r h' cs) :
    r = .field (k * a) ∧ h' = h ∧ cs = [] := by
  obtain ⟨_, _, _, _, _, dl, dr, op, rfl⟩ := d.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval hl dr
  simp only [evalBinOp, Except.ok.injEq] at op
  exact ⟨op.symm, rfl, rfl⟩

private theorem div2_comb_eval {locals : Environment F Nat}
    {v1 v2 v3 v4 v5 v6 v7 v8 : String} {d1 d2 d3 d4 d5 d6 d7 d8 : Nat}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (h1 : locals.find? (·.1 == v1) = some (v1, .field (d1 : F)))
    (h2 : locals.find? (·.1 == v2) = some (v2, .field (d2 : F)))
    (h3 : locals.find? (·.1 == v3) = some (v3, .field (d3 : F)))
    (h4 : locals.find? (·.1 == v4) = some (v4, .field (d4 : F)))
    (h5 : locals.find? (·.1 == v5) = some (v5, .field (d5 : F)))
    (h6 : locals.find? (·.1 == v6) = some (v6, .field (d6 : F)))
    (h7 : locals.find? (·.1 == v7) = some (v7, .field (d7 : F)))
    (h8 : locals.find? (·.1 == v8) = some (v8, .field (d8 : F)))
    (d : ObsExpr W [] locals
      (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add (.binary .add
        (.binary .add (.var v1) (.binary .mul (.literal 2) (.var v2)))
        (.binary .mul (.literal 4) (.var v3)))
        (.binary .mul (.literal 8) (.var v4)))
        (.binary .mul (.literal 16) (.var v5)))
        (.binary .mul (.literal 32) (.var v6)))
        (.binary .mul (.literal 64) (.var v7)))
        (.binary .mul (.literal 128) (.var v8))) h r h' cs) :
    r = .field ((d1 + 2 * d2 + 4 * d3 + 8 * d4 + 16 * d5 + 32 * d6 + 64 * d7 + 128 * d8 : Nat) : F) ∧
      h' = h ∧ cs = [] := by
  obtain ⟨_, _, _, _, _, dA7, dB8, op8, hcs8⟩ := d.binary_inv
  obtain ⟨_, _, _, _, _, dA6, dB7, op7, hcs7⟩ := dA7.binary_inv
  obtain ⟨_, _, _, _, _, dA5, dB6, op6, hcs6⟩ := dA6.binary_inv
  obtain ⟨_, _, _, _, _, dA4, dB5, op5, hcs5⟩ := dA5.binary_inv
  obtain ⟨_, _, _, _, _, dA3, dB4, op4, hcs4⟩ := dA4.binary_inv
  obtain ⟨_, _, _, _, _, dA2, dB3, op3, hcs3⟩ := dA3.binary_inv
  obtain ⟨_, _, _, _, _, dB1, dB2, op2, hcs2⟩ := dA2.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval h1 dB1
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h2 dB2
  simp only [evalBinOp, Except.ok.injEq] at op2; subst op2
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h3 dB3
  simp only [evalBinOp, Except.ok.injEq] at op3; subst op3
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h4 dB4
  simp only [evalBinOp, Except.ok.injEq] at op4; subst op4
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h5 dB5
  simp only [evalBinOp, Except.ok.injEq] at op5; subst op5
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h6 dB6
  simp only [evalBinOp, Except.ok.injEq] at op6; subst op6
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h7 dB7
  simp only [evalBinOp, Except.ok.injEq] at op7; subst op7
  obtain ⟨rfl, rfl, rfl⟩ := div2_scaled_eval h8 dB8
  simp only [evalBinOp, Except.ok.injEq] at op8; subst op8
  refine ⟨?_, rfl, by simp [hcs8, hcs7, hcs6, hcs5, hcs4, hcs3, hcs2]⟩
  congr 1; push_cast; ring

private theorem div2_let_bitdecomp {locals : Environment F Nat}
    {xVar b0 b1 b2 b3 b4 b5 b6 b7 : String} {bv : Nat} (hbv : bv < 256)
    {body : Generic.Expr F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hx : locals.find? (·.1 == xVar) = some (xVar, .field (bv : F)))
    (d : ObsExpr W [] locals
      (.letValue (.array [.bind b0, .bind b1, .bind b2, .bind b3, .bind b4, .bind b5, .bind b6, .bind b7])
        (.call "UInt8::bit_decomposition" (some []) [.var xVar]) body) h r h' cs) :
    ∃ cs1 cs2,
      ObsExpr W []
        ([(b0, .field ((bv % 2 : Nat) : F)), (b1, .field ((bv / 2 % 2 : Nat) : F)),
          (b2, .field ((bv / 4 % 2 : Nat) : F)), (b3, .field ((bv / 8 % 2 : Nat) : F)),
          (b4, .field ((bv / 16 % 2 : Nat) : F)), (b5, .field ((bv / 32 % 2 : Nat) : F)),
          (b6, .field ((bv / 64 % 2 : Nat) : F)), (b7, .field ((bv / 128 % 2 : Nat) : F))] ++ locals)
        body h r h' cs2 ∧
      cs = ({ name := "UInt8::bit_decomposition", args := [.field (bv : F)], heap := h } :: cs1) ++ cs2 := by
  obtain ⟨v0, m1, bs2, cs1, cs2, dc, mt, db, rfl⟩ := d.letValue_inv
  obtain ⟨vs, m_args, _, cs_c, args, ev_c, rfl⟩ := dc.call_inv
  obtain ⟨vx, _, m_a0, _, _, rfl, dx, args1, rfl⟩ := args.cons_inv
  obtain ⟨rfl, hm_a0, rfl⟩ := div2_var_eval hx dx
  subst m_a0
  obtain ⟨rfl, hm_args, rfl⟩ := args1.nil_inv
  subst m_args
  rw [instanceName_plain_some] at ev_c
  have hrep : RepU8 h (UInt8.ofNatLT bv hbv) (.field (bv : F)) := by
    show Value.field (bv : F) = Value.field ((UInt8.ofNatLT bv hbv).toNat : F)
    rw [UInt8.toNat_ofNatLT]
  obtain ⟨hr, hm1⟩ := Lib.u8_bit_decomposition_spec hrep ev_c
  subst m1
  rw [UInt8.toNat_ofNatLT] at hr
  subst hr
  obtain ⟨_, hteq, -, ml⟩ := matchPattern_array_inv mt
  injection hteq with hteq; subst hteq
  simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at ml
  subst ml
  refine ⟨cs_c, cs2, db, by simp [instanceName_plain_some]⟩

private theorem div2_let_from_fields {locals : Environment F Nat}
    {sA sB : String} {eA eB body : Generic.Expr F} {vA vB : Nat}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (dA_spec : ∀ {r' h'' cs'}, ObsExpr W [] locals eA h r' h'' cs' →
      r' = .field (vA : F) ∧ h'' = h ∧ cs' = [])
    (dB_spec : ∀ {r' h'' cs'}, ObsExpr W [] locals eB h r' h'' cs' →
      r' = .field (vB : F) ∧ h'' = h ∧ cs' = [])
    (d : ObsExpr W [] locals
      (.letValue (.tuple [.bind sA, .bind sB])
        (.call "UInt8::from_fields" (some []) [eA, eB]) body) h r h' cs) :
    ∃ cs1 cs2,
      ObsExpr W [] ([(sA, .field (vA : F)), (sB, .field (vB : F))] ++ locals) body h r h' cs2 ∧
      cs = ({ name := "UInt8::from_fields", args := [.field (vA : F), .field (vB : F)], heap := h } :: cs1) ++ cs2 := by
  obtain ⟨v0, m1, bs2, cs1, cs2, dc, mt, db, rfl⟩ := d.letValue_inv
  obtain ⟨vs, _, _, cs_c, args, ev_c, rfl⟩ := dc.call_inv
  obtain ⟨v1, _, _, _, _, rfl, d1, args1, rfl⟩ := args.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dA_spec d1
  obtain ⟨v2, _, _, _, _, rfl, d2, args2, rfl⟩ := args1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dB_spec d2
  obtain ⟨rfl, rfl, rfl⟩ := args2.nil_inv
  rw [instanceName_plain_some] at ev_c
  obtain ⟨hr, rfl, _, _, _, _, _, _⟩ := KernelLevels.u8FromFields_eval_inv ev_c.erase
  subst hr
  obtain ⟨_, hteq, -, ml⟩ := matchPattern_tuple_inv mt
  injection hteq with hteq; subst hteq
  simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at ml
  subst ml
  refine ⟨cs_c, cs2, db, by simp [instanceName_plain_some]⟩

private theorem div2_byte_eq (x c : Nat) (hx : x < 256) (hc : c ≤ 1) :
    x / 2 % 2 + 2 * (x / 4 % 2) + 4 * (x / 8 % 2) + 8 * (x / 16 % 2) +
    16 * (x / 32 % 2) + 32 * (x / 64 % 2) + 64 * (x / 128 % 2) + 128 * c =
    x / 2 + 128 * c := by omega

private theorem limbList_ctorName :
    constructorName [] (Generic.Ty.named "Lists::Node" [Generic.Ty.field.array 8]) = limbListEnum := by
  decide +kernel

private theorem limbList_instName :
    instanceName [] "Lists::Node" (some [Generic.Ty.field.array 8]) = limbListEnum := by
  decide +kernel

private theorem u64Value_leBytes8 {y0 y1 y2 y3 y4 y5 y6 y7 : Nat}
    (h0 : y0 < 256) (h1 : y1 < 256) (h2 : y2 < 256) (h3 : y3 < 256)
    (h4 : y4 < 256) (h5 : y5 < 256) (h6 : y6 < 256) (h7 : y7 < 256) :
    Value.tuple [.field (y0 : F), .field (y1 : F), .field (y2 : F), .field (y3 : F),
      .field (y4 : F), .field (y5 : F), .field (y6 : F), .field (y7 : F)] =
    TagN.u64Value (Lib.leBytes8 y0 y1 y2 y3 y4 y5 y6 y7) := by
  have hnest : Lib.leBytes8 y0 y1 y2 y3 y4 y5 y6 y7 =
      y0 + 256 * (y1 + 256 * (y2 + 256 * (y3 + 256 * (y4 + 256 * (y5 + 256 * (y6 + 256 * y7)))))) := by
    unfold Lib.leBytes8; ring
  rw [hnest]
  unfold TagN.u64Value
  have d1 : ∀ a b, a < 256 → (a + 256 * b) / 256 = b := fun a b ha => by omega
  have m1 : ∀ a b, a < 256 → (a + 256 * b) % 256 = a := fun a b ha => by omega
  have d2 : ∀ n k, n / (256 * k) = (n / 256) / k := fun n k => (Nat.div_div_eq_div_mul n 256 k).symm
  simp only [
    show (65536 : Nat) = 256 * 256 by rfl,
    show (16777216 : Nat) = 256 * 65536 by rfl,
    show (4294967296 : Nat) = 256 * 16777216 by rfl,
    show (1099511627776 : Nat) = 256 * 4294967296 by rfl,
    show (281474976710656 : Nat) = 256 * 1099511627776 by rfl,
    show (72057594037927936 : Nat) = 256 * 281474976710656 by rfl,
    d2, d1 _ _ h0, d1 _ _ h1, d1 _ _ h2, d1 _ _ h3, d1 _ _ h4, d1 _ _ h5, d1 _ _ h6,
    m1 _ _ h0, m1 _ _ h1, m1 _ _ h2, m1 _ _ h3, m1 _ _ h4, m1 _ _ h5, m1 _ _ h6,
    Nat.mod_eq_of_lt h7]

set_option maxHeartbeats 800000 in
/-- `klimbs_div2(n)`: `(n / 2, n % 2)` by direct 1-bit right shift of each 64-bit limb. -/
theorem klimbs_div2_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_div2" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_div2 c args h r h' calls := by
  rintro a hargs good n ⟨la, hla, rfl⟩
  subst hargs
  have body := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelKlimbs.klimbs_div2.lookup
    (by simp [IxVM_A.KernelKlimbs.klimbs_div2, ControlLower.hasControl]) ev
  simp only [IxVM_A.KernelKlimbs.klimbs_div2, List.map, List.zip, List.zipWith] at body
  obtain ⟨v_scr, m_scr, bs_arm, body_arm, cs_scr, cs_arm, d_ld, sel, d_arm, hc_top⟩ := body.matchValue_inv
  obtain ⟨p_ld, d_n, hld⟩ := d_ld.load_inv
  obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_n
  -- Arm 1: `Lists::Node::Nil`
  rcases selectArm_cons_inv sel with ⟨mt_nil, rfl⟩ | ⟨_, sel1⟩
  · obtain ⟨ys_nil, hv_nil, hlen_nil, ml_nil⟩ := matchPattern_construct_inv mt_nil
    rw [limbList_ctorName] at hv_nil
    rcases ys_nil with _ | ⟨_, _⟩
    · simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ml_nil
      subst ml_nil hv_nil
      obtain rfl := lrep_nil_of_load hla hld
      obtain ⟨_, a0, rfl⟩ := d_arm.tuple_inv
      obtain ⟨_, _, _, _, _, rfl, d_st, a1, _⟩ := a0.cons_inv
      obtain ⟨_, _, d_con, rfl, hm_st⟩ := d_st.store_inv
      obtain ⟨_, a_con, hcon⟩ := d_con.construct_inv
      rw [limbList_instName] at hcon; subst hcon
      obtain ⟨rfl, rfl, rfl⟩ := a_con.nil_inv
      obtain ⟨_, _, _, _, _, rfl, d_lit0, a2, _⟩ := a1.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := d_lit0.literal_inv
      obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
      subst hm_st
      simp only [Value.type]
      exact ⟨_, rfl, ⟨[], lrep_store_nil _, by simp [limbsVal_nil]⟩⟩
    · simp at hlen_nil
  -- Arm 2: `Lists::Node::Cons(limb, rest)`
  rcases selectArm_cons_inv sel1 with ⟨mt_cons, rfl⟩ | ⟨_, sel2⟩
  · obtain ⟨ys, hv_cons, hlen_cons, ml_cons⟩ := matchPattern_construct_inv mt_cons
    rw [limbList_ctorName] at hv_cons
    rcases ys with _ | ⟨x_limb, _ | ⟨x_rest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen_cons
    simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at ml_cons
    subst ml_cons hv_cons
    obtain ⟨w, la0, rfl, hw, hla0⟩ := lrep_cons_of_load hla hld
    -- `let (q_rest, carry_in) = klimbs_div2(rest);`
    obtain ⟨v_rec, m_rec, bs_rec, cs_rec, cs_after_rec, d_rec, mt_rec, d1, hc_rec⟩ := d_arm.letValue_inv
    obtain ⟨vs_rec, _, _, cs_rec_inner, args_rec, ev_rec, hc_call_rec⟩ := d_rec.call_inv
    obtain ⟨v_rest, _, _, _, _, rfl, d_rest_arg, args_rec1, hc_ar1⟩ := args_rec.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_rest_arg
    obtain ⟨rfl, rfl, rfl⟩ := args_rec1.nil_inv
    rw [instanceName_plain_some] at ev_rec
    have hlt_rec : cs_rec_inner.length < calls.length := by
      rw [hc_top, hc_rec, hc_call_rec, hc_ar1]; simp
    have hgood_rec : CoreGood c cs_rec_inner :=
      good.sub fun z hz => by rw [hc_top, hc_rec, hc_call_rec, hc_ar1]; simp [hz]
    obtain ⟨q_rest, hq_pair, hq_rep⟩ :=
      ih.get (.nat .klimbs_div2) hlt_rec ev_rec v_rest rfl hgood_rec (limbsVal la0) ⟨la0, hla0, rfl⟩
    subst hq_pair
    obtain ⟨_, hteq_rec, -, ml_rec⟩ := matchPattern_tuple_inv mt_rec
    injection hteq_rec with hteq_rec; subst hteq_rec
    simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at ml_rec
    subst ml_rec
    -- `let [x0, x1, x2, x3, x4, x5, x6, x7] = limb;`
    obtain ⟨v_lb, _, bs_lb, _, cs_d2, d_lb, mt_lb, d2, hc_lb⟩ := d1.letValue_inv
    obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_lb
    have hw_eq := Lib.repU64_eq hw
    unfold TagN.u64Value at hw_eq
    rw [hw_eq] at mt_lb
    obtain ⟨_, hteq_lb, -, ml_lb⟩ := matchPattern_array_inv mt_lb
    injection hteq_lb with hteq_lb; subst hteq_lb
    simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at ml_lb
    subst ml_lb
    -- Set the 8 bytes of `w`
    set b0 := w.toNat % 256
    set b1 := w.toNat / 256 % 256
    set b2 := w.toNat / 65536 % 256
    set b3 := w.toNat / 16777216 % 256
    set b4 := w.toNat / 4294967296 % 256
    set b5 := w.toNat / 1099511627776 % 256
    set b6 := w.toNat / 281474976710656 % 256
    set b7 := w.toNat / 72057594037927936 % 256
    have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
    have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
    have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
    have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
    have hb4 : b4 < 256 := Nat.mod_lt _ (by decide)
    have hb5 : b5 < 256 := Nat.mod_lt _ (by decide)
    have hb6 : b6 < 256 := Nat.mod_lt _ (by decide)
    have hb7 : b7 < 256 := Nat.mod_lt _ (by decide)
    -- 8 `UInt8::bit_decomposition` calls
    obtain ⟨_, _, d3, _⟩ := div2_let_bitdecomp hb0 rfl d2; clear d2
    obtain ⟨_, _, d4, _⟩ := div2_let_bitdecomp hb1 rfl d3; clear d3
    obtain ⟨_, _, d5, _⟩ := div2_let_bitdecomp hb2 rfl d4; clear d4
    obtain ⟨_, _, d6, _⟩ := div2_let_bitdecomp hb3 rfl d5; clear d5
    obtain ⟨_, _, d7, _⟩ := div2_let_bitdecomp hb4 rfl d6; clear d6
    obtain ⟨_, _, d8, _⟩ := div2_let_bitdecomp hb5 rfl d7; clear d7
    obtain ⟨_, _, d9, _⟩ := div2_let_bitdecomp hb6 rfl d8; clear d8
    obtain ⟨_, _, d10, _⟩ := div2_let_bitdecomp hb7 rfl d9; clear d9
    -- 4 `UInt8::from_fields` calls
    set cy := limbsVal la0 % 2
    have hcy : cy ≤ 1 := by omega
    set y0 := b0 / 2 + 128 * (b1 % 2)
    set y1 := b1 / 2 + 128 * (b2 % 2)
    set y2 := b2 / 2 + 128 * (b3 % 2)
    set y3 := b3 / 2 + 128 * (b4 % 2)
    set y4 := b4 / 2 + 128 * (b5 % 2)
    set y5 := b5 / 2 + 128 * (b6 % 2)
    set y6 := b6 / 2 + 128 * (b7 % 2)
    set y7 := b7 / 2 + 128 * cy
    obtain ⟨_, _, d11, _⟩ := div2_let_from_fields (vA := y0) (vB := y1)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b0 (b1 % 2) hb0 (by omega)] at this)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b1 (b2 % 2) hb1 (by omega)] at this) d10
    clear d10
    obtain ⟨_, _, d12, _⟩ := div2_let_from_fields (vA := y2) (vB := y3)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b2 (b3 % 2) hb2 (by omega)] at this)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b3 (b4 % 2) hb3 (by omega)] at this) d11
    clear d11
    obtain ⟨_, _, d13, _⟩ := div2_let_from_fields (vA := y4) (vB := y5)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b4 (b5 % 2) hb4 (by omega)] at this)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b5 (b6 % 2) hb5 (by omega)] at this) d12
    clear d12
    obtain ⟨_, _, d14, _⟩ := div2_let_from_fields (vA := y6) (vB := y7)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b6 (b7 % 2) hb6 (by omega)] at this)
      (fun d => by have := div2_comb_eval rfl rfl rfl rfl rfl rfl rfl rfl d; rwa [div2_byte_eq b7 cy hb7 hcy] at this) d13
    clear d13
    -- `let s = [s0, s1, s2, s3, s4, s5, s6, s7];`
    obtain ⟨v_s, _, bs_s, _, _, d_s, mt_s, d15, _⟩ := d14.letValue_inv; clear d14
    obtain ⟨_, args_s0, rfl⟩ := d_s.array_inv
    obtain ⟨_, _, _, _, _, rfl, ds0, args_s1, _⟩ := args_s0.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds0
    obtain ⟨_, _, _, _, _, rfl, ds1, args_s2, _⟩ := args_s1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds1
    obtain ⟨_, _, _, _, _, rfl, ds2, args_s3, _⟩ := args_s2.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds2
    obtain ⟨_, _, _, _, _, rfl, ds3, args_s4, _⟩ := args_s3.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds3
    obtain ⟨_, _, _, _, _, rfl, ds4, args_s5, _⟩ := args_s4.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds4
    obtain ⟨_, _, _, _, _, rfl, ds5, args_s6, _⟩ := args_s5.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds5
    obtain ⟨_, _, _, _, _, rfl, ds6, args_s7, _⟩ := args_s6.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds6
    obtain ⟨_, _, _, _, _, rfl, ds7, args_s8, _⟩ := args_s7.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl ds7
    obtain ⟨rfl, rfl, rfl⟩ := args_s8.nil_inv
    obtain rfl := matchPattern_bind_inv mt_s
    -- Arithmetic: `w_new = leBytes8 y0..y7` satisfies `2 * w_new + b0 % 2 = w.toNat + B64 * cy`
    have hy0 : y0 < 256 := by omega
    have hy1 : y1 < 256 := by omega
    have hy2 : y2 < 256 := by omega
    have hy3 : y3 < 256 := by omega
    have hy4 : y4 < 256 := by omega
    have hy5 : y5 < 256 := by omega
    have hy6 : y6 < 256 := by omega
    have hy7 : y7 < 256 := by omega
    set wn := Lib.leBytes8 y0 y1 y2 y3 y4 y5 y6 y7
    have hwn_lt : wn < B64 := Lib.leBytes8_lt hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7
    have hw_lt : w.toNat < B64 := toNat_lt w
    have hwn_rel : 2 * wn + b0 % 2 = w.toNat + B64 * cy := by
      unfold wn Lib.leBytes8
      omega
    have hmod2 : limbsVal (w :: la0) % 2 = b0 % 2 := by
      rw [limbsVal_cons]; omega
    have hdiv2 : limbsVal (w :: la0) / 2 = wn + B64 * (limbsVal la0 / 2) := by
      rw [limbsVal_cons]
      have hla_split : limbsVal la0 = 2 * (limbsVal la0 / 2) + cy := by omega
      omega
    have hs_eq : Value.tuple [.field (y0 : F), .field (y1 : F), .field (y2 : F), .field (y3 : F),
        .field (y4 : F), .field (y5 : F), .field (y6 : F), .field (y7 : F)] = TagN.u64Value wn :=
      u64Value_leBytes8 hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7
    -- `match *(q_rest)`
    obtain ⟨v_qr, m_qr, bs_qr, body_qr, _, _, d_ldqr, sel_qr, d_qr, _⟩ := d15.matchValue_inv
    obtain ⟨_, d_qrv, hld_qr⟩ := d_ldqr.load_inv
    obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_qrv
    obtain ⟨ws, hws_val, hws_rep⟩ := word_of m_qr hwn_lt
    obtain ⟨lqr, hlqr, hvqr⟩ := hq_rep
    rcases selectArm_cons_inv sel_qr with ⟨mt_qrnil, rfl⟩ | ⟨_, sel_qr1⟩
    · -- `q_rest` is `Nil`
      obtain ⟨ys_qn, hv_qn, hlen_qn, ml_qn⟩ := matchPattern_construct_inv mt_qrnil
      rw [limbList_ctorName] at hv_qn
      rcases ys_qn with _ | ⟨_, _⟩
      swap; · simp at hlen_qn
      simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ml_qn
      subst ml_qn hv_qn
      obtain rfl := lrep_nil_of_load hlqr hld_qr
      rw [limbsVal_nil] at hvqr
      -- `match UInt64::is_zero(s)`
      obtain ⟨v_iz, m_iz, bs_iz, body_iz, _, _, d_iz, sel_iz, d_iz_arm, _⟩ := d_qr.matchValue_inv
      obtain ⟨_, _, _, _, args_iz, ev_iz, _⟩ := d_iz.call_inv
      obtain ⟨_, _, _, _, _, rfl, d_sv, args_iz1, _⟩ := args_iz.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_sv
      obtain ⟨rfl, rfl, rfl⟩ := args_iz1.nil_inv
      rw [instanceName_plain_some, hs_eq] at ev_iz
      obtain ⟨hiz, rfl⟩ := is_zero_word hws_rep ev_iz
      rcases selectArm_cons_inv sel_iz with ⟨mt_iz1, rfl⟩ | ⟨_, sel_iz1⟩
      · -- `is_zero(s) = 1`: return `(Nil, a0)`
        by_cases hws0 : ws.toNat = 0
        swap
        · simp only [hiz, hws0, ↓reduceIte, matchPattern_literal, one_ne_zero,
            Except.ok.injEq, reduceCtorEq] at mt_iz1
        simp only [hiz, hws0, ↓reduceIte, matchPattern_literal,
          Except.ok.injEq, Option.some.injEq] at mt_iz1
        subst mt_iz1
        obtain ⟨_, a0, rfl⟩ := d_iz_arm.tuple_inv
        obtain ⟨_, _, _, _, _, rfl, d_st, a1, _⟩ := a0.cons_inv
        obtain ⟨_, _, d_con, rfl, hm_st⟩ := d_st.store_inv
        obtain ⟨_, a_con, hcon⟩ := d_con.construct_inv
        rw [limbList_instName] at hcon; subst hcon
        obtain ⟨rfl, rfl, rfl⟩ := a_con.nil_inv
        obtain ⟨_, _, _, _, _, rfl, d_a0, a2, _⟩ := a1.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_a0
        obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
        subst hm_st
        simp only [Value.type]
        refine ⟨_, by rw [hmod2], ⟨[], lrep_store_nil _, ?_⟩⟩
        rw [limbsVal_nil, hdiv2, ← hvqr, ← hws_val, hws0]
      · rcases selectArm_cons_inv sel_iz1 with ⟨mt_iz0, rfl⟩ | ⟨_, sel_iz2⟩
        · -- `is_zero(s) = 0`: return `(Cons(s, Nil), a0)`
          by_cases hws0 : ws.toNat = 0
          · simp only [hiz, hws0, ↓reduceIte, matchPattern_literal, zero_ne_one,
              Except.ok.injEq, reduceCtorEq] at mt_iz0
          simp only [hiz, hws0, ↓reduceIte, matchPattern_literal,
            Except.ok.injEq, Option.some.injEq] at mt_iz0
          subst mt_iz0
          obtain ⟨_, a0, rfl⟩ := d_iz_arm.tuple_inv
          obtain ⟨_, _, _, _, _, rfl, d_st1, a1, _⟩ := a0.cons_inv
          obtain ⟨_, _, d_con1, rfl, hm_st1⟩ := d_st1.store_inv
          obtain ⟨_, a_c1, hcon1⟩ := d_con1.construct_inv
          rw [limbList_instName] at hcon1; subst hcon1
          obtain ⟨_, _, _, _, _, rfl, d_sv1, a_c2, _⟩ := a_c1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_sv1
          obtain ⟨_, _, _, _, _, rfl, d_st0, a_c3, _⟩ := a_c2.cons_inv
          obtain ⟨_, _, d_con0, rfl, hm_st0⟩ := d_st0.store_inv
          obtain ⟨_, a_c0, hcon0⟩ := d_con0.construct_inv
          rw [limbList_instName] at hcon0; subst hcon0
          obtain ⟨rfl, rfl, rfl⟩ := a_c0.nil_inv
          obtain ⟨rfl, rfl, rfl⟩ := a_c3.nil_inv
          obtain ⟨_, _, _, _, _, rfl, d_a0, a2, _⟩ := a1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_a0
          obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
          subst hm_st0 hm_st1
          rw [hs_eq]
          simp only [Value.type]
          refine ⟨_, by rw [hmod2], ⟨[ws], lrep_store_cons hws_rep (lrep_store_nil _), ?_⟩⟩
          rw [limbsVal_cons, limbsVal_nil, hws_val, hdiv2, ← hvqr]
        · exact (selectArm_nil_inv sel_iz2).elim
    · rcases selectArm_cons_inv sel_qr1 with ⟨mt_qrw, rfl⟩ | ⟨_, sel_qr2⟩
      · -- `q_rest` is non-Nil: return `(Cons(s, q_rest), a0)`
        obtain rfl := matchPattern_wildcard_inv mt_qrw
        obtain ⟨_, a0, rfl⟩ := d_qr.tuple_inv
        obtain ⟨_, _, _, _, _, rfl, d_st, a1, _⟩ := a0.cons_inv
        obtain ⟨_, _, d_con, rfl, hm_st⟩ := d_st.store_inv
        obtain ⟨_, a_c1, hcon⟩ := d_con.construct_inv
        rw [limbList_instName] at hcon; subst hcon
        obtain ⟨_, _, _, _, _, rfl, d_sv1, a_c2, _⟩ := a_c1.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_sv1
        obtain ⟨_, _, _, _, _, rfl, d_qrv1, a_c3, _⟩ := a_c2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_qrv1
        obtain ⟨rfl, rfl, rfl⟩ := a_c3.nil_inv
        obtain ⟨_, _, _, _, _, rfl, d_a0, a2, _⟩ := a1.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := div2_var_eval rfl d_a0
        obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
        subst hm_st
        rw [hs_eq]
        simp only [Value.type]
        refine ⟨_, by rw [hmod2], ⟨ws :: lqr, lrep_store_cons hws_rep hlqr, ?_⟩⟩
        rw [limbsVal_cons, hws_val, hvqr, hdiv2]
      · exact (selectArm_nil_inv sel_qr2).elim
  · exact (selectArm_nil_inv sel2).elim

/-- `klimbs_pow(base, exp)`: `base ^ exp`. -/
theorem klimbs_pow_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_pow" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_pow c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  match Obs.«KernelKlimbs::klimbs_pow».obs ev with
  | .n1 m2 _ _ ev1 hr hh hm103 hc =>
    -- exponent `0`: `[1]`
    subst hc hm103 hr hh
    have hz := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev1 b rfl
      (good.sub fun x hx => by simp [hx]) m hb
    have hm0 : m = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    obtain ⟨w1, hw1, hr1⟩ := word_one h
    exact ⟨[w1], lrep_store_cons hr1 (lrep_store_nil m2), by
      simp [limbsVal_cons, limbsVal_nil, hw1, hm0]⟩
  | .n0_n1 m2 _ m216 _ x_half x_r m336 _ ev1 ev2 ev3 hr hh hc =>
    -- exponent `1` (`exp ≠ 0`, `exp / 2 = 0`): `base`
    subst hc hr hh
    have hz := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev1 b rfl
      (good.sub fun x hx => by simp [hx]) m hb
    have hm0 : m ≠ 0 := by
      intro h0
      rw [ite_eq_left h0] at hz
      exact field_one_ne_zero hz.symm
    have e1 := ObsFn.heap_extends ev1
    obtain ⟨q, hpair, hq⟩ := ih.get (.nat .klimbs_div2) (by nat_lt_calls) ev2 b rfl
      (good.sub fun x hx => by simp [hx]) m (repLimbs_mono e1 hb)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have e2 := ObsFn.heap_extends ev2
    have hzh := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev3 x_half rfl
      (good.sub fun x hx => by simp [hx]) (m / 2) hq
    have hdiv0 : m / 2 = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hzh
      exact field_one_ne_zero hzh
    have hm1 : m = 1 := by omega
    rw [hm1, Nat.pow_one]
    exact repLimbs_mono ((e1.trans e2).trans (ObsFn.heap_extends ev3)) ha
  | .n0_n0_n0 m2 _ m216 _ x_half m336 _ v_sq m_sq _ v_sqn m_sqn _ v_mul m_mul _
      ev1 ev2 ev3 ev4 ev5 ev6 hr hh hc =>
    -- even exponent (`exp ≠ 0`, `exp / 2 ≠ 0`, `exp % 2 = 0`)
    subst hc hr hh
    have e1 := ObsFn.heap_extends ev1
    obtain ⟨q, hpair, hq⟩ := ih.get (.nat .klimbs_div2) (by nat_lt_calls) ev2 b rfl
      (good.sub fun x hx => by simp [hx]) m (repLimbs_mono e1 hb)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, hrem⟩ := hpair
    have hm2 : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact h0
      · rw [h1, Nat.cast_one] at hrem
        exact absurd hrem.symm field_one_ne_zero
    have e2 := ObsFn.heap_extends ev2
    have e3 := ObsFn.heap_extends ev3
    have ext3 := (e1.trans e2).trans e3
    have hsq := ih.get (.nat .klimbs_mul) (by nat_lt_calls) ev4 a a rfl
      (good.sub fun x hx => by simp [hx]) n n (repLimbs_mono ext3 ha) (repLimbs_mono ext3 ha)
    have e4 := ObsFn.heap_extends ev4
    have hsq' := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev5 _ rfl
      (good.sub fun x hx => by simp [hx]) _ hsq
    have e5 := ObsFn.heap_extends ev5
    have hp := ih.get (.nat .klimbs_pow) (by nat_lt_calls) ev6 _ _ rfl
      (good.sub fun x hx => by simp [hx]) _ _
      (RepLimbsC.toRepLimbs hsq') (repLimbs_mono ((e3.trans e4).trans e5) hq)
    rwa [pow_even hm2] at hp
  | .n0_n0_other m2 _ m216 _ x_half x_r m336 _ v_sq m_sq _ v_sqn m_sqn _ v_mul m_mul _ _
      ev1 ev2 ev3 ev4 ev5 ev6 hne_r ev7 hc =>
    -- odd exponent (`exp ≠ 0`, `exp / 2 ≠ 0`, `exp % 2 ≠ 0`)
    subst hc
    have e1 := ObsFn.heap_extends ev1
    obtain ⟨q, hpair, hq⟩ := ih.get (.nat .klimbs_div2) (by nat_lt_calls) ev2 b rfl
      (good.sub fun x hx => by simp [hx]) m (repLimbs_mono e1 hb)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hm2 : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · rw [h0, Nat.cast_zero] at hne_r; exact absurd rfl hne_r
      · exact h1
    have e2 := ObsFn.heap_extends ev2
    have e3 := ObsFn.heap_extends ev3
    have ext3 := (e1.trans e2).trans e3
    have hsq := ih.get (.nat .klimbs_mul) (by nat_lt_calls) ev4 a a rfl
      (good.sub fun x hx => by simp [hx]) n n (repLimbs_mono ext3 ha) (repLimbs_mono ext3 ha)
    have e4 := ObsFn.heap_extends ev4
    have hsq' := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev5 _ rfl
      (good.sub fun x hx => by simp [hx]) _ hsq
    have e5 := ObsFn.heap_extends ev5
    have hp := ih.get (.nat .klimbs_pow) (by nat_lt_calls) ev6 _ _ rfl
      (good.sub fun x hx => by simp [hx]) _ _
      (RepLimbsC.toRepLimbs hsq') (repLimbs_mono ((e3.trans e4).trans e5) hq)
    have e6 := ObsFn.heap_extends ev6
    have hm := ih.get (.nat .klimbs_mul) (by nat_lt_calls) ev7 a _ rfl
      (good.sub fun x hx => by simp [hx]) n _
      (repLimbs_mono (ext3.trans (e4.trans (e5.trans e6))) ha) hp
    rwa [pow_odd hm2] at hm

/-- `klimbs_shl(a, n)`: `a * 2^n`. -/
theorem klimbs_shl_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_shl" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_shl c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  obtain ⟨m2, m83, cs98, v102, m111, cs119, rfl, rfl, ev1, ev2, hc⟩ :=
    Obs.«KernelKlimbs::klimbs_shl».obs ev
  subst hc
  obtain ⟨w2, hw2, hr2⟩ := word_two h
  have ext0 : Heap.Extends h ((h ++ [.construct limbListEnum "Nil" []]) ++
      [.construct limbListEnum "Cons" [.tuple [.field 2, .field 0, .field 0, .field 0, .field 0,
        .field 0, .field 0, .field 0], .ptr (.enum limbListEnum) h.length]]) :=
    (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)
  have hp := ih.get (.nat .klimbs_pow) (by nat_lt_calls) ev1 _ b rfl
    (good.sub fun x hx => by simp [hx]) 2 m
    ⟨[w2], lrep_store_cons hr2 (lrep_store_nil h), by simp [limbsVal_cons, limbsVal_nil, hw2]⟩
    (repLimbs_mono ext0 hb)
  have hm := ih.get (.nat .klimbs_mul) (by nat_lt_calls) ev2 a _ rfl
    (good.sub fun x hx => by simp [hx]) n (2 ^ m)
    (repLimbs_mono (ext0.trans (ObsFn.heap_extends ev1)) ha) hp
  rw [← Nat.shiftLeft_eq] at hm
  exact hm

/-- `klimbs_shr(a, n)`: `a / 2^n`. -/
theorem klimbs_shr_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_shr" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_shr c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  obtain ⟨m2, m83, cs98, v102, m111, cs119, rfl, rfl, ev1, ev2, hc⟩ :=
    Obs.«KernelKlimbs::klimbs_shr».obs ev
  subst hc
  obtain ⟨w2, hw2, hr2⟩ := word_two h
  have ext0 : Heap.Extends h ((h ++ [.construct limbListEnum "Nil" []]) ++
      [.construct limbListEnum "Cons" [.tuple [.field 2, .field 0, .field 0, .field 0, .field 0,
        .field 0, .field 0, .field 0], .ptr (.enum limbListEnum) h.length]]) :=
    (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)
  have hp := ih.get (.nat .klimbs_pow) (by nat_lt_calls) ev1 _ b rfl
    (good.sub fun x hx => by simp [hx]) 2 m
    ⟨[w2], lrep_store_cons hr2 (lrep_store_nil h), by simp [limbsVal_cons, limbsVal_nil, hw2]⟩
    (repLimbs_mono ext0 hb)
  have hd := ih.get (.nat .klimbs_div) (by nat_lt_calls) ev2 a _ rfl
    (good.sub fun x hx => by simp [hx]) n (2 ^ m)
    (repLimbs_mono (ext0.trans (ObsFn.heap_extends ev1)) ha) hp
  rw [← Nat.shiftRight_eq_div_pow] at hd
  exact RepLimbsC.toRepLimbs hd

/-! ## The division helpers (`IxVMCompat`) -/

/-- `IxVMCompat::divide_grow(a, b)` at a nonzero divisor: `(a / b, a % b)`. -/
theorem divide_grow_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "IxVMCompat::divide_grow" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.divide_grow c args h r h' calls := by
  intro a b hargs good n m ha hb hm
  subst hargs
  rcases Obs.«IxVMCompat::divide_grow».obs ev with
    ⟨m2, cs13, m42, ev1, rfl, rfl, rfl, hc⟩ |
    ⟨v1, m2, cs13, m68, cs78, v82, m91, cs99, x_q, x_r, v131, m132, cs142, m162, cs173,
      ev1, hne, ev2, ev3, ev4, ev5, rfl, rfl, hc⟩ |
    ⟨v1, m2, cs13, m68, cs78, v82, m91, cs99, x_q, x_r, v131, m132, cs142, v161, m162, cs173,
      v223, v224, m227, cs235, m247, cs255, ev1, hne, ev2, ev3, ev4, ev5, hne2, rfl, ev6, ev7,
      rfl, hc⟩
  · -- `b > a`: `(0, a)`
    subst hc
    have hle := ih.get (.nat .klimbs_le) (by nat_lt_calls) ev1 b a rfl
      (good.sub fun x hx => by simp [hx]) m n hb ha
    have hlt : n < m := by
      by_contra hge
      rw [ite_eq_left (by omega)] at hle
      exact field_one_ne_zero hle.symm
    refine ⟨_, _, rfl, ⟨[], lrep_store_nil m2, ?_⟩, ?_⟩
    · simp [Nat.div_eq_of_lt hlt, limbsVal_nil]
    · rw [Nat.mod_eq_of_lt hlt]
      exact repLimbs_mono ((ObsFn.heap_extends ev1).trans (Heap.Extends.snoc _ _)) ha
  all_goals
    subst hc
    have hle := ih.get (.nat .klimbs_le) (by nat_lt_calls) ev1 b a rfl
      (good.sub fun x hx => by simp [hx]) m n hb ha
    have e1 := ObsFn.heap_extends ev1
    have h2m := ih.get (.nat .klimbs_add) (by nat_lt_calls) ev2 b b rfl
      (good.sub fun x hx => by simp [hx]) m m (repLimbs_mono e1 hb) (repLimbs_mono e1 hb)
    have e2 := ObsFn.heap_extends ev2
    obtain ⟨q, rr, hpair, hq, hrr⟩ := ih.get (.nat .divide_grow) (by nat_lt_calls) ev3 a _ rfl
      (good.sub fun x hx => by simp [hx]) n (m + m) (repLimbs_mono (e1.trans e2) ha) h2m
      (by omega)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have e3 := ObsFn.heap_extends ev3
    have h2q := ih.get (.nat .klimbs_add) (by nat_lt_calls) ev4 _ _ rfl
      (good.sub fun x hx => by simp [hx]) _ _ hq hq
    have e4 := ObsFn.heap_extends ev4
    have hle2 := ih.get (.nat .klimbs_le) (by nat_lt_calls) ev5 b _ rfl
      (good.sub fun x hx => by simp [hx]) m _
      (repLimbs_mono (e1.trans (e2.trans (e3.trans e4))) hb) (repLimbs_mono e4 hrr)
    have hdd := div_mod_double (n := n) hm
  · -- the remainder by `2b` is below `b`
    have hlt : n % (m + m) < m := by
      by_contra hge
      rw [ite_eq_left (by omega)] at hle2
      exact field_one_ne_zero hle2.symm
    obtain ⟨hq', hr'⟩ := hdd.1 hlt
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [hq']; exact repLimbs_mono (ObsFn.heap_extends ev5) h2q
    · rw [hr']; exact repLimbs_mono (e4.trans (ObsFn.heap_extends ev5)) hrr
  · -- the remainder by `2b` is at least `b`
    have hge : m ≤ n % (m + m) := by
      by_contra hlt
      rw [ite_eq_right (by omega)] at hle2
      exact hne2 hle2
    obtain ⟨hq', hr'⟩ := hdd.2 hge
    have e5 := ObsFn.heap_extends ev5
    have hs := (ih.get (.nat .klimbs_succ) (by nat_lt_calls) ev6 _ rfl
      (good.sub fun x hx => by simp [hx]) _).1 (repLimbs_mono e5 h2q)
    have e6 := ObsFn.heap_extends ev6
    have hd := ih.get (.nat .klimbs_sub) (by nat_lt_calls) ev7 _ _ rfl
      (good.sub fun x hx => by simp [hx]) _ m
      (repLimbs_mono (e4.trans (e5.trans e6)) hrr)
      (repLimbs_mono (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))) hb)
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [hq']; exact repLimbs_mono (ObsFn.heap_extends ev7) hs
    · rw [hr']; exact RepLimbsC.toRepLimbs hd

/-- `IxVMCompat::ordinary_div_mod(a, b)`: `(a / b, a % b)`, `(0, a)` at `b = 0`. -/
theorem ordinary_div_mod_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "IxVMCompat::ordinary_div_mod" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.ordinary_div_mod c args h r h' calls := by
  intro a b hargs good n m ha hb
  subst hargs
  rcases Obs.«IxVMCompat::ordinary_div_mod».obs ev with
    ⟨v1, m2, cs12, v23, m24, cs34, m46, cs57, m78, ev1, ev2, ev3, rfl, rfl, rfl, hc⟩ |
    ⟨v1, m2, cs12, v23, m24, cs34, v45, m46, cs57, cs106, ev1, ev2, ev3, hne, ev4, hc⟩
  · subst hc
    have hna := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev1 a rfl
      (good.sub fun x hx => by simp [hx]) n ha
    have e1 := ObsFn.heap_extends ev1
    have hnb := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev2 b rfl
      (good.sub fun x hx => by simp [hx]) m (repLimbs_mono e1 hb)
    have e2 := ObsFn.heap_extends ev2
    have hz := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev3 _ rfl
      (good.sub fun x hx => by simp [hx]) m (RepLimbsC.toRepLimbs hnb)
    have hm0 : m = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    have e3 := ObsFn.heap_extends ev3
    refine ⟨_, _, rfl, ⟨[], lrep_store_nil m46, ?_⟩, ?_⟩
    · simp [hm0, limbsVal_nil]
    · rw [hm0, Nat.mod_zero]
      exact repLimbs_mono (e2.trans (e3.trans (Heap.Extends.snoc _ _))) (RepLimbsC.toRepLimbs hna)
  · subst hc
    have hna := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev1 a rfl
      (good.sub fun x hx => by simp [hx]) n ha
    have e1 := ObsFn.heap_extends ev1
    have hnb := ih.get (.nat .klimbs_normalize) (by nat_lt_calls) ev2 b rfl
      (good.sub fun x hx => by simp [hx]) m (repLimbs_mono e1 hb)
    have e2 := ObsFn.heap_extends ev2
    have hz := ih.get (.nat .klimbs_is_zero) (by nat_lt_calls) ev3 _ rfl
      (good.sub fun x hx => by simp [hx]) m (RepLimbsC.toRepLimbs hnb)
    have hm0 : m ≠ 0 := by
      intro h0
      rw [ite_eq_left h0] at hz
      exact hne hz
    have e3 := ObsFn.heap_extends ev3
    exact ih.get (.nat .divide_grow) (by nat_lt_calls) ev4 _ _ rfl
      (good.sub fun x hx => by simp [hx]) n m
      (repLimbs_mono (e2.trans e3) (RepLimbsC.toRepLimbs hna))
      (repLimbs_mono e3 (RepLimbsC.toRepLimbs hnb)) (by omega)

/-! ## `klimbs_mul_single` -/

/-- `klimbs_mul_single(a_limb, b, carry)`: `a_limb * b + carry`. The high word of each limb
product plus a carry never wraps (`x * z / 2^64 ≤ 2^64 - 2`). -/
theorem klimbs_mul_single_step (c : ScopedCtx) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn W "KernelKlimbs::klimbs_mul_single" args h r h' calls) (ih : IH c calls) :
    Specs.Nat.klimbs_mul_single c args h r h' calls := by
  rintro al b cr hargs good x y m hx hy ⟨lb, hlb, rfl⟩
  subst hargs
  rcases Obs.«KernelKlimbs::klimbs_mul_single».obs ev with
    ⟨m21, cs32, ld, ev1, rfl, rfl, -⟩ |
    ⟨m21, cs32, m79, ld, ev1, rfl, rfl, rfl, -⟩ |
    ⟨x_b_limb, x_rest, m111, cs122, x_lo, x_hi, m158, cs169, x_sum, x_carry_out, m205, cs216,
      v240, m249, cs257, ld, ev1, ev2, ev3, rfl, rfl, ev4, hc⟩ |
    ⟨x_b_limb, x_rest, m111, cs122, x_lo, x_hi, m158, cs169, x_sum, x_carry_out, v204, m205,
      cs216, v298, m307, cs315, v320, m336, cs344, ld, ev1, ev2, ev3, hne, rfl, rfl, ev4, ev5, hc⟩
  · -- no limb left, no carry: `Nil`
    obtain rfl := lrep_nil_of_load hlb ld
    obtain ⟨hz, -⟩ := is_zero_word hy ev1
    have hy0 : y.toNat = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hz
      exact field_one_ne_zero hz
    exact ⟨[], lrep_store_nil m21, by simp [limbsVal_nil, hy0]⟩
  · -- no limb left, a carry: the carry alone
    obtain rfl := lrep_nil_of_load hlb ld
    exact ⟨[y], lrep_store_cons hy (lrep_store_nil m21), by simp [limbsVal_cons, limbsVal_nil]⟩
  · -- a limb, no carry out of the low word
    obtain ⟨z, lb0, rfl, hz, hlb0⟩ := lrep_cons_of_load hlb ld
    obtain ⟨hmul, hm1⟩ := NatLib.u64_mul_spec hx hz ev1
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hmul
    obtain ⟨rfl, rfl⟩ := hmul
    rw [hm1] at ev2
    have hxb := toNat_lt x
    have hzb := toNat_lt z
    have hyb := toNat_lt y
    obtain ⟨wl, hwl, hrl⟩ := word_of h (Nat.mod_lt (x.toNat * z.toNat) (by decide))
    obtain ⟨rfl, rfl, rfl⟩ := add_words hrl hy ev2
    obtain ⟨hcy, rfl⟩ := to_field ev3
    have hwlb := toNat_lt wl
    have hlt : wl.toNat + y.toNat < B64 := (carry_zero_iff (by omega)).mp (field_inj hcy)
    have hPB : x.toNat * z.toNat / B64 < B64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      nlinarith
    obtain ⟨wh, hwh, hrh⟩ := word_of h hPB
    subst hc
    obtain ⟨ls', hl', hv'⟩ := ih.get (.nat .klimbs_mul_single) (by nat_lt_calls) ev4 _ _ _ rfl
      (good.sub fun x hx => by simp [hx]) x wh (limbsVal lb0) hx hrh ⟨lb0, hlb0, rfl⟩
    obtain ⟨ws, hws, hrs⟩ := word_of h (Nat.mod_lt (wl.toNat + y.toNat) (by decide))
    refine ⟨ws :: ls', lrep_store_cons hrs hl', ?_⟩
    rw [limbsVal_cons, limbsVal_cons, hv', hws, Nat.mod_eq_of_lt hlt, hwl, hwh]
    nlinarith [Nat.mod_add_div (x.toNat * z.toNat) B64]
  · -- a limb, a carry out of the low word: the high word is incremented
    obtain ⟨z, lb0, rfl, hz, hlb0⟩ := lrep_cons_of_load hlb ld
    obtain ⟨hmul, hm1⟩ := NatLib.u64_mul_spec hx hz ev1
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hmul
    obtain ⟨rfl, rfl⟩ := hmul
    rw [hm1] at ev2
    have hxb := toNat_lt x
    have hzb := toNat_lt z
    have hyb := toNat_lt y
    obtain ⟨wl, hwl, hrl⟩ := word_of h (Nat.mod_lt (x.toNat * z.toNat) (by decide))
    obtain ⟨rfl, rfl, rfl⟩ := add_words hrl hy ev2
    obtain ⟨rfl, rfl⟩ := to_field ev3
    have hwlb := toNat_lt wl
    have hge : B64 ≤ wl.toNat + y.toNat := by
      by_contra hlt
      exact hne (by rw [(carry_zero_iff (by omega)).mpr (by omega)])
    have hPB : x.toNat * z.toNat / B64 + 1 < B64 := by
      have hle : x.toNat * z.toNat ≤ (B64 - 1) * (B64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h1 := Nat.div_le_div_right (c := B64) hle
      have e : (B64 - 1) * (B64 - 1) / B64 = B64 - 2 := by norm_num
      omega
    obtain ⟨wh, hwh, hrh⟩ := word_of h (show x.toNat * z.toNat / B64 < B64 by omega)
    obtain ⟨rfl, hm2⟩ := Lib.u64_wrapping_succ_spec hrh ev4
    rw [hm2] at ev5
    obtain ⟨wh1, hwh1, hrh1⟩ := word_of h (Nat.mod_lt (wh.toNat + 1) (by decide))
    subst hc
    obtain ⟨ls', hl', hv'⟩ := ih.get (.nat .klimbs_mul_single) (by nat_lt_calls) ev5 _ _ _ rfl
      (good.sub fun x hx => by simp [hx]) x wh1 (limbsVal lb0) hx hrh1 ⟨lb0, hlb0, rfl⟩
    obtain ⟨ws, hws, hrs⟩ := word_of h (Nat.mod_lt (wl.toNat + y.toNat) (by decide))
    have hm_ws : (wl.toNat + y.toNat) % B64 = wl.toNat + y.toNat - B64 := by omega
    have hm_wh : (wh.toNat + 1) % B64 = wh.toNat + 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨ws :: ls', lrep_store_cons hrs hl', ?_⟩
    rw [limbsVal_cons, limbsVal_cons, hv', hws, hm_ws, hwh1, hm_wh, hwh]
    have h2 : wl.toNat + y.toNat - B64 + B64 = wl.toNat + y.toNat := Nat.sub_add_cancel hge
    nlinarith [Nat.mod_add_div (x.toNat * z.toNat) B64]

end IxVM.Refinement.Core
