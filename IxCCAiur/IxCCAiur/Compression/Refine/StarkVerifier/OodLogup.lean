import IxCCAiur.Compression.Refine.StarkVerifier.OodEval

set_option linter.unusedTactic false

/-! # The lookup constraints at the out-of-domain point (`Refine.StarkVerifier`)

`StarkVerifier::logup_steps_fold` walks a circuit's lookups in groups of `k`, keeping the
running product `P` and sum `R` of the group's messages, and folds the three coordinates of
each group's constraint into the accumulator with `α` (`logup_steps_fold_refines`, the mirror's
`logupStepsFold`). Along the walk the lookup index `j` and the group index `g` stay below
`2^16` and the remaining group size `rem` stays in `1 ..= k`, so the deployed field
comparisons `j + 1 - lcount = 0` and `rem - 1 = 0` are the mirror's `j + 1 == lcount` and
`rem == 1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (binop_add binop_sub binop_mul)

/-- The three coordinates of a triple are canonical. -/
def TripOk (t : ExtTriple) : Prop := ExtOk t.e0 ∧ ExtOk t.e1 ∧ ExtOk t.e2

theorem add_natV {a b : Nat} {v : SourceValue F}
    (e : evalBinOp .add (natV a) (natV b) = .ok v) : v = natV (a + b) := by
  rw [binop_add e]; simp

theorem add_one_natV {a : Nat} {v : SourceValue F}
    (e : evalBinOp .add (natV a) (.field 1) = .ok v) : v = natV (a + 1) := by
  rw [binop_add e]; simp

theorem sub_natV_zero {a b : Nat} (ha : Canon a) (hb : Canon b)
    (e : evalBinOp .sub (natV a) (natV b) = .ok (.field 0)) : a = b := by
  have := binop_sub e
  simp only [Value.field.injEq] at this
  exact natCast_inj ha hb (sub_eq_zero.mp this.symm)

theorem sub_natV_ne {a b : Nat} {v : SourceValue F}
    (e : evalBinOp .sub (natV a) (natV b) = .ok v) (hne : v ≠ .field 0) : a ≠ b := by
  rintro rfl
  rw [binop_sub e] at hne
  simp at hne

theorem SysLookupList.toL_eq_cons {ls : SysLookupList} {a : SysLookup} {l : List SysLookup}
    (h : ls.toL = a :: l) : ∃ rest, ls = .cons a rest ∧ rest.toL = l := by
  cases ls with
  | nil => simp [SysLookupList.toL] at h
  | cons x rest =>
    simp only [SysLookupList.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem SysLookupList.toL_eq_nil {ls : SysLookupList} (h : ls.toL = []) : ls = .nil := by
  cases ls with
  | nil => rfl
  | cons _ _ => simp [SysLookupList.toL] at h

theorem triple_mul_refines3 {a : ExtTriple} {b0 b1 b2 : ExtGl} {r : SourceValue F}
    {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::triple_mul"
      [extV a.e0, extV a.e1, extV a.e2, extV b0, extV b1, extV b2] h r h') :
    h' = h ∧ RepTriple h' (tripleMul a ⟨b0, b1, b2⟩) r :=
  triple_mul_refines (b := ⟨b0, b1, b2⟩) ev

theorem sub_one_natV_zero {a : Nat} (ha : Canon a)
    (e : evalBinOp .sub (natV a) (.field 1) = .ok (.field 0)) : a = 1 := by
  have := binop_sub e
  simp only [Value.field.injEq] at this
  exact natCast_inj ha (by unfold Canon; decide) (by simpa using (sub_eq_zero.mp this.symm))

theorem sub_one_natV_ne {a : Nat} {v : SourceValue F}
    (e : evalBinOp .sub (natV a) (.field 1) = .ok v) (hne : v ≠ .field 0) : a ≠ 1 := by
  rintro rfl
  rw [binop_sub e] at hne
  simp at hne

theorem sub_one_natV' {a : Nat} {v : SourceValue F} (ha : 1 ≤ a)
    (e : evalBinOp .sub (natV a) (.field 1) = .ok v) : v = natV (a - 1) := by
  rw [binop_sub e]
  simp [Nat.cast_sub ha]

theorem field_zero_natV : (Value.field 0 : SourceValue F) = natV 0 := by simp
theorem field_one_natV : (Value.field 1 : SourceValue F) = natV 1 := by simp
theorem field_two_natV : (Value.field 2 : SourceValue F) = natV 2 := by simp

set_option hygiene false in
/-- The steps every lookup takes: its message, its multiplicity, and the group's running
product and sum. -/
local macro "lsf_prefix" : tactic => `(tactic| (
  obtain ⟨hmk, rfl⟩ := cons_inj he
  simp only [SysLookupList.toL, List.cons.injEq] at hxs
  obtain ⟨hlk', hls'⟩ := hxs
  subst lk' ls'
  obtain ⟨av, hav, hmc, hargs⟩ := hlk
  rw [← hmk] at hav
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hav
  obtain ⟨rfl, rfl⟩ := hav
  obtain ⟨rfl, hF⟩ := logup_fingerprint_obs hns hfuel lk.args hargs ⟨rfl, g0ok⟩ ⟨rfl, g1ok⟩
    ⟨rfl, g2ok⟩ hn hc A1
  obtain ⟨hF', -⟩ := hF
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hF'
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A2.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A3.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A4.erase
  obtain ⟨rfl, hmv⟩ := eval_at_refines hns hfuel hmc hn hc A5.erase
  obtain ⟨rfl, -⟩ := hmv
  obtain ⟨rfl, hrm, -⟩ := triple_mul_refines3 (a := ⟨r0, r1, r2⟩) A6.erase
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hrm
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines A7.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A8.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines A9.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A10.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines A11.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A12.erase
  obtain ⟨rfl, hnp, -⟩ := triple_mul_refines3 (a := ⟨p0, p1, p2⟩) A13.erase
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hnp
  obtain rfl := add_one_natV A14))

set_option hygiene false in
/-- The context's rows and selectors, and the canonical counters. -/
local macro "lsf_ctx" : tactic => `(tactic| (
  have hc' := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, he, hm, hmn, hp, hpn, hs2, hs2n, hpub, hf, hlr, ht⟩ := hc'
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨g0ok, g1ok, g2ok⟩ := hgv
  have hjc : Canon j := canon_lt (by simp only [sysLookupListLen] at hj; omega)
  have hlcc : Canon lcount := canon_lt (by omega)))

section Lsf

variable {h : Heap F} {ns : SysNodeList} {ctx : EvalCtx} {fuel lcount k : Nat}
  {alpha : ExtGl} {inj bv gv : ExtTriple}
  {vn vm vmn vp vpn vs2 vs2n vpub vf vl vt : SourceValue F}

variable (h ns ctx fuel lcount k alpha inj bv gv vn vm vmn vp vpn vs2 vs2n vpub vf vl vt) in
/-- What `logup_steps_fold_obs` states of the lookups `lks`. -/
def LsfClaim (lks : SysLookupList) : Prop :=
  ∀ {acc : ExtGl} {j g rem : Nat} {p0 p1 p2 r0 r1 r2 : ExtGl} {vlks r : SourceValue F}
    {h' : Heap F} {cs : List (Call F)},
  ExtOk acc → RepSysLookupList h lks vlks → j + sysLookupListLen lks = lcount → g ≤ j →
  1 ≤ rem → rem ≤ k →
  ObsFn W "StarkVerifier::logup_steps_fold"
    [extV acc, extV alpha, vlks, natV j, natV lcount, natV g, natV rem, natV k,
      extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
      extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
      extV gv.e0, extV gv.e1, extV gv.e2, vn, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
    h r h' cs →
  h' = h ∧ RepExt h (logupStepsFold acc alpha lks j lcount g rem k ⟨p0, p1, p2⟩ ⟨r0, r1, r2⟩
    inj bv gv ns ctx fuel) r

theorem lsf_nil : LsfClaim h ns ctx fuel lcount k alpha inj bv gv vn vm vmn vp vpn vs2 vs2n vpub
    vf vl vt .nil := by
  unfold LsfClaim
  intro acc j g rem p0 p1 p2 r0 r1 r2 vlks r h' cs hacc hl _ _ _ _ ob
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::logup_steps_fold».obs ob with
    ⟨A0, rfl, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22⟩
  · exact ⟨rfl, rfl, hacc⟩
  all_goals
    obtain ⟨_, _, he, -⟩ := repList_load_cons hl A0
    simp [SysLookupList.toL] at he

/-- The last lookup of a circuit: its group closes against the next row. -/
theorem lsf_last {lk : SysLookup} {rest : SysLookupList} {acc : ExtGl} {j g rem : Nat}
    {p0 p1 p2 r0 r1 r2 : ExtGl} {vlks r : SourceValue F} {h' : Heap F} {cs : List (Call F)}
    (hns : NodesOk ns) (hfuel : sysNodeListLen ns ≤ fuel) (hn : RepSysNodeList h ns vn)
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hlc : lcount < 2 ^ 16) (_hk1 : 1 ≤ k) (_hk : k ≤ 8) (hgv : TripOk gv)
    : j + 1 = lcount →
    ExtOk acc → RepSysLookupList h (.cons lk rest) vlks →
    j + sysLookupListLen (.cons lk rest) = lcount → g ≤ j → 1 ≤ rem → rem ≤ k →
    ObsFn W "StarkVerifier::logup_steps_fold"
      [extV acc, extV alpha, vlks, natV j, natV lcount, natV g, natV rem, natV k,
        extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
        extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
        extV gv.e0, extV gv.e1, extV gv.e2, vn, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
      h r h' cs →
    h' = h ∧ RepExt h (logupStepsFold acc alpha (.cons lk rest) j lcount g rem k ⟨p0, p1, p2⟩
      ⟨r0, r1, r2⟩ inj bv gv ns ctx fuel) r := by
  intro hjl0 hacc hl hj hg hr1 hrk ob
  lsf_ctx
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::logup_steps_fold».obs ob with
    ⟨A0, -, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22⟩
  · exact absurd (repList_load_nil hl A0) (by simp [SysLookupList.toL])
  rotate_left
  · obtain rfl := add_one_natV A14
    exact absurd hjl0 (sub_natV_ne A15 A16)
  · obtain rfl := add_one_natV A14
    exact absurd hjl0 (sub_natV_ne A15 A16)
  all_goals
    rcases repList_load_inv hl A0 with ⟨-, he⟩ | ⟨lk', ls', hv, tp, hxs, he, hlk, hrest⟩
    · exact absurd he cons_ne_nil
    lsf_prefix
    have hjl : j + 1 = lcount := sub_natV_zero (a := j + 1) (canon_lt (by omega)) hlcc A15
    obtain rfl := add_natV A16
    obtain rfl := add_natV A17
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g) hs2 (canon_lt (by omega)) A18
    obtain rfl := add_one_natV A19
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 1) hs2 (canon_lt (by omega)) A20
    rw [field_two_natV] at A21
    obtain rfl := add_natV A21
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 2) hs2 (canon_lt (by omega)) A22
    rw [field_zero_natV] at A23
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := 0) hs2n (canon_lt (by omega)) A23
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A24.erase
    rw [field_one_natV] at A25
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := 1) hs2n (canon_lt (by omega)) A25
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A26.erase
    rw [field_two_natV] at A27
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := 2) hs2n (canon_lt (by omega)) A27
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines A28.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A29.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A30.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A31.erase
    obtain ⟨rfl, hcc, -⟩ := triple_mul_refines3 A32.erase
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hcc
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A33.erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines A34.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A35.erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines A36.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A37.erase
    obtain ⟨rfl, hfin⟩ := ood_fold_refines A38.erase
    refine ⟨rfl, ?_⟩
    simp only [logupStepsFold, hjl, beq_self_eq_true, ↓reduceIte]
    exact hfin

/-- The last lookup of a group: the group's constraint, and a new group. -/
theorem lsf_close {lk : SysLookup} {rest : SysLookupList} {acc : ExtGl} {j g rem : Nat}
    {p0 p1 p2 r0 r1 r2 : ExtGl} {vlks r : SourceValue F} {h' : Heap F} {cs : List (Call F)}
    (hns : NodesOk ns) (hfuel : sysNodeListLen ns ≤ fuel) (hn : RepSysNodeList h ns vn)
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hlc : lcount < 2 ^ 16) (hk1 : 1 ≤ k) (_hk : k ≤ 8) (hgv : TripOk gv)
    (ih : LsfClaim h ns ctx fuel lcount k alpha inj bv gv vn vm vmn vp vpn vs2 vs2n vpub vf vl vt rest) :
    j + 1 ≠ lcount → rem = 1 →
    ExtOk acc → RepSysLookupList h (.cons lk rest) vlks →
    j + sysLookupListLen (.cons lk rest) = lcount → g ≤ j → 1 ≤ rem → rem ≤ k →
    ObsFn W "StarkVerifier::logup_steps_fold"
      [extV acc, extV alpha, vlks, natV j, natV lcount, natV g, natV rem, natV k,
        extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
        extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
        extV gv.e0, extV gv.e1, extV gv.e2, vn, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
      h r h' cs →
    h' = h ∧ RepExt h (logupStepsFold acc alpha (.cons lk rest) j lcount g rem k ⟨p0, p1, p2⟩
      ⟨r0, r1, r2⟩ inj bv gv ns ctx fuel) r := by
  intro hjl0 hrem0 hacc hl hj hg hr1 hrk ob
  lsf_ctx
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::logup_steps_fold».obs ob with
    ⟨A0, -, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22⟩
  · exact absurd (repList_load_nil hl A0) (by simp [SysLookupList.toL])
  · obtain rfl := add_one_natV A14
    exact absurd (sub_natV_zero (a := j + 1) (canon_lt (by omega)) hlcc A15) hjl0
  rotate_left
  · exact absurd hrem0 (sub_one_natV_ne A17 A18)
  all_goals
    rcases repList_load_inv hl A0 with ⟨-, he⟩ | ⟨lk', ls', hv, tp, hxs, he, hlk, hrest⟩
    · exact absurd he cons_ne_nil
    lsf_prefix
    have hjl : j + 1 ≠ lcount := sub_natV_ne A15 A16
    obtain rfl := sub_one_natV_zero (a := rem) (canon_lt (by omega)) A17
    obtain rfl := add_natV A18
    obtain rfl := add_natV A19
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g) hs2 (canon_lt (by omega)) A20
    obtain rfl := add_one_natV A21
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 1) hs2 (canon_lt (by omega)) A22
    rw [field_two_natV] at A23
    obtain rfl := add_natV A23
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 2) hs2 (canon_lt (by omega)) A24
    rw [show (Value.field 3 : SourceValue F) = natV 3 by simp] at A25
    obtain rfl := add_natV A25
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 3) hs2 (canon_lt (by omega)) A26
    rw [show (Value.field 4 : SourceValue F) = natV 4 by simp] at A27
    obtain rfl := add_natV A27
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 4) hs2 (canon_lt (by omega)) A28
    rw [show (Value.field 5 : SourceValue F) = natV 5 by simp] at A29
    obtain rfl := add_natV A29
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 5) hs2 (canon_lt (by omega)) A30
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A31.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A32.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A33.erase
    obtain ⟨rfl, hcc, -⟩ := triple_mul_refines3 A34.erase
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hcc
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A35.erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines A36.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A37.erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines A38.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines A39.erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines A40.erase
    obtain rfl := add_one_natV A41
    obtain rfl := add_one_natV A42
    simp only [← extV_one, ← extV_zero] at A43
    simp only [sysLookupListLen] at hj
    obtain ⟨rfl, hfin⟩ := ih      (Refine.Pcs.extAdd_ok _ _) hrest (by omega) (by omega) hk1 le_rfl A43
    refine ⟨rfl, ?_⟩
    have hb : (j + 1 == lcount) = false := by simpa using hjl
    simp only [logupStepsFold, hb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact hfin

/-- A lookup inside its group. -/
theorem lsf_inner {lk : SysLookup} {rest : SysLookupList} {acc : ExtGl} {j g rem : Nat}
    {p0 p1 p2 r0 r1 r2 : ExtGl} {vlks r : SourceValue F} {h' : Heap F} {cs : List (Call F)}
    (hns : NodesOk ns) (hfuel : sysNodeListLen ns ≤ fuel) (hn : RepSysNodeList h ns vn)
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hlc : lcount < 2 ^ 16) (_hk1 : 1 ≤ k) (_hk : k ≤ 8) (hgv : TripOk gv)
    (ih : LsfClaim h ns ctx fuel lcount k alpha inj bv gv vn vm vmn vp vpn vs2 vs2n vpub vf vl vt rest) :
    j + 1 ≠ lcount → rem ≠ 1 →
    ExtOk acc → RepSysLookupList h (.cons lk rest) vlks →
    j + sysLookupListLen (.cons lk rest) = lcount → g ≤ j → 1 ≤ rem → rem ≤ k →
    ObsFn W "StarkVerifier::logup_steps_fold"
      [extV acc, extV alpha, vlks, natV j, natV lcount, natV g, natV rem, natV k,
        extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
        extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
        extV gv.e0, extV gv.e1, extV gv.e2, vn, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
      h r h' cs →
    h' = h ∧ RepExt h (logupStepsFold acc alpha (.cons lk rest) j lcount g rem k ⟨p0, p1, p2⟩
      ⟨r0, r1, r2⟩ inj bv gv ns ctx fuel) r := by
  intro hjl0 hrem0 hacc hl hj hg hr1 hrk ob
  lsf_ctx
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::logup_steps_fold».obs ob with
    ⟨A0, -, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22⟩
  · exact absurd (repList_load_nil hl A0) (by simp [SysLookupList.toL])
  · obtain rfl := add_one_natV A14
    exact absurd (sub_natV_zero (a := j + 1) (canon_lt (by omega)) hlcc A15) hjl0
  · exact absurd (sub_one_natV_zero (a := rem) (canon_lt (by omega)) A17) hrem0
  all_goals
    rcases repList_load_inv hl A0 with ⟨-, he⟩ | ⟨lk', ls', hv, tp, hxs, he, hlk, hrest⟩
    · exact absurd he cons_ne_nil
    lsf_prefix
    have hjl : j + 1 ≠ lcount := sub_natV_ne A15 A16
    have hr2 : rem ≠ 1 := sub_one_natV_ne A17 A18
    obtain rfl := add_one_natV A19
    obtain rfl := sub_one_natV' hr1 A20
    simp only [sysLookupListLen] at hj
    obtain ⟨rfl, hfin⟩ := ih hacc hrest (by omega) (by omega) (by omega) (by omega) A21
    refine ⟨rfl, ?_⟩
    have hb : (j + 1 == lcount) = false := by simpa using hjl
    have hb2 : (rem == 1) = false := by simpa using hr2
    simp only [logupStepsFold, hb, hb2, Bool.false_eq_true, ↓reduceIte]
    exact hfin
  

/-- **`StarkVerifier::logup_steps_fold`** is `logupStepsFold`. -/
theorem logup_steps_fold_obs
    (hns : NodesOk ns) (hfuel : sysNodeListLen ns ≤ fuel) (hn : RepSysNodeList h ns vn)
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hlc : lcount < 2 ^ 16) (hk1 : 1 ≤ k) (hk : k ≤ 8) (hgv : TripOk gv) :
    ∀ (lks : SysLookupList) {acc : ExtGl} {j g rem : Nat} {p0 p1 p2 r0 r1 r2 : ExtGl}
      {vlks r : SourceValue F} {h' : Heap F} {cs : List (Call F)},
    ExtOk acc → RepSysLookupList h lks vlks → j + sysLookupListLen lks = lcount → g ≤ j →
    1 ≤ rem → rem ≤ k →
    ObsFn W "StarkVerifier::logup_steps_fold"
      [extV acc, extV alpha, vlks, natV j, natV lcount, natV g, natV rem, natV k,
        extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
        extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
        extV gv.e0, extV gv.e1, extV gv.e2, vn, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
      h r h' cs →
    h' = h ∧ RepExt h (logupStepsFold acc alpha lks j lcount g rem k ⟨p0, p1, p2⟩ ⟨r0, r1, r2⟩
      inj bv gv ns ctx fuel) r
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hacc, hl, hj, hg, hr1, hrk, ob =>
    lsf_nil hacc hl hj hg hr1 hrk ob
  | .cons lk rest, acc, j, g, rem, p0, p1, p2, r0, r1, r2, vlks, r, h', cs, hacc, hl, hj, hg, hr1,
      hrk, ob => by
    by_cases hjl : j + 1 = lcount
    · exact lsf_last hns hfuel hn hc hlc hk1 hk hgv hjl hacc hl hj hg hr1 hrk ob
    · by_cases hr : rem = 1
      · exact lsf_close hns hfuel hn hc hlc hk1 hk hgv (logup_steps_fold_obs hns hfuel hn hc hlc hk1 hk hgv rest) hjl hr hacc hl hj hg hr1 hrk ob
      · exact lsf_inner hns hfuel hn hc hlc hk1 hk hgv (logup_steps_fold_obs hns hfuel hn hc hlc hk1 hk hgv rest) hjl hr hacc hl hj hg hr1 hrk ob

end Lsf

end Refine.StarkVerifier
