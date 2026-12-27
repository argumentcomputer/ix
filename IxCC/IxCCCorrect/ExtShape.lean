import IxCC.Ground.ExtShape
import IxCC.Shape.Src.CheckT

/-!
# Lemma (i): a shaped result has a source-side kernel reading (`IxCC.Correct.ExtShape`)

`foValExtRPB_exists`: a value of a shape that `resShapeB` accepts at `res` has a kernel term `eo`
with `foValExtRPB … res v eo = true`. `dataRes_reads`: under the shape certificate the shape
check accepted, SrcEval's result of root 0 on `Nat` inputs is such a value whenever
`dataResShapeB` holds.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value CId Program Levels Slot)
open IxCC.Shape (Shape arrows)
open IxCC.Grounding
open IxCC.SrcShape (ValOk ValsOk ValOkT ValsOkT)

namespace ExtShape

variable {src : Program} {sc : SrcShape.Cert} {sch : ExtSchemaP} {κ : CId → KKey}
  {S : List (Shape × FoTyExtP)}

private theorem valOk_data {v : Value} {d : Nat} (h : ValOk src sc.sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (E : IxCC.Shape.DataDecl CId)
      (fl : List Shape), src.ctorForm v = .con c ls ps fs ∧ sc.datas[d]? = some E ∧ (c, fl) ∈ E.ctors ∧
      ps.length = E.params.length ∧ ValsOk src sc.sig fs fl ∧ ls = E.ls := by
  obtain ⟨c, ls, ps, fs, D, j, fl, hcf, hD, hc, hps, hls, hfs⟩ := h.data_inv_all
  exact ⟨c, ls, ps, fs, D, fl, hcf, hD, List.mem_of_getElem? hc, hps, hfs, hls⟩

private theorem valsOk_nil {fs : List Value} (h : ValsOk src sc.sig fs []) : fs = [] := by
  cases h; rfl

private theorem valsOk_one {fs : List Value} {x : Shape} (h : ValsOk src sc.sig fs [x]) :
    ∃ va, fs = [va] ∧ ValOk src sc.sig va x := by
  cases h with
  | cons ha h2 =>
    cases h2
    exact ⟨_, rfl, ha⟩

private theorem valOk_word {v : Value} {w : IxCC.Src.Width} (h : ValOk src sc.sig v (.word w)) :
    ∃ n, src.asWord? w v = some n := by
  cases h with
  | word ha _ _ => exact ⟨_, ha⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

private theorem valOk_arr {v : Value} {e : Shape} {n : Option Nat}
    (h : ValOk src sc.sig v (.arr e n)) : False := by
  cases h with
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- A list spine whose every element has a result reading at `t` has one at `List t`. -/
private theorem rpb_list_of_elems {t : FoTyExtP}
    (hN : src.known.listNil = some sch.list.nilCtor)
    (hC : src.known.listCons = some sch.list.consCtor) :
    ∀ (xs : List Value) {l : Value}, src.asList? l = some xs →
      (∀ x ∈ xs, ∃ e, foValExtRPB src sch κ t x e = true) →
      ∃ e, foValExtRPB src sch κ (.list t) l e = true
  | [], _, h, _ => by
    rcases SrcShape.asList?_inv h with ⟨c, s, rfl, hc, -⟩ | ⟨_, _, _, _, _, _, _, _, he⟩
    · rw [hN] at hc
      obtain rfl := Option.some.inj hc
      exact ⟨.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ), by simp [foValExtRPB]⟩
    · cases he
  | x :: xs, _, h, hx => by
    rcases SrcShape.asList?_inv h with ⟨_, _, _, _, he⟩ | ⟨c, s, x', tl, ys, rfl, hc, htl, he⟩
    · cases he
    · rw [hC] at hc
      obtain rfl := Option.some.inj hc
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨eh, heh⟩ := hx x (List.mem_cons_self ..)
      obtain ⟨et, het⟩ :=
        rpb_list_of_elems hN hC xs htl (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      exact ⟨.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et,
        by simp [foValExtRPB, heh, het]⟩

private theorem valsOk_two {fs : List Value} {x y : Shape} (h : ValsOk src sc.sig fs [x, y]) :
    ∃ va vb, fs = [va, vb] ∧ ValOk src sc.sig va x ∧ ValOk src sc.sig vb y := by
  cases h with
  | cons ha h2 =>
    cases h2 with
    | cons hb h3 =>
      cases h3
      exact ⟨_, _, rfl, ha, hb⟩

private theorem length_zero {ps : List Slot} (h : ps.length = 0) : ps = [] :=
  List.length_eq_zero_iff.1 h

private theorem slots_two {ps : List Slot} (h : ps.length = 2) : ∃ a b, ps = [a, b] :=
  match ps, h with
  | [a, b], _ => ⟨a, b, rfl⟩

/-- **Lemma (i), below a size bound**, over a closed set `S`. -/
theorem foValExtRPB_exists_lt (hS : S.all (resLocalB src sc sch S) = true) :
    ∀ (n : Nat) (sv : Value) (σ : Shape) (res : FoTyExtP), sizeOf sv < n → (σ, res) ∈ S →
      ValOk src sc.sig sv σ → ∃ eo, foValExtRPB src sch κ res sv eo = true
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, sv, σ, res, hn, hm, hv => by
    induction σ generalizing res with
    | nat =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl⟩ := hv.nat_inv
      exact ⟨litE k, by simp [foValExtRPB]⟩
    | natLt b =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl, -⟩ := hv.natLt_inv
      exact ⟨litE k, by simp [foValExtRPB]⟩
    | enum I =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      rename_i D
      obtain ⟨c, ls, cs, rfl, hI, hc⟩ := hv.enum_inv
      change SrcShape.lookupEnum sc.enums I = some cs at hI
      rw [hI] at hl
      cases hD : enumCtors src D with
      | none => rw [hD] at hl; simp at hl
      | some cs' =>
        rw [hD] at hl
        have hc' := of_decide_eq_true (List.all_eq_true.1 hl c hc)
        exact ⟨.const (κ c) [], by simp [foValExtRPB, hD, hc']⟩
    | inter a b iha ihb =>
      have hl := List.all_eq_true.1 hS _ hm
      have hab := hv.inter_inv
      simp only [resLocalB, Bool.or_eq_true, decide_eq_true_eq] at hl
      rcases hl with ha | hb
      · exact iha res ha hab.1
      · exact ihb res hb hab.2
    | data d =>
      have hl := List.all_eq_true.1 hS _ hm
      obtain ⟨c, ls, ps, fs, E, fl, hcf, hE, hcm, hps, hfs, hls⟩ := valOk_data hv
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      · -- an enumeration through a data entry
        rename_i D
        rw [hE] at hl
        cases hD : enumCtors src D with
        | none => rw [hD] at hl; simp at hl
        | some cs' =>
          rw [hD] at hl
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
            decide_eq_true_eq] at hl
          obtain ⟨hp, hall⟩ := hl
          obtain ⟨hfl, hc⟩ := hall _ hcm
          subst hfl
          rw [hp] at hps
          obtain rfl := length_zero hps
          obtain rfl := valsOk_nil hfs
          obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
          exact ⟨.const (κ c) [], by simp [foValExtRPB, hD, hc]⟩
      · -- a pair
        rename_i a b
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp2⟩, hall⟩ := hl
        have hce := hall _ hcm
        dsimp only at hce
        obtain ⟨hcE, hfl⟩ := hce
        subst hcE
        subst hls
        rw [hl0] at hcf
        rw [hp2] at hps
        obtain ⟨p1, p2, rfl⟩ := slots_two hps
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
        obtain ⟨va, vb, rfl, hva, hvb⟩ := valsOk_two hfs
        obtain ⟨ea, hea⟩ := foValExtRPB_exists_lt hS n va x a
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hva
        obtain ⟨eb, heb⟩ := foValExtRPB_exists_lt hS n vb y b
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvb
        exact ⟨.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb, by simp [foValExtRPB, hea, heb]⟩
      · -- a list
        rename_i t
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp1⟩, hall⟩ := hl
        have hce := hall _ hcm
        subst hls
        rw [hl0] at hcf
        rw [hp1] at hps
        obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hce
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, hfl⟩
        · obtain rfl := valsOk_nil hfs
          exact ⟨.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ),
            by simp [foValExtRPB]⟩
        · rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
          obtain ⟨vh, vt, rfl, hvh, hvt⟩ := valsOk_two hfs
          obtain ⟨eh, heh⟩ := foValExtRPB_exists_lt hS n vh x t
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hvh
          obtain ⟨et, het⟩ := foValExtRPB_exists_lt hS n vt y (.list t)
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvt
          exact ⟨.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et,
            by simp [foValExtRPB, heh, het]⟩
      · -- a `ByteArray`
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp0⟩, hall⟩ := hl
        have hce := hall _ hcm
        dsimp only at hce
        obtain ⟨hcE, hfl⟩ := hce
        subst hcE
        subst hls
        rw [hl0] at hcf
        rw [hp0] at hps
        obtain rfl := length_zero hps
        rcases fl with _ | ⟨x, _ | ⟨y, fl⟩⟩ <;> try (simp at hfl; done)
        obtain ⟨va, rfl, hva⟩ := valsOk_one hfs
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        cases x
        case arr e len =>
          exact (valOk_arr hva).elim
        case data d' =>
          obtain ⟨c2, ls2, ps2, fs2, E2, fl2, hcf2, hE2, hcm2, hps2, hfs2, hls2⟩ := valOk_data hva
          simp only [hE2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hfl
          obtain ⟨⟨hl1, hp1⟩, hall2⟩ := hfl
          have hce2 := hall2 _ hcm2
          dsimp only at hce2
          obtain ⟨hcE2, hfl2⟩ := hce2
          subst hcE2
          subst hls2
          rw [hl1] at hcf2
          rw [hp1] at hps2
          obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps2
          obtain rfl := SrcShape.con_of_ctorForm hcf2 (by simp)
          rcases fl2 with _ | ⟨y, _ | ⟨z, fl2⟩⟩ <;> try (simp at hfl2; done)
          simp only [decide_eq_true_eq] at hfl2
          obtain ⟨vl, rfl, hvl⟩ := valsOk_one hfs2
          obtain ⟨el, hel⟩ := foValExtRPB_exists_lt hS n vl y (.list (.word .w8))
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl2 hvl
          exact ⟨.app (.const (κ sch.byteArray.mkCtor) [])
            (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
              (.const (κ (sch.word .w8).ind) [])) el), by simp [foValExtRPB, hel]⟩
        all_goals simp at hfl
      · -- an `Array t` through a data entry
        rename_i t
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp1⟩, hall⟩ := hl
        have hce := hall _ hcm
        dsimp only at hce
        obtain ⟨hcE, hfl⟩ := hce
        subst hcE
        subst hls
        rw [hl0] at hcf
        rw [hp1] at hps
        obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        rcases fl with _ | ⟨y, _ | ⟨z, fl⟩⟩ <;> try (simp at hfl; done)
        simp only [decide_eq_true_eq] at hfl
        obtain ⟨vl, rfl, hvl⟩ := valsOk_one hfs
        obtain ⟨el, hel⟩ := foValExtRPB_exists_lt hS n vl y (.list t)
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl hvl
        exact ⟨.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (t.kexpr sch κ)) el,
          by simp [foValExtRPB, hel]⟩
    | word w' =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      rename_i w
      simp only [beq_iff_eq] at hl
      rw [hl] at hv
      obtain ⟨k, hk⟩ := valOk_word hv
      exact ⟨.app (.const (κ (sch.word w).ofNat) []) (.lit (.natVal k)), by simp [foValExtRPB, hk]⟩
    | arr _ _ _ => exact (valOk_arr hv).elim
    | irr | any | fn _ _ _ _ =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl

/-- **Lemma (i)**: a value of a shape `resShapeB` accepts at `res` has a source-side kernel
reading at `res`. -/
theorem foValExtRPB_exists {sv : Value} {res : FoTyExtP} {σ : Shape}
    (hσ : resShapeB src sc sch res σ = true) (hv : ValOk src sc.sig sv σ) :
    ∃ eo, foValExtRPB src sch κ res sv eo = true := by
  unfold resShapeB at hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hσ
  exact foValExtRPB_exists_lt hσ.2 (sizeOf sv + 1) sv σ res (Nat.lt_succ_self _) hσ.1 hv

/-- **Root 0's result reads at `res`**: under a shape certificate that checks, if
`dataResShapeB` holds then SrcEval's result of root 0 on `n` `Nat` inputs has a source-side
kernel reading at `res` under root 0's schema. -/
theorem dataRes_reads {res : FoTyExtP} {n : Nat} (hc : SrcShape.certOk src sc = true)
    (h : dataResShapeB src sc res n = true) {target : Ixon.Address} {root : CId}
    (hr : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch) (κ : CId → KKey)
    (ns : List Nat) (hns : ns.length = n) {k : Nat} {sv : Value}
    (hrun : IxCC.Src.run src k root (ns.map .lit) = .ok sv) :
    ∃ eo, foValExtRPB src sch κ res sv eo = true := by
  unfold dataResShapeB at h
  rw [hr] at h
  simp only [hsch] at h
  obtain ⟨⟨c, ls, σ⟩, hmem, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨rfl, rfl⟩, hσ⟩, hres⟩ := he
  subst hns
  have hinst : sc.sig.inst c [] (arrows (List.replicate ns.length .nat)
      (SrcShape.resAfter ns.length σ)) := by
    show (c, [], _) ∈ sc.insts
    rw [← hσ]
    exact hmem
  rcases SrcShape.run_ok (SrcShape.sigOk_of_cert hc) ns hinst k with ht | ⟨v, hv, hok⟩
  · rw [hrun] at ht; cases ht
  · rw [hrun] at hv
    cases hv
    exact foValExtRPB_exists hres hok

private theorem valOkT_data {v : Value} {d : Nat} (h : ValOkT src sc.sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (E : IxCC.Shape.DataDecl CId)
      (fl : List Shape), src.ctorForm v = .con c ls ps fs ∧ sc.datas[d]? = some E ∧ (c, fl) ∈ E.ctors ∧
      ps.length = E.params.length ∧ ValsOkT src sc.sig fs fl ∧ ls = E.ls := by
  obtain ⟨c, ls, ps, fs, D, j, fl, hcf, hD, hc, hps, hls, hfs⟩ := h.data_inv_all
  exact ⟨c, ls, ps, fs, D, fl, hcf, hD, List.mem_of_getElem? hc, hps, hfs, hls⟩

private theorem valsOkT_nil {fs : List Value} (h : ValsOkT src sc.sig fs []) : fs = [] := by
  cases h; rfl

private theorem valsOkT_one {fs : List Value} {x : Shape} (h : ValsOkT src sc.sig fs [x]) :
    ∃ va, fs = [va] ∧ ValOkT src sc.sig va x := by
  cases h with
  | cons ha h2 =>
    cases h2
    exact ⟨_, rfl, ha⟩

private theorem valsOkT_two {fs : List Value} {x y : Shape} (h : ValsOkT src sc.sig fs [x, y]) :
    ∃ va vb, fs = [va, vb] ∧ ValOkT src sc.sig va x ∧ ValOkT src sc.sig vb y := by
  cases h with
  | cons ha h2 =>
    cases h2 with
    | cons hb h3 =>
      cases h3
      exact ⟨_, _, rfl, ha, hb⟩

/-- **Lemma (i) on the trap-allowing judgment, below a size bound**, over a closed set `S`. -/
theorem foValExtRPB_existsT_lt (hS : S.all (resLocalB src sc sch S) = true) :
    ∀ (n : Nat) (sv : Value) (σ : Shape) (res : FoTyExtP), sizeOf sv < n → (σ, res) ∈ S →
      ValOkT src sc.sig sv σ → ∃ eo, foValExtRPB src sch κ res sv eo = true
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, sv, σ, res, hn, hm, hv => by
    induction σ generalizing res with
    | nat =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl⟩ := hv.nat_inv
      exact ⟨litE k, by simp [foValExtRPB]⟩
    | natLt b =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl, -⟩ := hv.natLt_inv
      exact ⟨litE k, by simp [foValExtRPB]⟩
    | enum I =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      rename_i D
      obtain ⟨c, ls, cs, rfl, hI, hc⟩ := hv.enum_inv
      change SrcShape.lookupEnum sc.enums I = some cs at hI
      rw [hI] at hl
      cases hD : enumCtors src D with
      | none => rw [hD] at hl; simp at hl
      | some cs' =>
        rw [hD] at hl
        have hc' := of_decide_eq_true (List.all_eq_true.1 hl c hc)
        exact ⟨.const (κ c) [], by simp [foValExtRPB, hD, hc']⟩
    | inter a b iha ihb =>
      have hl := List.all_eq_true.1 hS _ hm
      have hab := hv.inter_inv
      simp only [resLocalB, Bool.or_eq_true, decide_eq_true_eq] at hl
      rcases hl with ha | hb
      · exact iha res ha hab.1
      · exact ihb res hb hab.2
    | data d =>
      have hl := List.all_eq_true.1 hS _ hm
      obtain ⟨c, ls, ps, fs, E, fl, hcf, hE, hcm, hps, hfs, hls⟩ := valOkT_data hv
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      · -- an enumeration through a data entry
        rename_i D
        rw [hE] at hl
        cases hD : enumCtors src D with
        | none => rw [hD] at hl; simp at hl
        | some cs' =>
          rw [hD] at hl
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
            decide_eq_true_eq] at hl
          obtain ⟨hp, hall⟩ := hl
          obtain ⟨hfl, hc⟩ := hall _ hcm
          subst hfl
          rw [hp] at hps
          obtain rfl := length_zero hps
          obtain rfl := valsOkT_nil hfs
          obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
          exact ⟨.const (κ c) [], by simp [foValExtRPB, hD, hc]⟩
      · -- a pair
        rename_i a b
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp2⟩, hall⟩ := hl
        have hce := hall _ hcm
        dsimp only at hce
        obtain ⟨hcE, hfl⟩ := hce
        subst hcE
        subst hls
        rw [hl0] at hcf
        rw [hp2] at hps
        obtain ⟨p1, p2, rfl⟩ := slots_two hps
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
        obtain ⟨va, vb, rfl, hva, hvb⟩ := valsOkT_two hfs
        obtain ⟨ea, hea⟩ := foValExtRPB_existsT_lt hS n va x a
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hva
        obtain ⟨eb, heb⟩ := foValExtRPB_existsT_lt hS n vb y b
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvb
        exact ⟨.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb, by simp [foValExtRPB, hea, heb]⟩
      · -- a list
        rename_i t
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp1⟩, hall⟩ := hl
        have hce := hall _ hcm
        subst hls
        rw [hl0] at hcf
        rw [hp1] at hps
        obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hce
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, hfl⟩
        · obtain rfl := valsOkT_nil hfs
          exact ⟨.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ),
            by simp [foValExtRPB]⟩
        · rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
          obtain ⟨vh, vt, rfl, hvh, hvt⟩ := valsOkT_two hfs
          obtain ⟨eh, heh⟩ := foValExtRPB_existsT_lt hS n vh x t
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hvh
          obtain ⟨et, het⟩ := foValExtRPB_existsT_lt hS n vt y (.list t)
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvt
          exact ⟨.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et,
            by simp [foValExtRPB, heh, het]⟩
      · -- a `ByteArray`
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp0⟩, hall⟩ := hl
        have hce := hall _ hcm
        dsimp only at hce
        obtain ⟨hcE, hfl⟩ := hce
        subst hcE
        subst hls
        rw [hl0] at hcf
        rw [hp0] at hps
        obtain rfl := length_zero hps
        rcases fl with _ | ⟨x, _ | ⟨y, fl⟩⟩ <;> try (simp at hfl; done)
        obtain ⟨va, rfl, hva⟩ := valsOkT_one hfs
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        cases x
        case arr e len =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfl
          obtain ⟨⟨⟨he, hAm⟩, hLn⟩, hLc⟩ := hfl
          obtain ⟨-, xs, hxs, hxe⟩ := hva.arr_inv
          obtain ⟨c2, s, l, rfl, hc2, hl⟩ := SrcShape.asArray?_inv hxs
          rw [hAm] at hc2
          obtain rfl := Option.some.inj hc2
          obtain ⟨el, hel⟩ := rpb_list_of_elems hLn hLc xs hl fun x hx =>
            foValExtRPB_existsT_lt hS n x e (.word .w8)
              (by
                have := SrcShape.asList?_sizeOf hl x hx
                simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn
                omega) he (hxe x hx)
          exact ⟨.app (.const (κ sch.byteArray.mkCtor) [])
            (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
              (.const (κ (sch.word .w8).ind) [])) el), by simp [foValExtRPB, hel]⟩
        case data d' =>
          obtain ⟨c2, ls2, ps2, fs2, E2, fl2, hcf2, hE2, hcm2, hps2, hfs2, hls2⟩ := valOkT_data hva
          simp only [hE2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hfl
          obtain ⟨⟨hl1, hp1⟩, hall2⟩ := hfl
          have hce2 := hall2 _ hcm2
          dsimp only at hce2
          obtain ⟨hcE2, hfl2⟩ := hce2
          subst hcE2
          subst hls2
          rw [hl1] at hcf2
          rw [hp1] at hps2
          obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps2
          obtain rfl := SrcShape.con_of_ctorForm hcf2 (by simp)
          rcases fl2 with _ | ⟨y, _ | ⟨z, fl2⟩⟩ <;> try (simp at hfl2; done)
          simp only [decide_eq_true_eq] at hfl2
          obtain ⟨vl, rfl, hvl⟩ := valsOkT_one hfs2
          obtain ⟨el, hel⟩ := foValExtRPB_existsT_lt hS n vl y (.list (.word .w8))
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl2 hvl
          exact ⟨.app (.const (κ sch.byteArray.mkCtor) [])
            (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
              (.const (κ (sch.word .w8).ind) [])) el), by simp [foValExtRPB, hel]⟩
        all_goals simp at hfl
      · -- an `Array t` through a data entry
        rename_i t
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp1⟩, hall⟩ := hl
        have hce := hall _ hcm
        dsimp only at hce
        obtain ⟨hcE, hfl⟩ := hce
        subst hcE
        subst hls
        rw [hl0] at hcf
        rw [hp1] at hps
        obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps
        obtain rfl := SrcShape.con_of_ctorForm hcf (by simp)
        rcases fl with _ | ⟨y, _ | ⟨z, fl⟩⟩ <;> try (simp at hfl; done)
        simp only [decide_eq_true_eq] at hfl
        obtain ⟨vl, rfl, hvl⟩ := valsOkT_one hfs
        obtain ⟨el, hel⟩ := foValExtRPB_existsT_lt hS n vl y (.list t)
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl hvl
        exact ⟨.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (t.kexpr sch κ)) el,
          by simp [foValExtRPB, hel]⟩
    | word w' =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      rename_i w
      simp only [beq_iff_eq] at hl
      rw [hl] at hv
      obtain ⟨k, -, hk, -, -⟩ := hv.word_inv
      exact ⟨.app (.const (κ (sch.word w).ofNat) []) (.lit (.natVal k)), by simp [foValExtRPB, hk]⟩
    | arr e len _ =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp only [resLocalB, Bool.false_eq_true] at hl
      rename_i t
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
      obtain ⟨⟨⟨he, hAm⟩, hLn⟩, hLc⟩ := hl
      obtain ⟨-, xs, hxs, hxe⟩ := hv.arr_inv
      obtain ⟨c2, s, l, rfl, hc2, hl⟩ := SrcShape.asArray?_inv hxs
      rw [hAm] at hc2
      obtain rfl := Option.some.inj hc2
      obtain ⟨el, hel⟩ := rpb_list_of_elems hLn hLc xs hl fun x hx =>
        foValExtRPB_existsT_lt hS n x e t
          (by
            have := SrcShape.asList?_sizeOf hl x hx
            simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn
            omega) he (hxe x hx)
      exact ⟨.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (t.kexpr sch κ)) el,
        by simp [foValExtRPB, hel]⟩
    | irr | any | fn _ _ _ _ =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl

/-- **Lemma (i) on the trap-allowing judgment**: a value of a shape `resShapeB` accepts at `res`
has a source-side kernel reading at `res`. -/
theorem foValExtRPB_existsT {sv : Value} {res : FoTyExtP} {σ : Shape}
    (hσ : resShapeB src sc sch res σ = true) (hv : ValOkT src sc.sig sv σ) :
    ∃ eo, foValExtRPB src sch κ res sv eo = true := by
  unfold resShapeB at hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hσ
  exact foValExtRPB_existsT_lt hσ.2 (sizeOf sv + 1) sv σ res (Nat.lt_succ_self _) hσ.1 hv

/-- **Root 0's result reads at `res`, trap-allowing judgment**: under a certificate that
`certOkT` accepts, if `dataResShapeB` holds then a value SrcEval returns for root 0 on `n` `Nat`
inputs has a source-side kernel reading at `res` under root 0's schema. -/
theorem dataRes_readsT {res : FoTyExtP} {n : Nat} (hc : SrcShape.certOkT src sc = true)
    (h : dataResShapeB src sc res n = true) {target : Ixon.Address} {root : CId}
    (hr : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch) (κ : CId → KKey)
    (ns : List Nat) (hns : ns.length = n) {k : Nat} {sv : Value}
    (hrun : IxCC.Src.run src k root (ns.map .lit) = .ok sv) :
    ∃ eo, foValExtRPB src sch κ res sv eo = true := by
  unfold dataResShapeB at h
  rw [hr] at h
  simp only [hsch] at h
  obtain ⟨⟨c, ls, σ⟩, hmem, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨rfl, rfl⟩, hσ⟩, hres⟩ := he
  subst hns
  have hinst : sc.sig.inst c [] (arrows (List.replicate ns.length .nat)
      (SrcShape.resAfter ns.length σ)) := by
    show (c, [], _) ∈ sc.insts
    rw [← hσ]
    exact hmem
  rcases SrcShape.run_okT (SrcShape.sigOkT_of_certT hc) ns hinst k with ht | ht | ⟨v, hv, hok⟩
  · rw [hrun] at ht; cases ht
  · rw [hrun] at ht; cases ht
  · rw [hrun] at hv
    cases hv
    exact foValExtRPB_existsT hres hok

end ExtShape

end IxCC.Correct
