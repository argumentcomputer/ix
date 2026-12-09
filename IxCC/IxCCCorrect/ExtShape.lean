import IxCC.Ground.ExtShape

/-!
# Lemma (i): a shaped result has a source-side kernel reading (`IxCC.Correct.ExtShape`)

`foValExtPB_exists`: a value of a shape that `resShapeB` accepts at `res` has a kernel term `eo`
with `foValExtPB … res v eo = true`. `dataRes_reads`: under the shape certificate the shape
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
      (fl : List Shape), v = .con c ls ps fs ∧ sc.datas[d]? = some E ∧ (c, fl) ∈ E.ctors ∧
      ps.length = E.params.length ∧ ValsOk src sc.sig fs fl ∧ ls = E.ls := by
  cases h with
  | data hD hc hps hfs hls =>
    exact ⟨_, _, _, _, _, _, rfl, hD, List.mem_of_getElem? hc, hps, hfs, hls⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

private theorem valsOk_nil {fs : List Value} (h : ValsOk src sc.sig fs []) : fs = [] := by
  cases h; rfl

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
theorem foValExtPB_exists_lt (hS : S.all (resLocalB src sc sch S) = true) :
    ∀ (n : Nat) (sv : Value) (σ : Shape) (res : FoTyExtP), sizeOf sv < n → (σ, res) ∈ S →
      ValOk src sc.sig sv σ → ∃ eo, foValExtPB src sch κ res sv eo = true
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, sv, σ, res, hn, hm, hv => by
    induction σ generalizing res with
    | nat =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl⟩ := hv.nat_inv
      exact ⟨litE k, by simp [foValExtPB]⟩
    | natLt b =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl, -⟩ := hv.natLt_inv
      exact ⟨litE k, by simp [foValExtPB]⟩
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
        exact ⟨.const (κ c) [], by simp [foValExtPB, hD, hc']⟩
    | inter a b iha ihb =>
      have hl := List.all_eq_true.1 hS _ hm
      have hab := hv.inter_inv
      simp only [resLocalB, Bool.or_eq_true, decide_eq_true_eq] at hl
      rcases hl with ha | hb
      · exact iha res ha hab.1
      · exact ihb res hb hab.2
    | data d =>
      have hl := List.all_eq_true.1 hS _ hm
      obtain ⟨c, ls, ps, fs, E, fl, rfl, hE, hcm, hps, hfs, hls⟩ := valOk_data hv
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
          exact ⟨.const (κ c) [], by simp [foValExtPB, hD, hc]⟩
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
        rw [hl0]
        rw [hp2] at hps
        obtain ⟨p1, p2, rfl⟩ := slots_two hps
        rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
        obtain ⟨va, vb, rfl, hva, hvb⟩ := valsOk_two hfs
        obtain ⟨ea, hea⟩ := foValExtPB_exists_lt hS n va x a
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hva
        obtain ⟨eb, heb⟩ := foValExtPB_exists_lt hS n vb y b
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvb
        exact ⟨.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb, by simp [foValExtPB, hea, heb]⟩
      · -- a list
        rename_i t
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp1⟩, hall⟩ := hl
        have hce := hall _ hcm
        subst hls
        rw [hl0]
        rw [hp1] at hps
        obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hce
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, hfl⟩
        · obtain rfl := valsOk_nil hfs
          exact ⟨.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ),
            by simp [foValExtPB]⟩
        · rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
          obtain ⟨vh, vt, rfl, hvh, hvt⟩ := valsOk_two hfs
          obtain ⟨eh, heh⟩ := foValExtPB_exists_lt hS n vh x t
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hvh
          obtain ⟨et, het⟩ := foValExtPB_exists_lt hS n vt y (.list t)
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvt
          exact ⟨.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et,
            by simp [foValExtPB, heh, het]⟩
    | irr | any | fn _ _ _ _ | arr _ _ _ | word _ =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl

/-- **Lemma (i)**: a value of a shape `resShapeB` accepts at `res` has a source-side kernel
reading at `res`. -/
theorem foValExtPB_exists {sv : Value} {res : FoTyExtP} {σ : Shape}
    (hσ : resShapeB src sc sch res σ = true) (hv : ValOk src sc.sig sv σ) :
    ∃ eo, foValExtPB src sch κ res sv eo = true := by
  unfold resShapeB at hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hσ
  exact foValExtPB_exists_lt hσ.2 (sizeOf sv + 1) sv σ res (Nat.lt_succ_self _) hσ.1 hv

/-- **Root 0's result reads at `res`**: under a shape certificate that checks, if
`dataResShapeB` holds then SrcEval's result of root 0 on `n` `Nat` inputs has a source-side
kernel reading at `res` under root 0's schema. -/
theorem dataRes_reads {res : FoTyExtP} {n : Nat} (hc : SrcShape.certOk src sc = true)
    (h : dataResShapeB src sc res n = true) {target : Ixon.Address} {root : CId}
    (hr : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch) (κ : CId → KKey)
    (ns : List Nat) (hns : ns.length = n) {k : Nat} {sv : Value}
    (hrun : IxCC.Src.run src k root (ns.map .lit) = .ok sv) :
    ∃ eo, foValExtPB src sch κ res sv eo = true := by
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
    exact foValExtPB_exists hres hok

private theorem valOkT_data {v : Value} {d : Nat} (h : ValOkT src sc.sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (E : IxCC.Shape.DataDecl CId)
      (fl : List Shape), v = .con c ls ps fs ∧ sc.datas[d]? = some E ∧ (c, fl) ∈ E.ctors ∧
      ps.length = E.params.length ∧ ValsOkT src sc.sig fs fl ∧ ls = E.ls := by
  cases h with
  | data hD hc hps hfs hls =>
    exact ⟨_, _, _, _, _, _, rfl, hD, List.mem_of_getElem? hc, hps, hfs, hls⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

private theorem valsOkT_nil {fs : List Value} (h : ValsOkT src sc.sig fs []) : fs = [] := by
  cases h; rfl

private theorem valsOkT_two {fs : List Value} {x y : Shape} (h : ValsOkT src sc.sig fs [x, y]) :
    ∃ va vb, fs = [va, vb] ∧ ValOkT src sc.sig va x ∧ ValOkT src sc.sig vb y := by
  cases h with
  | cons ha h2 =>
    cases h2 with
    | cons hb h3 =>
      cases h3
      exact ⟨_, _, rfl, ha, hb⟩

/-- **Lemma (i) on the trap-allowing judgment, below a size bound**, over a closed set `S`. -/
theorem foValExtPB_existsT_lt (hS : S.all (resLocalB src sc sch S) = true) :
    ∀ (n : Nat) (sv : Value) (σ : Shape) (res : FoTyExtP), sizeOf sv < n → (σ, res) ∈ S →
      ValOkT src sc.sig sv σ → ∃ eo, foValExtPB src sch κ res sv eo = true
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, sv, σ, res, hn, hm, hv => by
    induction σ generalizing res with
    | nat =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl⟩ := hv.nat_inv
      exact ⟨litE k, by simp [foValExtPB]⟩
    | natLt b =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl
      obtain ⟨k, rfl, -⟩ := hv.natLt_inv
      exact ⟨litE k, by simp [foValExtPB]⟩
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
        exact ⟨.const (κ c) [], by simp [foValExtPB, hD, hc']⟩
    | inter a b iha ihb =>
      have hl := List.all_eq_true.1 hS _ hm
      have hab := hv.inter_inv
      simp only [resLocalB, Bool.or_eq_true, decide_eq_true_eq] at hl
      rcases hl with ha | hb
      · exact iha res ha hab.1
      · exact ihb res hb hab.2
    | data d =>
      have hl := List.all_eq_true.1 hS _ hm
      obtain ⟨c, ls, ps, fs, E, fl, rfl, hE, hcm, hps, hfs, hls⟩ := valOkT_data hv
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
          exact ⟨.const (κ c) [], by simp [foValExtPB, hD, hc]⟩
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
        rw [hl0]
        rw [hp2] at hps
        obtain ⟨p1, p2, rfl⟩ := slots_two hps
        rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
        obtain ⟨va, vb, rfl, hva, hvb⟩ := valsOkT_two hfs
        obtain ⟨ea, hea⟩ := foValExtPB_existsT_lt hS n va x a
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hva
        obtain ⟨eb, heb⟩ := foValExtPB_existsT_lt hS n vb y b
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvb
        exact ⟨.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb, by simp [foValExtPB, hea, heb]⟩
      · -- a list
        rename_i t
        rw [hE] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
        obtain ⟨⟨hl0, hp1⟩, hall⟩ := hl
        have hce := hall _ hcm
        subst hls
        rw [hl0]
        rw [hp1] at hps
        obtain ⟨p1, rfl⟩ := List.length_eq_one_iff.1 hps
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hce
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, hfl⟩
        · obtain rfl := valsOkT_nil hfs
          exact ⟨.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ),
            by simp [foValExtPB]⟩
        · rcases fl with _ | ⟨x, _ | ⟨y, _ | ⟨z, fl⟩⟩⟩ <;> try (simp at hfl; done)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
          obtain ⟨vh, vt, rfl, hvh, hvt⟩ := valsOkT_two hfs
          obtain ⟨eh, heh⟩ := foValExtPB_existsT_lt hS n vh x t
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.1 hvh
          obtain ⟨et, het⟩ := foValExtPB_existsT_lt hS n vt y (.list t)
            (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hfl.2 hvt
          exact ⟨.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et,
            by simp [foValExtPB, heh, het]⟩
    | irr | any | fn _ _ _ _ | arr _ _ _ | word _ =>
      have hl := List.all_eq_true.1 hS _ hm
      cases res <;> simp [resLocalB] at hl

/-- **Lemma (i) on the trap-allowing judgment**: a value of a shape `resShapeB` accepts at `res`
has a source-side kernel reading at `res`. -/
theorem foValExtPB_existsT {sv : Value} {res : FoTyExtP} {σ : Shape}
    (hσ : resShapeB src sc sch res σ = true) (hv : ValOkT src sc.sig sv σ) :
    ∃ eo, foValExtPB src sch κ res sv eo = true := by
  unfold resShapeB at hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hσ
  exact foValExtPB_existsT_lt hσ.2 (sizeOf sv + 1) sv σ res (Nat.lt_succ_self _) hσ.1 hv

/-- **Root 0's result reads at `res`, trap-allowing judgment**: under a certificate that
`certOkT` accepts, if `dataResShapeB` holds then a value SrcEval returns for root 0 on `n` `Nat`
inputs has a source-side kernel reading at `res` under root 0's schema. -/
theorem dataRes_readsT {res : FoTyExtP} {n : Nat} (hc : SrcShape.certOkT src sc = true)
    (h : dataResShapeB src sc res n = true) {target : Ixon.Address} {root : CId}
    (hr : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch) (κ : CId → KKey)
    (ns : List Nat) (hns : ns.length = n) {k : Nat} {sv : Value}
    (hrun : IxCC.Src.run src k root (ns.map .lit) = .ok sv) :
    ∃ eo, foValExtPB src sch κ res sv eo = true := by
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
    exact foValExtPB_existsT hres hok

end ExtShape

end IxCC.Correct
