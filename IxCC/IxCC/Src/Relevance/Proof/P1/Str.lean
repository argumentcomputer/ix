import IxCC.Src.Relevance.Proof.P1.Delta

/-! # P1, relevance preservation: a string literal's constructor form (E9)

SrcEval reads a string literal as `String.ofByteArray (ByteArray.mk (Array.mk [b₀, …])) irr` with
each byte the tower `UInt8.ofBitVec (BitVec.ofFin (Fin.mk n irr))` (`Program.strExpand?`). Its
two kinds of marker sit at field 1 of `String.ofByteArray` and of `Fin.mk`, which
`Canonical.strProof` has dropped at every instance in constructors of two fields, so the form
is `Live` and `Whole` (`strExpand_live`): a projection out of a literal (E6) and a recursor fired
on one (F2) meet a `Live` constructor value, as they do on any other. -/

set_option autoImplicit false

namespace IxCC.Src.Relevance.Proof.P1

open IxCC.Src
open Check Check.Canonical

variable {p : Program} {ann : Ann} {ch : Checked}

/-- A constructor value of two fields, the first `Live` and `Whole`, the second the marker, where
the constructor drops field 1 at every instance, is `Live` and `Whole`. -/
theorem live_con_proof {c : CId} {ps : List Slot} {v : Value} {t : Option Term} {ρ : Env}
    {ls : Levels} (hd : DropsProof p ch c) (hv : Live p ann ch v ∧ Whole p v) :
    Live p ann ch (.con c [] ps [v, .irr t ρ ls]) ∧ Whole p (.con c [] ps [v, .irr t ρ ls]) := by
  obtain ⟨⟨sf, lv, ind, cidx, np, ty, hdc⟩, kr, cls, hkr, hcls, hdw⟩ := hd
  have hkeep : ch.keepsP c (profileOf []) 1 = false := by
    simp [Checked.keepsP, hkr, hcls, FieldClass.dropP, hdw, PropWhen.always, PropWhen.holdsP]
  refine ⟨.con ?_ ?_ ⟨?_, ?_⟩, whole_con⟩
  · intro i w hi hr
    rcases i with _ | _ | i
    · simp at hi; subst hi; exact hv.1
    · simp at hi; subst hi
      simp [ReadsField, hdc, Checked.keeps, hkeep, Value.isIrr] at hr
    · simp at hi
  · intro i w hi
    rcases i with _ | _ | i
    · simp at hi; subst hi; exact hv.2
    · simp at hi; subst hi; exact whole_irr
    · simp at hi
  · intro i w _ _ _ sf' lv' ind' cidx' np' nf' ty' hd'
    rw [hdc] at hd'
    simp only [Option.some.injEq, Decl.ctor.injEq] at hd'
    obtain ⟨-, -, -, -, -, h6, -⟩ := hd'
    simp only [List.length_cons, List.length_nil]
    omega
  · intro w hw hirr
    simp at hw; subst hw
    rw [live_not_irr hv.1] at hirr
    cases hirr

/-- A word tower is `Live` and `Whole` where the pinned `Fin.mk` drops its proof field. -/
theorem mkWord_live_of_drops
    (hfin : ∀ fin, p.known.finMk = some fin → DropsProof p ch fin)
    {w : Width} {n : Nat} {t : Value} (hm : p.mkWord? w n = some t) :
    Live p ann ch t ∧ Whole p t := by
  cases h1 : p.wordCtor? w with
  | none => simp [Program.mkWord?, h1] at hm
  | some c0 =>
    cases h2 : p.known.bitVecOfFin with
    | none => simp [Program.mkWord?, h1, h2] at hm
    | some bv =>
      cases h3 : p.known.finMk with
      | none => simp [Program.mkWord?, h1, h2, h3] at hm
      | some fin =>
        simp [Program.mkWord?, h1, h2, h3] at hm
        subst hm
        have hf := live_con_proof (ann := ann) (ps := [.val (.lit w.size)]) (t := none) (ρ := [])
          (ls := []) (hfin fin h3) ⟨.lit n, whole_lit⟩
        refine ⟨live_con_of_fields fun v hv => ?_, whole_con⟩
        simp only [List.mem_singleton] at hv
        subst hv
        refine ⟨live_con_of_fields fun v hv => ?_, whole_con⟩
        simp only [List.mem_singleton] at hv
        subst hv
        exact hf

/-- Every element of a successful `mapM` in `Option` is an image of an element of the list. -/
theorem mem_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs → ∀ b ∈ bs, ∃ a ∈ l, f a = some b
  | [], bs, h, b, hb => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    cases hb
  | a :: l, bs, h, b, hb => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b₀, hb₀, bs', hbs', rfl⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., hb₀⟩
    · obtain ⟨a', ha', hfa⟩ := mem_of_mapM_some hbs' b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hfa⟩

/-- **A string literal's constructor form**: `String.ofByteArray` (pinned, dropping its proof field,
`Canonical.strProof`) applied to a `Live` and `Whole` byte array and the marker. -/
theorem strExpand_parts (hf : Facts p ann ch) {s : String} {e : Value}
    (h : p.strExpand? s = some e) :
    ∃ cs b, p.known.stringOfByteArray = some cs ∧ e = .con cs [] [] [b, .irr none [] []] ∧
      Live p ann ch b ∧ Whole p b := by
  unfold Program.strExpand? at h
  cases hcs : p.known.stringOfByteArray with
  | none => simp [hcs] at h
  | some cs =>
    have hfin := (hf.canon.strProof cs hcs).2
    cases hb : p.strBytes? s with
    | none => simp [hcs, hb] at h
    | some b =>
      simp only [hcs, hb, Option.some.injEq] at h
      subst h
      refine ⟨cs, b, rfl, rfl, ?_⟩
      unfold Program.strBytes? at hb
      split at hb
      · rename_i cb u8 bytes _ _ hbytes
        cases harr : p.mkArray? (.val (.irr (some (.const u8 [])) [] [])) bytes with
        | none => simp [harr] at hb
        | some arr =>
          simp only [harr, Option.map_some, Option.some.injEq] at hb
          subst hb
          have hwords : ∀ x ∈ bytes, Live p ann ch x ∧ Whole p x := fun x hx => by
            obtain ⟨_, _, hx'⟩ := mem_of_mapM_some hbytes x hx
            exact mkWord_live_of_drops hfin hx'
          have hal := mkArray_live hwords harr
          refine ⟨live_con_of_fields fun y hy => ?_, whole_con⟩
          simp only [List.mem_singleton] at hy
          subst hy
          exact hal
      · cases hb

/-- **A string literal's constructor form is `Live` and `Whole`** (E9 on `Canonical.strProof`). -/
theorem strExpand_live (hf : Facts p ann ch) {s : String} {e : Value}
    (h : p.strExpand? s = some e) : Live p ann ch e ∧ Whole p e := by
  obtain ⟨cs, b, hcs, rfl, hb⟩ := strExpand_parts hf h
  exact live_con_proof (hf.canon.strProof cs hcs).1 hb

/-- A value as a projection or a recursor's major reads it (`Program.ctorForm`) keeps the facts a
forced value has. -/
theorem ctorForm_live (hf : Facts p ann ch) {v : Value}
    (h : (v.isIrr = false → Live p ann ch v) ∧ Whole p v) :
    ((p.ctorForm v).isIrr = false → Live p ann ch (p.ctorForm v)) ∧ Whole p (p.ctorForm v) := by
  cases v with
  | str t =>
    cases he : p.strExpand? t with
    | none => simp only [Program.ctorForm, he, Option.getD_none]; exact h
    | some e =>
      simp only [Program.ctorForm, he, Option.getD_some]
      have hl := strExpand_live hf he
      exact ⟨fun _ => hl.1, hl.2⟩
  | _ => exact h

end IxCC.Src.Relevance.Proof.P1
