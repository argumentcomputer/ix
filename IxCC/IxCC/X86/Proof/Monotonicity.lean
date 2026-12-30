import IxCC.X86.Proof.LabelSet
import IxCC.X86.Spec.Bisim

/-!
# Label Monotonicity & Byte-Exact Slicing (`IxCC.X86.Proof.Monotonicity`)

Port of Kraken's `Kraken/X64/Monotonicity.lean` (MIT License, Copyright (c) 2026
AeneasVerif; see `IxCC/IxCC/X86/Proof/NOTICE`) grounded directly in `IxCC.X86`
encoded machine code (`IxMP.mixedStep`, `ByteEval.step`, `Spec.specStep`).
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.IxMP

/-! ## 1. Label-Environment Subsets Under Append & Slicing -/

private theorem findIdx?_append_left {α : Type} (p : α → Bool) {xs ys : List α} {k : Nat}
    (hk : xs.findIdx? p = some k) : (xs ++ ys).findIdx? p = some k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      simp only [List.cons_append, List.findIdx?_cons] at hk ⊢
      cases hx : p x
      · simp only [hx] at hk ⊢
        cases hxs : xs.findIdx? p with
        | none => simp [hxs] at hk
        | some k' =>
            rw [hxs] at hk
            rw [ih hxs]
            exact hk
      · simp only [hx] at hk ⊢
        exact hk

private theorem findIdx?_append_right {α : Type} (p : α → Bool) {xs ys : List α} {k : Nat}
    (hnone : xs.findIdx? p = none) (hk : ys.findIdx? p = some k) :
    (xs ++ ys).findIdx? p = some (xs.length + k) := by
  induction xs with
  | nil => simpa using hk
  | cons x xs ih =>
      simp only [List.findIdx?_cons] at hnone
      cases hx : p x
      · rw [hx] at hnone
        have hxs : xs.findIdx? p = none := by
          cases h : xs.findIdx? p with
          | none => rfl
          | some j => simp [h] at hnone
        simp only [List.cons_append, List.findIdx?_cons, hx, List.length_cons]
        rw [ih hxs]
        change some ((xs.length + k) + 1) = some (xs.length + 1 + k)
        congr 1; omega
      · simp [hx] at hnone

private theorem findIdx?_eq_none_of_not_mem_labels {p : AsmProgram} {lbl : Label}
    (hnot : lbl ∉ p.labels) : p.findIdx? (AsmDirective.isLabel lbl) = none := by
  cases h : p.findIdx? (AsmDirective.isLabel lbl) with
  | none => rfl
  | some k =>
      have hany : p.any (AsmDirective.isLabel lbl) = true := by
        rw [← List.findIdx?_isSome, h]; rfl
      obtain ⟨d, hd, his⟩ := List.any_eq_true.mp hany
      cases d with
      | label l' =>
          simp only [AsmDirective.isLabel, beq_iff_eq] at his
          subst his
          exact absurd (AsmProgram.mem_labels_iff.mpr hd) hnot
      | _ => simp [AsmDirective.isLabel] at his

private theorem findIdx?_lt_length {α : Type} {p : α → Bool} {xs : List α} {k : Nat}
    (h : xs.findIdx? p = some k) : k < xs.length := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.findIdx?_cons] at h
      cases hx : p x <;> simp [hx] at h
      · obtain ⟨k', hk', rfl⟩ := h
        have := ih hk'
        simp only [List.length_cons]; omega
      · subst h; simp

theorem labels_append_left_subset (p₁ p₂ : AsmProgram) [l : Layout (p₁ ++ p₂)] :
    @Layout.toLabels p₁ (l.take p₁) ⊆ Layout.toLabels (p₁ ++ p₂) := by
  intro lbl a ha
  unfold Layout.toLabels at ha ⊢
  simp only [Option.map_eq_some_iff] at ha ⊢
  obtain ⟨k, hk, rfl⟩ := ha
  have hlt := findIdx?_lt_length hk
  refine ⟨k, findIdx?_append_left _ hk, ?_⟩
  exact (Layout.addrOf_take p₁ p₂ (Nat.le_of_lt hlt)).symm

theorem labels_append_right_subset (p₁ p₂ : AsmProgram) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Layout.toLabels p₂ (l.toLayout.drop p₁) ⊆ Layout.toLabels (p₁ ++ p₂) := by
  intro lbl a ha
  unfold Layout.toLabels at ha ⊢
  simp only [Option.map_eq_some_iff] at ha ⊢
  obtain ⟨k, hk, rfl⟩ := ha
  have hmem₂ : lbl ∈ p₂.labels := by
    have hany : p₂.any (AsmDirective.isLabel lbl) = true := by
      rw [← List.findIdx?_isSome, hk]; rfl
    obtain ⟨d, hd, his⟩ := List.any_eq_true.mp hany
    cases d with
    | label l' =>
        simp only [AsmDirective.isLabel, beq_iff_eq] at his
        subst his; exact AsmProgram.mem_labels_iff.mpr hd
    | _ => simp [AsmDirective.isLabel] at his
  have hnot₁ : lbl ∉ p₁.labels := by
    have hu := l.unique_labels
    rw [AsmProgram.labels_append, List.nodup_append] at hu
    intro h1
    exact hu.2.2 lbl h1 lbl hmem₂ rfl
  have hnone₁ := findIdx?_eq_none_of_not_mem_labels hnot₁
  refine ⟨p₁.length + k, findIdx?_append_right _ hnone₁ hk, ?_⟩
  exact (Layout.addrOf_drop p₁ p₂ k).symm

theorem labels_slice_subset (pre sub post : AsmProgram)
    [l : WellFormedLayout ((pre ++ sub) ++ post)] :
    @Layout.toLabels sub ((l.take (pre ++ sub)).toLayout.drop pre) ⊆
      Layout.toLabels ((pre ++ sub) ++ post) := by
  letI l_ps : WellFormedLayout (pre ++ sub) := l.take (pre ++ sub)
  exact Labels.subset_trans
    (labels_append_right_subset pre sub (l := l_ps))
    (labels_append_left_subset (pre ++ sub) post (l := l.toLayout))

/-! ## 2. Encoding Monotonicity & Byte-Exact Slicing -/

theorem AsmDirective.encodeWith_mono {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
    (d : AsmDirective) (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome = true) (curAddr : Word) :
    d.encodeWith L₁ curAddr = d.encodeWith L₂ curAddr := by
  cases d with
  | flat _ | label _ | nopPad _ | rawBytes _ => rfl
  | jmp t =>
      simp only [encodeWith]
      rw [Labels.label!_mono hL (hb t List.mem_cons_self)]
  | jcc c t =>
      simp only [encodeWith]
      rw [Labels.label!_mono hL (hb t List.mem_cons_self)]
  | call t =>
      simp only [encodeWith]
      rw [Labels.label!_mono hL (hb t List.mem_cons_self)]

theorem AsmProgram.encodeFrom_mono {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
    (p : AsmProgram) (hb : ∀ l ∈ p.usedLabels, (L₁.label? l).isSome = true) (curAddr : Word) :
    AsmProgram.encodeFrom L₁ curAddr p = AsmProgram.encodeFrom L₂ curAddr p := by
  induction p generalizing curAddr with
  | nil => rfl
  | cons d rest ih =>
      simp only [AsmProgram.encodeFrom]
      have hd : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome = true :=
        fun l hl => hb l (List.mem_append_left _ hl)
      have hrest : ∀ l ∈ AsmProgram.usedLabels rest, (L₁.label? l).isSome = true :=
        fun l hl => hb l (List.mem_append_right _ hl)
      rw [AsmDirective.encodeWith_mono hL d hd curAddr, ih hrest]

theorem encodeBytes_slice (pre sub post : AsmProgram)
    [l : WellFormedLayout ((pre ++ sub) ++ post)] (hclosed : sub.LabelClosed) :
    letI : WellFormedLayout sub := (l.take (pre ++ sub)).drop pre
    ∃ (preBytes postBytes : List UInt8),
      preBytes.length = pre.byteSize ∧
      (Layout.encodeBytes ((pre ++ sub) ++ post)).data.toList =
        preBytes ++ (Layout.encodeBytes sub).data.toList ++ postBytes := by
  letI l_ps : WellFormedLayout (pre ++ sub) := l.take (pre ++ sub)
  letI l_sub : WellFormedLayout sub := l_ps.drop pre
  have hsubL : @Layout.toLabels sub l_sub.toLayout ⊆ Layout.toLabels ((pre ++ sub) ++ post) :=
    labels_slice_subset pre sub post
  have hb : ∀ lbl ∈ sub.usedLabels, ((@Layout.toLabels sub l_sub.toLayout).label? lbl).isSome = true :=
    fun lbl hlbl => Layout.label?_isSome_of_mem (hclosed lbl hlbl)
  refine ⟨AsmProgram.encodeFrom (Layout.toLabels ((pre ++ sub) ++ post)) l.start pre,
    AsmProgram.encodeFrom (Layout.toLabels ((pre ++ sub) ++ post))
      (l.start + UInt64.ofNat (pre ++ sub).byteSize) post,
    AsmProgram.encodeFrom_length _ _ pre, ?_⟩
  change AsmProgram.encodeFrom (Layout.toLabels ((pre ++ sub) ++ post)) l.start ((pre ++ sub) ++ post) =
    _ ++ AsmProgram.encodeFrom (@Layout.toLabels sub l_sub.toLayout) l_sub.start sub ++ _
  rw [AsmProgram.encodeFrom_append, AsmProgram.encodeFrom_append]
  have hstart : l.start + UInt64.ofNat pre.byteSize = l_sub.start := rfl
  rw [hstart, AsmProgram.encodeFrom_mono hsubL sub hb l_sub.start]

/-! ## 3. Machine-Code Step Invariance Under Slicing (`mixedStep_of_slice`) -/

def AsmDirective.isExecutable : AsmDirective → Bool
  | .flat _ | .jmp _ | .jcc _ _ | .call _ => true
  | .label _ | .nopPad _ | .rawBytes _ => false

def AsmDirective.headFlatInstr (L : Labels) (curAddr : Word) : AsmDirective → Option FlatInstr
  | .flat ins => some ins
  | .jmp t => some (.scalar Op.jmpRel32 [.imm (AsmDirective.rel32Word (curAddr + 5) (@Labels.label! L t))])
  | .jcc c t => some (.scalar (Op.jccRel32 c) [.imm (AsmDirective.rel32Word (curAddr + 6) (@Labels.label! L t))])
  | .call t => some (.scalar Op.callRel32 [.imm (AsmDirective.rel32Word (curAddr + 5) (@Labels.label! L t))])
  | .label _ | .nopPad _ | .rawBytes _ => none

private theorem signExtend32_toUInt32 (d : Imm32) : (signExtend32 d).toUInt32 = d := by
  unfold signExtend32
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : d < 0x80000000
  · rw [ite_eq_left hlt]
    simp [hi]
  · rw [ite_eq_right hlt]
    simp [hi]

private theorem imm32_norm_signExtend32 (d : Imm32) :
    ImmKind.imm32.norm (signExtend32 d) = signExtend32 d := by
  simp [ImmKind.norm, signExtend32_toUInt32]

private theorem op_jmpRel32_valid (d : Imm32) :
    (FlatInstr.scalar Op.jmpRel32 [.imm (signExtend32 d)]).valid = true := by
  have hmem : Op.rows.contains Op.jmpRel32 = true := by decide +kernel
  change (Op.rows.contains Op.jmpRel32 && Op.jmpRel32.argsOk [.imm (signExtend32 d)]) = true
  rw [hmem]
  simp [Op.argsOk, slotsAccept, Op.jmpRel32, desc, Table.jmpDesc, Table.relSlot,
    ArgKind.accepts, imm32_norm_signExtend32]

private theorem op_callRel32_valid (d : Imm32) :
    (FlatInstr.scalar Op.callRel32 [.imm (signExtend32 d)]).valid = true := by
  have hmem : Op.rows.contains Op.callRel32 = true := by decide +kernel
  change (Op.rows.contains Op.callRel32 && Op.callRel32.argsOk [.imm (signExtend32 d)]) = true
  rw [hmem]
  simp [Op.argsOk, slotsAccept, Op.callRel32, desc, Table.callDesc, Table.relSlot,
    ArgKind.accepts, imm32_norm_signExtend32]

private theorem op_jccRel32_in_rows (c : Condition) :
    Op.rows.contains (Op.jccRel32 c) = true := by
  cases c <;> decide +kernel

private theorem op_jccRel32_valid (c : Condition) (d : Imm32) :
    (FlatInstr.scalar (Op.jccRel32 c) [.imm (signExtend32 d)]).valid = true := by
  change (Op.rows.contains (Op.jccRel32 c) && (Op.jccRel32 c).argsOk [.imm (signExtend32 d)]) = true
  rw [op_jccRel32_in_rows c]
  simp [Op.argsOk, slotsAccept, Op.jccRel32, desc, Table.jccDesc, Table.relSlot,
    ArgKind.accepts, imm32_norm_signExtend32]

theorem AsmDirective.headFlatInstr_spec {L : Labels} {curAddr : Word} {d : AsmDirective}
    (hexec : d.isExecutable = true) (hvalid : d.valid = true) :
    ∃ (ins : FlatInstr) (rem : List UInt8),
      d.headFlatInstr L curAddr = some ins ∧
      ins.valid = true ∧
      d.encodeWith L curAddr = ins.encode ++ rem := by
  cases d with
  | flat ins =>
      exact ⟨ins, [], rfl, hvalid, (List.append_nil _).symm⟩
  | jmp t =>
      exact ⟨_, [], rfl, op_jmpRel32_valid _, (List.append_nil _).symm⟩
  | jcc c t =>
      exact ⟨_, [], rfl, op_jccRel32_valid c _, (List.append_nil _).symm⟩
  | call t =>
      exact ⟨_, [], rfl, op_callRel32_valid _, (List.append_nil _).symm⟩
  | nopPad _ => simp [isExecutable] at hexec
  | label _ => simp [isExecutable] at hexec
  | rawBytes _ => simp [isExecutable] at hexec

private theorem encodeFrom_split_at (L : Labels) (start : Word) (p : AsmProgram)
    {k : Nat} {d : AsmDirective} (hd : p[k]? = some d) :
    AsmProgram.encodeFrom L start p =
      AsmProgram.encodeFrom L start (p.take k) ++
      d.encodeWith L (start + UInt64.ofNat (p.offsetOf k)) ++
      AsmProgram.encodeFrom L (start + UInt64.ofNat (p.offsetOf k) + UInt64.ofNat d.byteLen) (p.drop (k + 1)) := by
  have hlt : k < p.length := (List.getElem?_eq_some_iff.mp hd).1
  have hp : p = p.take k ++ (d :: p.drop (k + 1)) := by
    have hget : p[k]'hlt = d := (List.getElem?_eq_some_iff.mp hd).2
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  calc AsmProgram.encodeFrom L start p
      = AsmProgram.encodeFrom L start (p.take k ++ (d :: p.drop (k + 1))) := congrArg _ hp
    _ = AsmProgram.encodeFrom L start (p.take k) ++
        d.encodeWith L (start + UInt64.ofNat (p.offsetOf k)) ++
        AsmProgram.encodeFrom L (start + UInt64.ofNat (p.offsetOf k) + UInt64.ofNat d.byteLen) (p.drop (k + 1)) := by
          rw [AsmProgram.encodeFrom_append, AsmProgram.encodeFrom, List.append_assoc]; rfl

private theorem offset_sub_start {start : Word} {off : Nat} (hlt : off < 2 ^ 64) :
    ((start + UInt64.ofNat off) - start).toNat = off := by
  have hsub : (start + UInt64.ofNat off) - start = UInt64.ofNat off := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    grind
  rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

theorem mixedStep_at_directive (p : AsmProgram) [l : WellFormedLayout p]
    {k : Nat} {d : AsmDirective} (hd : p[k]? = some d)
    (hexec : d.isExecutable = true) (hvalid : d.valid = true)
    (st : Avx512State) (hrip : st.rip = Layout.addrOf p k) :
    ∃ ins : FlatInstr,
      d.headFlatInstr (Layout.toLabels p) (Layout.addrOf p k) = some ins ∧
      mixedStep (Layout.encodeBytes p) l.start st = execFlat ins ins.encode.length st := by
  obtain ⟨ins, rem, hhead, hinsValid, henc⟩ :=
    AsmDirective.headFlatInstr_spec (L := Layout.toLabels p) (curAddr := Layout.addrOf p k) hexec hvalid
  refine ⟨ins, hhead, ?_⟩
  have hsplit := encodeFrom_split_at (Layout.toLabels p) l.start p hd
  have hpreLen : (AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k)).length = p.offsetOf k :=
    AsmProgram.encodeFrom_length _ _ (p.take k)
  have hoffLt : p.offsetOf k < 2 ^ 64 := by
    have := AsmProgram.offsetOf_le_byteSize p k
    have := l.size_lt
    omega
  have hoff : (st.rip - l.start).toNat = (AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k)).length := by
    rw [hrip, Layout.addrOf, offset_sub_start hoffLt, hpreLen]
  have hlist : AsmProgram.encodeFrom (Layout.toLabels p) l.start p =
      AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k) ++ ins.encode ++
        (rem ++ AsmProgram.encodeFrom (Layout.toLabels p)
          (l.start + UInt64.ofNat (p.offsetOf k) + UInt64.ofNat d.byteLen) (p.drop (k + 1))) := by
    rw [hsplit]
    change AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k) ++
      d.encodeWith (Layout.toLabels p) (Layout.addrOf p k) ++ _ = _
    rw [henc]
    simp only [List.append_assoc]
  have hbytes : Layout.encodeBytes p =
      ⟨(AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k) ++ ins.encode ++
        (rem ++ AsmProgram.encodeFrom (Layout.toLabels p)
          (l.start + UInt64.ofNat (p.offsetOf k) + UInt64.ofNat d.byteLen) (p.drop (k + 1)))).toArray⟩ := by
    unfold Layout.encodeBytes
    rw [hlist]
  unfold mixedStep
  dsimp only
  rw [hoff, hbytes, decodeMixedAt_prefix _ _ ins hinsValid]

theorem mixedStep_of_slice (pre sub post : AsmProgram)
    [l : WellFormedLayout ((pre ++ sub) ++ post)] (hclosed : sub.LabelClosed)
    {k : Nat} {d : AsmDirective} (hd : sub[k]? = some d)
    (hexec : d.isExecutable = true) (hvalid : d.valid = true)
    (st : Avx512State)
    (hrip : st.rip = @Layout.addrOf sub ((l.take (pre ++ sub)).toLayout.drop pre) k) :
    letI l_sub : WellFormedLayout sub := (l.take (pre ++ sub)).drop pre
    mixedStep (Layout.encodeBytes ((pre ++ sub) ++ post)) l.start st =
      mixedStep (@Layout.encodeBytes sub l_sub.toLayout) l_sub.start st := by
  letI l_ps : WellFormedLayout (pre ++ sub) := l.take (pre ++ sub)
  letI l_sub : WellFormedLayout sub := l_ps.drop pre
  have hlt : k < sub.length := (List.getElem?_eq_some_iff.mp hd).1
  have hd_p : ((pre ++ sub) ++ post)[pre.length + k]? = some d := by
    rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hd
  have haddr_eq : @Layout.addrOf sub l_sub.toLayout k =
      Layout.addrOf ((pre ++ sub) ++ post) (pre.length + k) := by
    have h1 := Layout.addrOf_drop pre sub (l := l_ps.toLayout) k
    have h2 := Layout.addrOf_take (pre ++ sub) post (l := l.toLayout)
      (k := pre.length + k) (by simp; omega)
    exact h1.trans h2
  have hrip_p : st.rip = Layout.addrOf ((pre ++ sub) ++ post) (pre.length + k) :=
    hrip.trans haddr_eq
  obtain ⟨ins_sub, hhead_sub, hstep_sub⟩ :=
    mixedStep_at_directive sub (l := l_sub) hd hexec hvalid st hrip
  obtain ⟨ins_p, hhead_p, hstep_p⟩ :=
    mixedStep_at_directive ((pre ++ sub) ++ post) (l := l) hd_p hexec hvalid st hrip_p
  have hsubL : @Layout.toLabels sub l_sub.toLayout ⊆ Layout.toLabels ((pre ++ sub) ++ post) :=
    labels_slice_subset pre sub post
  have hb_d : ∀ lbl ∈ d.usedLabels, ((@Layout.toLabels sub l_sub.toLayout).label? lbl).isSome = true := by
    intro lbl hlbl
    have hmem : d ∈ sub := List.mem_of_getElem? hd
    have hused : lbl ∈ sub.usedLabels := List.mem_flatMap.mpr ⟨d, hmem, hlbl⟩
    exact Layout.label?_isSome_of_mem (hclosed lbl hused)
  have hhead_eq : d.headFlatInstr (@Layout.toLabels sub l_sub.toLayout) (@Layout.addrOf sub l_sub.toLayout k) =
      d.headFlatInstr (Layout.toLabels ((pre ++ sub) ++ post)) (Layout.addrOf ((pre ++ sub) ++ post) (pre.length + k)) := by
    rw [← haddr_eq]
    cases d with
    | flat _ | label _ | nopPad _ | rawBytes _ => rfl
    | jmp t =>
        simp only [AsmDirective.headFlatInstr]
        rw [Labels.label!_mono hsubL (hb_d t List.mem_cons_self)]
    | jcc c t =>
        simp only [AsmDirective.headFlatInstr]
        rw [Labels.label!_mono hsubL (hb_d t List.mem_cons_self)]
    | call t =>
        simp only [AsmDirective.headFlatInstr]
        rw [Labels.label!_mono hsubL (hb_d t List.mem_cons_self)]
  rw [hhead_eq, hhead_p] at hhead_sub
  cases hhead_sub
  rw [hstep_p, hstep_sub]

end IxCC.X86.Proof
