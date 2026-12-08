import IxCC.X86.Ct.ProofLinear

/-!
# Soundness Proof of the x86-64 Constant-Time Checker

Proves `ctCheck_sound`, `ctCheckBytes_sound`, `ctVerifyBytes_sound`, and
`ctCheckProgram_sound`: whenever the executable checker accepts compiled x86-64
machine code `(text, textBase, entryOff)` under `policy`, every pair of
low-equivalent initial machine states produces bit-identical microarchitectural
observation traces `CtTrace` at every step budget `fuel`.

Zero `sorry`, zero custom axioms (standard axioms only: `propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## Single-Step Soundness (`checkInstr_sound`) -/

private def StepPostRel (textBase returnRip rsp₀ : Word) (succs : StepSuccs)
    (decoded : Decode.Decoded) (s₁ s₂ : ByteEval.State) : Prop :=
  (executeTrace decoded s₁).1 = (executeTrace decoded s₂).1 ∧
  match (executeTrace decoded s₁).2, (executeTrace decoded s₂).2 with
  | none, none => True
  | some s₁', some s₂' =>
      (s₁'.rip = returnRip ∧ s₂'.rip = returnRip) ∨
      ∃ succOff succAbs, (succOff, succAbs) ∈ succs ∧
        s₁'.rip = textBase + UInt64.ofNat succOff ∧
        s₂'.rip = textBase + UInt64.ofNat succOff ∧
        LowEquiv succAbs textBase returnRip rsp₀ s₁' s₂'
  | _, _ => False

private theorem checkInstr_linear_sound {textSize off : Nat} {textBase returnRip rsp₀ : Word}
    {abs : AbsState} {o : Op} {args : List Arg} {len : Nat} {succs : StepSuccs}
    {s₁ s₂ : ByteEval.State}
    (heq : LowEquiv abs textBase returnRip rsp₀ s₁ s₂)
    (hrip : s₁.rip = textBase + UInt64.ofNat off)
    (hnonCtrl :
      (∀ d, o.mn = .call → args = [.imm d] → False) ∧
      (∀ d, o.mn = .jmp → args = [.imm d] → False) ∧
      (∀ c d, o.mn = .jcc c → args = [.imm d] → False) ∧
      (o.mn = .ret → args = [] → False))
    (hchk : (do
        let post ← checkLinearOp off (textBase + UInt64.ofNat off) abs o args
        if !(off + len < textSize) then
          throw ({ offset := off, rip := textBase + UInt64.ofNat off,
                   operation := some (.op o args), kind := .targetOutOfBounds (off + len) } : CtViolation)
        pure [(off + len, post)]) = .ok succs) :
    StepPostRel textBase returnRip rsp₀ succs ⟨.op o args, len⟩ s₁ s₂ := by
  cases hlin : checkLinearOp off (textBase + UInt64.ofNat off) abs o args with
  | error e => simp [hlin, bind, Except.bind] at hchk
  | ok post =>
      simp only [hlin, bind, Except.bind] at hchk
      have hnb : off + len < textSize := by
        by_cases hlt : off + len < textSize
        · exact hlt
        · have hcond : (!(decide (off + len < textSize))) = true := by simp [hlt]
          simp only [hcond, ↓reduceIte] at hchk
          cases hchk
      have hnb' : (!(decide (off + len < textSize))) = false := by simp [hnb]
      simp only [hnb', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hchk
      subst hchk
      obtain ⟨hreads, hwrites, hvt, hsc, hexec⟩ := checkLinearOp_sound heq hlin
      have hnextEq : s₁.rip + UInt64.ofNat len = textBase + UInt64.ofNat (off + len) := by
        rw [hrip, word_add_assoc, ← word_ofNat_add]
      have hobsEq : ∀ (st : ByteEval.State), obsFields ⟨.op o args, len⟩ st =
          (o.reads args st.core, o.writes args st.core,
           opVarTimeOperands o args st.core, opShiftCount o args st.core) := by
        intro st
        unfold obsFields
        dsimp only
        split
        · rename_i d hmn; exact absurd rfl (hnonCtrl.1 d hmn)
        · rename_i d hmn; exact absurd rfl (hnonCtrl.2.1 d hmn)
        · rename_i c d hmn; exact absurd rfl (hnonCtrl.2.2.1 c d hmn)
        · rename_i hmn; exact absurd rfl (hnonCtrl.2.2.2 hmn)
        · rfl
      have hexEq : ∀ (st : ByteEval.State),
          ByteEval.execute ⟨.op o args, len⟩ st =
          (do let (core, flags) ← (o.exec args st.core st.flags).mapError ByteEval.Fault.ofExec
              return { core, rip := st.rip + UInt64.ofNat len, flags }) := by
        intro st
        unfold ByteEval.execute
        dsimp only
        split
        · rename_i d hmn; exact absurd rfl (hnonCtrl.1 d hmn)
        · rename_i d hmn; exact absurd rfl (hnonCtrl.2.1 d hmn)
        · rename_i c d hmn; exact absurd rfl (hnonCtrl.2.2.1 c d hmn)
        · rename_i hmn; exact absurd rfl (hnonCtrl.2.2.2 hmn)
        · rfl
      unfold StepPostRel executeTrace
      rw [hobsEq s₁, hobsEq s₂, hexEq s₁, hexEq s₂]
      simp only [heq.rip, hreads, hwrites, hvt, hsc, bind, Except.bind, pure, Except.pure,
        Except.mapError]
      cases hx₁ : o.exec args s₁.core s₁.flags <;> cases hx₂ : o.exec args s₂.core s₂.flags <;>
        simp only [hx₁, hx₂] at hexec ⊢
      · simp [hexec]
      · obtain ⟨hc', hfd', hfp'⟩ := hexec
        refine ⟨trivial, Or.inr ⟨off + len, post, List.mem_singleton.mpr rfl, ?_, ?_, ?_⟩⟩
        · rw [← heq.rip]; exact hnextEq
        · rw [← heq.rip]; exact hnextEq
        · exact ⟨rfl, hc', hfd', hfp'⟩

private theorem coreLowEquiv_consRetSlot {a : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} {entry : Word × Option Nat}
    (h : CoreLowEquiv a textBase returnRip rsp₀ c₁ c₂)
    (he : c₁.memory.read .w64 (rsp₀ + entry.1) = targetRip textBase returnRip entry.2 ∧
          c₂.memory.read .w64 (rsp₀ + entry.1) = targetRip textBase returnRip entry.2) :
    CoreLowEquiv { a with retSlots := entry :: a.retSlots } textBase returnRip rsp₀ c₁ c₂ :=
  { gpr := h.gpr, spOff := h.spOff, bufOff := h.bufOff, xmm := h.xmm, readable := h.readable,
    writable := h.writable, roMem := h.roMem, rwMem := h.rwMem, pubStack := h.pubStack,
    pubRegions := h.pubRegions,
    retSlots := fun e hm => by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact he
      · exact h.retSlots e ht }

private theorem coreLowEquiv_setRsp {a : AbsState} {textBase returnRip rsp₀ newRsp : Word}
    {newOff : Option Word} {c₁ c₂ : Core}
    (h : CoreLowEquiv a textBase returnRip rsp₀ c₁ c₂)
    (hoff : ∀ off, newOff = some off → newRsp = rsp₀ + off) :
    CoreLowEquiv
      { a with
        gpr := a.gpr.setGpr .rsp .pub
        spOff := a.spOff.setGpr .rsp newOff
        bufOff := a.bufOff.setGpr .rsp none }
      textBase returnRip rsp₀ (c₁.setReg .rsp newRsp) (c₂.setReg .rsp newRsp) :=
  { gpr := fun r hr => by
      by_cases hdr : r = .rsp
      · subst hdr; simp [Core.setReg, Core.readReg, Registers.set]
      · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hr
        simp [Core.setReg, Core.readReg, Registers.set, hdr]
        exact h.gpr r hr
    spOff := fun r soff hsoff => by
      by_cases hdr : r = .rsp
      · subst hdr
        rw [RegMap.getGpr_setGpr_same] at hsoff
        simp only [Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
        exact ⟨hoff soff hsoff, hoff soff hsoff⟩
      · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hsoff
        simp [Core.setReg, Core.readReg, Registers.set, hdr]
        exact h.spOff r soff hsoff
    bufOff := fun r off sz hbo => by
      by_cases hdr : r = .rsp
      · subst hdr; simp at hbo
      · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hbo
        simp [Core.setReg, Core.readReg, Registers.set, hdr]
        exact h.bufOff r off sz hbo
    xmm := h.xmm
    readable := h.readable
    writable := h.writable
    roMem := h.roMem
    rwMem := h.rwMem
    pubStack := h.pubStack
    pubRegions := h.pubRegions
    retSlots := h.retSlots }

/-- Single-step soundness of `checkInstr`: whenever `decoded` at `(off, textBase + off)`
passes `checkInstr`, executing it on any two low-equivalent states produces
bit-identical microarchitectural observations `CtObs` and maintains the inductive invariant. -/
theorem checkInstr_sound {textSize off : Nat} {textBase returnRip rsp₀ : Word}
    {abs : AbsState} {decoded : Decode.Decoded} {succs : StepSuccs} {s₁ s₂ : ByteEval.State}
    (heq : LowEquiv abs textBase returnRip rsp₀ s₁ s₂)
    (hrip : s₁.rip = textBase + UInt64.ofNat off)
    (hchk : checkInstr textSize off (textBase + UInt64.ofNat off) abs decoded = .ok succs) :
    StepPostRel textBase returnRip rsp₀ succs decoded s₁ s₂ := by
  have hrip₂ : s₂.rip = textBase + UInt64.ofNat off := heq.rip.symm.trans hrip
  cases decoded with
  | mk op decodedLen =>
      cases op with
      | op o args =>
          unfold checkInstr at hchk
          dsimp only at hchk
          split at hchk
          · -- 1. `call rel32`
            rename_i displacement hmn
            have hrspPub : abs.gpr.getGpr .rsp = .pub := by
              cases hs : abs.gpr.getGpr .rsp with
              | pub => rfl
              | secret =>
                  have hne : (abs.gpr.getGpr .rsp != .pub) = true := by simp [hs]
                  simp only [hne, ↓reduceIte] at hchk
                  cases hchk
            have hrspEq : s₁.core.readReg .rsp = s₂.core.readReg .rsp := heq.core.gpr .rsp hrspPub
            have hneRsp : (abs.gpr.getGpr .rsp != .pub) = false := by simp [hrspPub]
            simp only [hneRsp, Bool.false_eq_true, ↓reduceIte] at hchk
            let targetOff := relTargetOff off decodedLen displacement
            have htb : targetOff < textSize := by
              by_cases hlt : targetOff < textSize
              · exact hlt
              · have hcond : (!(decide (relTargetOff off decodedLen displacement < textSize))) = true := by
                  simp [targetOff] at hlt; simp [hlt]
                simp only [hcond, ↓reduceIte] at hchk
                cases hchk
            have htb' : (!(decide (relTargetOff off decodedLen displacement < textSize))) = false := by
              simp [targetOff] at htb; simp [htb]
            simp only [htb', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hchk
            subst hchk
            have hnextEq : s₁.rip + UInt64.ofNat decodedLen =
                textBase + UInt64.ofNat (off + decodedLen) := by
              rw [hrip, word_add_assoc, ← word_ofNat_add]
            have hnext₂ : s₂.rip + UInt64.ofNat decodedLen =
                textBase + UInt64.ofNat (off + decodedLen) := by
              rw [hrip₂, word_add_assoc, ← word_ofNat_add]
            have htgtEq : (s₁.rip + UInt64.ofNat decodedLen) + displacement =
                textBase + UInt64.ofNat targetOff := by
              rw [hnextEq, word_add_assoc]
              congr 1
              exact (word_ofNat_toNat _).symm
            unfold StepPostRel executeTrace obsFields ByteEval.execute
            simp only [hmn, heq.rip, hrspEq, bind, Except.bind, pure, Except.pure, Except.mapError]
            cases hw₁ : s₁.core.memory.write64? (s₂.core.readReg .rsp - 8)
                (s₂.rip + UInt64.ofNat decodedLen) with
            | error f₁ =>
                cases hw₂ : s₂.core.memory.write64? (s₂.core.readReg .rsp - 8)
                    (s₂.rip + UInt64.ofNat decodedLen) with
                | error f₂ =>
                    unfold Memory.write64? Memory.write? at hw₁ hw₂
                    rw [← heq.core.writable] at hw₂
                    split at hw₁ <;> simp_all
                | ok m₂' =>
                    unfold Memory.write64? Memory.write? at hw₁ hw₂
                    rw [← heq.core.writable] at hw₂
                    split at hw₁ <;> simp_all
            | ok m₁' =>
                cases hw₂ : s₂.core.memory.write64? (s₂.core.readReg .rsp - 8)
                    (s₂.rip + UInt64.ofNat decodedLen) with
                | error f₂ =>
                    unfold Memory.write64? Memory.write? at hw₁ hw₂
                    rw [← heq.core.writable] at hw₂
                    split at hw₁ <;> simp_all
                | ok m₂' =>
                    refine ⟨rfl, Or.inr ⟨targetOff, _, List.mem_singleton.mpr rfl, ?_, ?_, ?_⟩⟩
                    · rw [← heq.rip]; exact htgtEq
                    · rw [← heq.rip]; exact htgtEq
                    · have hrel : MemWriteRel s₁.core.memory s₂.core.memory m₁' m₂'
                          (s₂.core.readReg .rsp - 8) 8 .pub :=
                        write?_memWriteRel heq.core.writable hw₁ hw₂ (fun _ => rfl) (valSec := .pub)
                      have hmemCore : CoreLowEquiv
                          (match abs.spOff.getGpr .rsp with
                            | some curSp =>
                                let w := abs.writeStackMem (curSp - 8) 8 .pub
                                { w with retSlots := (curSp - 8, some (off + decodedLen)) :: w.retSlots }
                            | none => abs.writeGeneralMem .pub)
                          textBase returnRip rsp₀
                          { s₁.core with memory := m₁' } { s₂.core with memory := m₂' } := by
                        cases hsp : abs.spOff.getGpr .rsp with
                        | some curSp =>
                            obtain ⟨_, hs₂⟩ := heq.core.spOff .rsp curSp hsp
                            rw [hs₂, word_add_sub_assoc] at hrel
                            have hstk := writeStackMem_of_memWriteRel heq.core hrel
                            apply coreLowEquiv_consRetSlot hstk
                            have hw1' : m₁' = s₁.core.memory.write64 (rsp₀ + (curSp - 8))
                                (textBase + UInt64.ofNat (off + decodedLen)) := by
                              unfold Memory.write64? Memory.write? at hw₁
                              split at hw₁
                              · simp only [Except.ok.injEq] at hw₁
                                rw [← hw₁, hs₂, word_add_sub_assoc, hnext₂]; rfl
                              · cases hw₁
                            have hw2' : m₂' = s₂.core.memory.write64 (rsp₀ + (curSp - 8))
                                (textBase + UInt64.ofNat (off + decodedLen)) := by
                              unfold Memory.write64? Memory.write? at hw₂
                              split at hw₂
                              · simp only [Except.ok.injEq] at hw₂
                                rw [← hw₂, hs₂, word_add_sub_assoc, hnext₂]; rfl
                              · cases hw₂
                            dsimp only
                            rw [hw1', hw2']
                            exact ⟨Memory.read64_write64 .., Memory.read64_write64 ..⟩
                        | none =>
                            exact writeGeneralMem_of_memWriteRel heq.core hrel
                      refine ⟨rfl, ?_, heq.flagDef, fun fl hfl => ?_⟩
                      · refine coreLowEquiv_setRsp hmemCore (fun soff hsoff => ?_)
                        cases hsp : abs.spOff.getGpr .rsp with
                        | none => simp [hsp] at hsoff
                        | some curSp =>
                            rw [hsp] at hsoff
                            simp only [Option.map_some, Option.some.injEq] at hsoff
                            subst hsoff
                            obtain ⟨_, hs₂⟩ := heq.core.spOff .rsp curSp hsp
                            rw [hs₂, word_add_sub_assoc]
                      · apply heq.flagPub fl
                        cases hsp : abs.spOff.getGpr .rsp <;> simp only [hsp] at hfl <;> exact hfl
          · -- 2. `jmp rel32/rel8`
            rename_i displacement hmn
            let targetOff := relTargetOff off decodedLen displacement
            have htb : targetOff < textSize := by
              by_cases hlt : targetOff < textSize
              · exact hlt
              · have hcond : (!(decide (relTargetOff off decodedLen displacement < textSize))) = true := by
                  simp [targetOff] at hlt; simp [hlt]
                simp only [hcond, ↓reduceIte] at hchk
                cases hchk
            have htb' : (!(decide (relTargetOff off decodedLen displacement < textSize))) = false := by
              simp [targetOff] at htb; simp [htb]
            simp only [htb', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hchk
            subst hchk
            have htgtEq : (s₁.rip + UInt64.ofNat decodedLen) + displacement =
                textBase + UInt64.ofNat targetOff := by
              have h1 : s₁.rip + UInt64.ofNat decodedLen = textBase + UInt64.ofNat (off + decodedLen) := by
                rw [hrip, word_add_assoc, ← word_ofNat_add]
              rw [h1, word_add_assoc]
              congr 1
              exact (word_ofNat_toNat _).symm
            unfold StepPostRel executeTrace obsFields ByteEval.execute
            simp only [hmn, heq.rip, pure, Except.pure]
            refine ⟨trivial, Or.inr ⟨targetOff, abs, List.mem_singleton.mpr rfl, ?_, ?_, ?_⟩⟩
            · rw [← heq.rip]; exact htgtEq
            · rw [← heq.rip]; exact htgtEq
            · exact ⟨rfl, heq.core, heq.flagDef, heq.flagPub⟩
          · -- 3. `jcc rel32/rel8`
            rename_i condition displacement hmn
            have hflPub : readFlagsSec abs condition.reads = .pub := by
              cases hs : readFlagsSec abs condition.reads with
              | pub => rfl
              | secret =>
                  have hne : (readFlagsSec abs condition.reads != .pub) = true := by simp [hs]
                  simp only [hne, ↓reduceIte] at hchk
                  cases hchk
            have hneFl : (readFlagsSec abs condition.reads != .pub) = false := by simp [hflPub]
            simp only [hneFl, Bool.false_eq_true, ↓reduceIte] at hchk
            let takenOff := relTargetOff off decodedLen displacement
            have htb : takenOff < textSize := by
              by_cases hlt : takenOff < textSize
              · exact hlt
              · have hcond : (!(decide (relTargetOff off decodedLen displacement < textSize))) = true := by
                  simp [takenOff] at hlt; simp [hlt]
                simp only [hcond, ↓reduceIte] at hchk
                cases hchk
            have htb' : (!(decide (relTargetOff off decodedLen displacement < textSize))) = false := by
              simp [takenOff] at htb; simp [htb]
            simp only [htb', Bool.false_eq_true, ↓reduceIte] at hchk
            have hnb : off + decodedLen < textSize := by
              by_cases hlt : off + decodedLen < textSize
              · exact hlt
              · have hcond : (!(decide (off + decodedLen < textSize))) = true := by simp [hlt]
                simp only [hcond, ↓reduceIte] at hchk
                cases hchk
            have hnb' : (!(decide (off + decodedLen < textSize))) = false := by simp [hnb]
            simp only [hnb', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hchk
            subst hchk
            have hflagsIn : (desc o).flagsIn = condition.reads := by
              simp [desc, hmn, Table.jccDesc]
            have hrestEq : s₁.flags.restrict (desc o).flagsIn = s₂.flags.restrict (desc o).flagsIn := by
              rw [hflagsIn]
              exact flags_restrict_eq_of_pub heq.flagPub hflPub
            unfold StepPostRel executeTrace obsFields ByteEval.execute
            simp only [hmn, heq.rip, hrestEq, bind, Except.bind, pure, Except.pure, Except.mapError]
            cases hsem : (desc o).sem ⟨[displacement], s₂.flags.restrict (desc o).flagsIn⟩ with
            | error f => exact ⟨rfl, trivial⟩
            | ok out =>
                refine ⟨rfl, Or.inr ?_⟩
                by_cases htk : (out.taken == some true) = true
                · simp only [htk, ↓reduceIte]
                  have htgtEq : (s₂.rip + UInt64.ofNat decodedLen) + displacement =
                      textBase + UInt64.ofNat takenOff := by
                    have h1 : s₂.rip + UInt64.ofNat decodedLen = textBase + UInt64.ofNat (off + decodedLen) := by
                      rw [hrip₂, word_add_assoc, ← word_ofNat_add]
                    rw [h1, word_add_assoc]
                    congr 1
                    exact (word_ofNat_toNat _).symm
                  exact ⟨takenOff, abs, List.mem_cons_self .., htgtEq, htgtEq,
                    ⟨rfl, heq.core, heq.flagDef, heq.flagPub⟩⟩
                · simp only [htk, Bool.false_eq_true, ↓reduceIte]
                  have hnextEq : s₂.rip + UInt64.ofNat decodedLen =
                      textBase + UInt64.ofNat (off + decodedLen) := by
                    rw [hrip₂, word_add_assoc, ← word_ofNat_add]
                  exact ⟨off + decodedLen, abs,
                    List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
                    hnextEq, hnextEq, ⟨rfl, heq.core, heq.flagDef, heq.flagPub⟩⟩
          · -- 4. `ret`
            rename_i hmn
            have hrspPub : abs.gpr.getGpr .rsp = .pub := by
              cases hs : abs.gpr.getGpr .rsp with
              | pub => rfl
              | secret =>
                  have hne : (abs.gpr.getGpr .rsp != .pub) = true := by simp [hs]
                  simp only [hne, ↓reduceIte] at hchk
                  cases hchk
            have hneRsp : (abs.gpr.getGpr .rsp != .pub) = false := by simp [hrspPub]
            simp only [hneRsp, Bool.false_eq_true, ↓reduceIte] at hchk
            cases hsp : abs.spOff.getGpr .rsp with
            | none => simp only [hsp] at hchk; cases hchk
            | some curSp =>
                simp only [hsp] at hchk
                obtain ⟨hs₁, hs₂⟩ := heq.core.spOff .rsp curSp hsp
                cases hfind : abs.retSlots.find? (fun e => e.1 == curSp) with
                | none => simp only [hfind] at hchk; cases hchk
                | some entry =>
                    have hentryMem : entry ∈ abs.retSlots := List.mem_of_find?_eq_some hfind
                    have hentryOff : entry.1 = curSp :=
                      beq_iff_eq.mp (@List.find?_some _ (fun e : Word × Option Nat => e.1 == curSp) _ _ hfind)
                    obtain ⟨hr₁, hr₂⟩ := heq.core.retSlots entry hentryMem
                    rw [hentryOff] at hr₁ hr₂
                    simp only [hfind] at hchk
                    unfold StepPostRel executeTrace obsFields ByteEval.execute
                    simp only [hmn, heq.rip, hs₁, hs₂, Memory.read64?, Memory.read?,
                      heq.core.readable, bind, Except.bind, pure, Except.pure, Except.mapError]
                    by_cases hrd : Memory.rangeAllowed s₂.core.memory.readable (rsp₀ + curSp) Width.w64.bytes = true
                    · simp only [hrd, ↓reduceIte]
                      have hread₁ : s₁.core.memory.read .w64 (rsp₀ + curSp) =
                          targetRip textBase returnRip entry.2 := hr₁
                      have hread₂ : s₂.core.memory.read .w64 (rsp₀ + curSp) =
                          targetRip textBase returnRip entry.2 := hr₂
                      rw [hread₁, hread₂]
                      cases entry with
                      | mk eOff eRet =>
                          dsimp only at hchk hread₁ hread₂
                          cases eRet with
                          | none =>
                              refine ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                          | some retOff =>
                              have hrb : retOff < textSize := by
                                by_cases hlt : retOff < textSize
                                · exact hlt
                                · have hcond : (!(decide (retOff < textSize))) = true := by simp [hlt]
                                  simp only [hcond, ↓reduceIte] at hchk
                                  cases hchk
                              have hrb' : (!(decide (retOff < textSize))) = false := by simp [hrb]
                              simp only [hrb', Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                                Except.ok.injEq] at hchk
                              subst hchk
                              refine ⟨rfl, Or.inr ⟨retOff, _, List.mem_singleton.mpr rfl, rfl, rfl,
                                ⟨rfl, ?_, heq.flagDef, heq.flagPub⟩⟩⟩
                              exact coreLowEquiv_setRsp heq.core (fun soff hsoff => by
                                cases hsoff; rw [word_add_assoc])
                    · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨trivial, trivial⟩
          · -- 5. Non-control linear row
            rename_i _ _ hnc1 hnc2 hnc3 hnc4
            exact checkInstr_linear_sound heq hrip
              ⟨fun d h1 h2 => hnc1 d h1 h2,
               fun d h1 h2 => hnc2 d h1 h2,
               fun c d h1 h2 => hnc3 c d h1 h2,
               fun h1 h2 => hnc4 h1 h2⟩ hchk

/-! ## Trace Induction Over Verified Invariant Map & Main Soundness Theorems -/

private theorem invMap_lookup_mem {inv : InvMap} {off : Nat} {abs : AbsState}
    (h : inv.lookup off = some abs) : (off, abs) ∈ inv := by
  unfold InvMap.lookup at h
  cases hf : inv.find? (fun e => e.1 == off) with
  | none => simp [hf] at h
  | some entry =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hmem := List.mem_of_find?_eq_some hf
      have hk : entry.1 = off :=
        beq_iff_eq.mp (@List.find?_some _ (fun e : Nat × AbsState => e.1 == off) _ _ hf)
      cases entry with
      | mk k v =>
          dsimp only at h hk
          subst h; subst hk
          exact hmem

/-- Inductive trace soundness: from any offset `off` covered by a verified `InvMap`
and any two low-equivalent states at `textBase + off`, `runTrace` produces bit-identical
`CtTrace` observations for every step budget `fuel`. -/
theorem checkInvariants_trace_sound {text : ByteArray} {textBase returnRip rsp₀ : Word}
    {entryOff : Nat} {policy : CtPolicy} {inv : InvMap}
    (hinv : checkInvariants text textBase entryOff policy inv = true) :
    ∀ (fuel : Nat) (off : Nat) (abs : AbsState) (s₁ s₂ : ByteEval.State),
      inv.lookup off = some abs →
      s₁.rip = textBase + UInt64.ofNat off →
      LowEquiv abs textBase returnRip rsp₀ s₁ s₂ →
      runTrace text textBase returnRip fuel s₁ = runTrace text textBase returnRip fuel s₂ := by
  simp only [checkInvariants, Bool.and_eq_true, decide_eq_true_eq] at hinv
  obtain ⟨⟨hsize, _⟩, hrest⟩ := hinv
  cases hluE : inv.lookup entryOff with
  | none => simp [hluE] at hrest
  | some entryAbs =>
      simp only [hluE, Bool.and_eq_true, List.all_eq_true] at hrest
      have hall := hrest.2
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ _ _ _; rfl
      | succ fuel ih =>
          intro off abs s₁ s₂ hlu hrip heq
          unfold runTrace
          rw [← heq.rip]
          by_cases hret : (s₁.rip == returnRip) = true
          · simp [hret]
          · simp only [hret, Bool.false_eq_true, ↓reduceIte]
            have hcell := hall (off, abs) (invMap_lookup_mem hlu)
            simp only [decide_eq_true_eq] at hcell
            obtain ⟨hoffLt, hcell⟩ := hcell
            cases hdec : Decode.decodeAt text off with
            | none => simp [hdec] at hcell
            | some decoded =>
                simp only [hdec] at hcell
                cases hchk : checkInstr text.size off (textBase + UInt64.ofNat off) abs decoded with
                | error _ => simp [hchk] at hcell
                | ok succs =>
                    simp only [hchk, List.all_eq_true] at hcell
                    have hsub₁ : (s₁.rip - textBase).toNat = off := by
                      rw [hrip, word_add_sub_cancel_left, word_toNat_ofNat_lt (Nat.lt_trans hoffLt hsize)]
                    have hsub₂ : (s₂.rip - textBase).toNat = off := by
                      rw [← heq.rip]; exact hsub₁
                    simp only [stepTrace, hsub₁, hsub₂, hdec]
                    obtain ⟨hobsEq, hstep⟩ := checkInstr_sound heq hrip hchk
                    rw [hobsEq]
                    cases hn₁ : (executeTrace decoded s₁).2 <;>
                      cases hn₂ : (executeTrace decoded s₂).2 <;>
                      simp only [hn₁, hn₂] at hstep ⊢
                    rename_i s₁' s₂'
                    congr 1
                    rcases hstep with ⟨hr₁, hr₂⟩ | ⟨succOff, succAbs, hmem, hrip₁', hrip₂', heq'⟩
                    · cases fuel with
                      | zero => rfl
                      | succ _ => simp [runTrace, hr₁, hr₂]
                    · have hsucc := hcell (succOff, succAbs) hmem
                      cases hlu' : inv.lookup succOff with
                      | none => simp [hlu'] at hsucc
                      | some targetAbs =>
                          simp only [hlu'] at hsucc
                          exact ih succOff targetAbs s₁' s₂' hlu' hrip₁'
                            (lowEquiv_mono hsucc heq')

/-- Soundness of `checkInvariants`: any verified invariant map establishes full
constant-time non-interference `ConstantTime`. -/
theorem checkInvariants_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : CtPolicy} {inv : InvMap}
    (hinv : checkInvariants text textBase entryOff policy inv = true) :
    ConstantTime text textBase entryOff policy := by
  intro returnRip rsp₀ s₁ s₂ hinit fuel
  have hinv' := hinv
  simp only [checkInvariants, Bool.and_eq_true, decide_eq_true_eq] at hinv'
  obtain ⟨⟨_, _⟩, hrest⟩ := hinv'
  cases hlu : inv.lookup entryOff with
  | none => simp [hlu] at hrest
  | some entryAbs =>
      simp only [hlu, Bool.and_eq_true] at hrest
      exact checkInvariants_trace_sound hinv fuel entryOff entryAbs s₁ s₂ hlu hinit.rip₁
        (lowEquiv_mono hrest.1 (lowEquiv_of_initial hinit))

/-- **Soundness of `ctVerifyBytes`**: if `ctVerifyBytes` produces a certificate `cert`,
then the compiled x86-64 machine code is constant-time under `policy`. -/
theorem ctVerifyBytes_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : CtPolicy} {maxSteps : Nat} {cert : CtCert}
    (h : ctVerifyBytes text textBase entryOff policy maxSteps = .ok cert) :
    ConstantTime text textBase entryOff policy := by
  unfold ctVerifyBytes at h
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    cases hsolve : solveLoop text textBase maxSteps [entryOff] [(entryOff, AbsState.ofPolicy policy)] with
    | error _ => simp [hsolve] at h
    | ok inv =>
        simp only [hsolve] at h
        split at h
        · rename_i hcheck
          exact checkInvariants_sound hcheck
        · cases h

/-- **Soundness of `ctCheckBytes`**: if `ctCheckBytes text textBase entryOff policy = true`,
then every pair of low-equivalent initial states produces bit-identical `CtTrace`
microarchitectural observations at every step. -/
theorem ctCheckBytes_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : CtPolicy}
    (h : ctCheckBytes text textBase entryOff policy = true) :
    ConstantTime text textBase entryOff policy := by
  unfold ctCheckBytes at h
  cases hv : ctVerifyBytes text textBase entryOff policy with
  | error _ => simp [hv, Except.isOk, Except.toBool] at h
  | ok cert => exact ctVerifyBytes_sound hv

/-- **Main Soundness Theorem (`ctCheck_sound`)**: if `ctCheck text textBase entryOff policy = true`,
then for every pair of low-equivalent initial machine states `s₁, s₂`, x86-64 execution
produces bit-identical `CtTrace` observations at every step! -/
theorem ctCheck_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : CtPolicy}
    (h : ctCheck text textBase entryOff policy = true) :
    ConstantTime text textBase entryOff policy :=
  ctCheckBytes_sound h

/-- **End-to-End Program Soundness (`ctCheckProgram_sound`)**: if a validated
`X86.Checked` program encodes to `output` and passes `ctCheckProgram`, then its
final emitted x86-64 machine code bytes `output.text` satisfy `ConstantTime`! -/
theorem ctCheckProgram_sound {checked : Checked} {textBase : Word} {policy : CtPolicy}
    {output : Encode.Output}
    (henc : Encode.encode checked = .ok output)
    (hchk : ctCheckProgram checked textBase policy = true) :
    ConstantTime output.text textBase (output.blockOffsets[checked.program.entry.toNat]?.getD 0) policy := by
  unfold ctCheckProgram ctVerifyProgram at hchk
  simp only [henc, Except.mapError, bind, Except.bind] at hchk
  cases hv : ctVerifyBytes output.text textBase
      (output.blockOffsets[checked.program.entry.toNat]?.getD 0) policy with
  | error _ => simp [hv, Except.isOk, Except.toBool] at hchk
  | ok cert => exact ctVerifyBytes_sound hv

end IxCC.X86.Ct
