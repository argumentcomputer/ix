import IxCC.X86.Ct.ProofSem

namespace IxCC.X86.Ct

open IxCC.X86


private theorem readSlots_length_eq {c₁ c₂ : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vs₁ vs₂ : List Word},
      readSlots c₁ slots args = .ok vs₁ →
      readSlots c₂ slots args = .ok vs₂ →
      vs₁.length = vs₂.length
  | [], _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _ :: _, [], _, _, h1, h2 => by cases h1; cases h2; rfl
  | slot :: slots, arg :: args, vs₁, vs₂, h1, h2 => by
      unfold readSlots at h1 h2
      cases hr : slot.role <;>
        simp only [hr, bind, Except.bind, pure, Except.pure] at h1 h2
      · cases ha1 : arg.load c₁ slot.width <;> simp only [ha1] at h1
        · cases h1
        · cases ha2 : arg.load c₂ slot.width <;> simp only [ha2] at h2
          · cases h2
          · cases hr1 : readSlots c₁ slots args <;> simp only [hr1] at h1
            · cases h1
            · cases hr2 : readSlots c₂ slots args <;> simp only [hr2] at h2
              · cases h2
              · cases h1; cases h2; simp [readSlots_length_eq hr1 hr2]
      · exact readSlots_length_eq h1 h2
      · cases ha1 : arg.load c₁ slot.width <;> simp only [ha1] at h1
        · cases h1
        · cases ha2 : arg.load c₂ slot.width <;> simp only [ha2] at h2
          · cases h2
          · cases hr1 : readSlots c₁ slots args <;> simp only [hr1] at h1
            · cases h1
            · cases hr2 : readSlots c₂ slots args <;> simp only [hr2] at h2
              · cases h2
              · cases h1; cases h2; simp [readSlots_length_eq hr1 hr2]
      · cases hr1 : readSlots c₁ slots args <;> simp only [hr1] at h1
        · cases h1
        · cases hr2 : readSlots c₂ slots args <;> simp only [hr2] at h2
          · cases h2
          · cases h1; cases h2; simp [readSlots_length_eq hr1 hr2]

private theorem readImplicits_length (c : Core) (imps : List Implicit) :
    (readImplicits c imps).length = (imps.filter (·.role.reads)).length := by
  induction imps with
  | nil => rfl
  | cons imp rest ih =>
      unfold readImplicits at ih ⊢
      simp only [List.filterMap_cons, List.filter_cons]
      cases imp.role.reads <;> simp [ih]

theorem op_inputs_length_eq {o : Op} {args : List Arg} {c₁ c₂ : Core}
    {vs₁ vs₂ : List Word}
    (h1 : o.inputs args c₁ = .ok vs₁) (h2 : o.inputs args c₂ = .ok vs₂) :
    vs₁.length = vs₂.length := by
  unfold Op.inputs at h1 h2
  simp only [bind, Except.bind, pure, Except.pure] at h1 h2
  cases hr1 : readSlots c₁ (desc o).slots args <;> simp only [hr1] at h1
  · cases h1
  · cases hr2 : readSlots c₂ (desc o).slots args <;> simp only [hr2] at h2
    · cases h2
    · have hrl := readSlots_length_eq hr1 hr2
      have hil : (readImplicits c₁ (desc o).implicit).length = (readImplicits c₂ (desc o).implicit).length := by
        rw [readImplicits_length, readImplicits_length]
      cases hst : (desc o).stack <;> simp only [hst] at h1 h2
      · cases h1; cases h2; simp [hrl, hil]
      · cases h1; cases h2; simp [hrl, hil]
      · cases hp1 : c₁.memory.read64? (c₁.readReg .rsp) <;> simp only [hp1] at h1
        · cases h1
        · cases hp2 : c₂.memory.read64? (c₂.readReg .rsp) <;> simp only [hp2] at h2
          · cases h2
          · cases h1; cases h2; simp [hrl, hil]

theorem op_inputs_sound {abs : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (o : Op) (args : List Arg)
    (haddr : checkSlotAddresses abs (desc o).slots args = none)
    (hrsp : (desc o).stack ≠ .none → abs.gpr.getGpr .rsp = .pub) :
    let popSec := match (desc o).stack with
      | .pop => match abs.spOff.getGpr .rsp with
                | some curSp => abs.readStackSec curSp 8
                | none => abs.anyMemSec
      | .push | .none => .pub
    let inSec := (readSlotsSec abs (desc o).slots args).join
      ((readImplicitsSec abs (desc o).implicit).join popSec)
    ExceptMemRel inSec (o.inputs args c₁) (o.inputs args c₂) := by
  dsimp only
  have hrs := readSlots_sound hc (desc o).slots args haddr
  unfold Op.inputs
  simp only [bind, Except.bind, pure, Except.pure]
  cases h1 : readSlots c₁ (desc o).slots args <;> cases h2 : readSlots c₂ (desc o).slots args <;>
    simp only [h1, h2, ExceptMemRel] at hrs ⊢
  · exact hrs
  · cases hst : (desc o).stack with
    | none =>
        intro hpub
        obtain ⟨hs, hrest⟩ := Sec.join_eq_pub hpub
        obtain ⟨himp, _⟩ := Sec.join_eq_pub hrest
        rw [hrs hs, readImplicits_eq hc _ himp]
    | push =>
        intro hpub
        obtain ⟨hs, hrest⟩ := Sec.join_eq_pub hpub
        obtain ⟨himp, _⟩ := Sec.join_eq_pub hrest
        rw [hrs hs, readImplicits_eq hc _ himp]
    | pop =>
        have hrspPub : abs.gpr.getGpr .rsp = .pub := hrsp (by rw [hst]; decide)
        have hrspEq : c₁.readReg .rsp = c₂.readReg .rsp := hc.gpr .rsp hrspPub
        simp only [Memory.read64?, Memory.read?, hrspEq, hc.readable]
        by_cases hrd : Memory.rangeAllowed c₂.memory.readable (c₂.readReg .rsp) Width.w64.bytes = true
        · simp only [hrd, ↓reduceIte]
          intro hpub
          obtain ⟨hs, hrest⟩ := Sec.join_eq_pub hpub
          obtain ⟨himp, hpop⟩ := Sec.join_eq_pub hrest
          rw [hrs hs, readImplicits_eq hc _ himp]
          congr 2
          rw [Memory.read, Memory.read]
          apply Memory.readLittle_congr
          intro i hi
          cases hsp : abs.spOff.getGpr .rsp with
          | some curSp =>
              rw [hsp] at hpop
              obtain ⟨_, he₂⟩ := hc.spOff .rsp curSp hsp
              rw [he₂]
              exact bytes_eq_of_readStackSec hc hpop i hi
          | none =>
              rw [hsp] at hpop
              exact bytes_eq_of_anyMemSec hc hpop _
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte]

theorem op_stage_sound {abs : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (o : Op) (outSec : Sec) (out₁ out₂ : SemOut)
    (hrsp : (desc o).stack ≠ .none → abs.gpr.getGpr .rsp = .pub)
    (hout : outSec = .pub → out₁.results.headD 0 = out₂.results.headD 0) :
    let staged := match (desc o).stack with
      | .push =>
          let afterWrite :=
            match abs.spOff.getGpr .rsp with
            | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
            | none => abs.writeGeneralMem outSec
          { afterWrite with
            gpr := afterWrite.gpr.setGpr .rsp .pub
            spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
            bufOff := afterWrite.bufOff.setGpr .rsp none }
      | .pop =>
          { abs with
            gpr := abs.gpr.setGpr .rsp .pub
            spOff := abs.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· + 8))
            bufOff := abs.bufOff.setGpr .rsp none }
      | .none => abs
    ExceptCoreRel staged textBase returnRip rsp₀ (o.stage c₁ out₁) (o.stage c₂ out₂) := by
  dsimp only
  unfold Op.stage
  cases hst : (desc o).stack with
  | none => exact hc
  | pop =>
      have hrspPub : abs.gpr.getGpr .rsp = .pub := hrsp (by rw [hst]; decide)
      have hrspEq : c₁.readReg .rsp = c₂.readReg .rsp := hc.gpr .rsp hrspPub
      exact {
        gpr := fun r hr => by
          by_cases heq : r = .rsp
          · subst heq; simp only [Core.setReg, Core.readReg, Registers.set]
            rw [← Core.readReg, ← Core.readReg, hrspEq]
          · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hr
            simp [Core.setReg, Core.readReg, Registers.set, heq]
            exact hc.gpr r hr
        spOff := fun r off hoff => by
          by_cases heq : r = .rsp
          · subst heq
            rw [RegMap.getGpr_setGpr_same] at hoff
            cases hsp : abs.spOff.getGpr .rsp with
            | none => simp [hsp] at hoff
            | some curSp =>
                rw [hsp] at hoff
                simp only [Option.map_some, Option.some.injEq] at hoff
                subst hoff
                obtain ⟨hs₁, hs₂⟩ := hc.spOff .rsp curSp hsp
                simp only [Core.setReg, Core.readReg, Registers.set]
                rw [← Core.readReg, ← Core.readReg, hs₁, hs₂, word_add_assoc]
                exact ⟨rfl, rfl⟩
          · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hoff
            simp [Core.setReg, Core.readReg, Registers.set, heq]
            exact hc.spOff r off hoff
        bufOff := fun r off sz hbo => by
          by_cases heq : r = .rsp
          · subst heq; simp at hbo
          · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hbo
            simp [Core.setReg, Core.readReg, Registers.set, heq]
            exact hc.bufOff r off sz hbo
        xmm := hc.xmm
        readable := hc.readable
        writable := hc.writable
        roMem := hc.roMem
        rwMem := hc.rwMem
        pubStack := hc.pubStack
        pubRegions := hc.pubRegions
        retSlots := hc.retSlots
      }
  | push =>
      have hrspPub : abs.gpr.getGpr .rsp = .pub := hrsp (by rw [hst]; decide)
      have hrspEq : c₁.readReg .rsp = c₂.readReg .rsp := hc.gpr .rsp hrspPub
      simp only [bind, Except.bind, pure, Except.pure]
      cases hw₁ : c₁.memory.write64? (c₁.readReg .rsp - 8) (out₁.results.headD 0) with
      | error f₁ =>
          cases hw₂ : c₂.memory.write64? (c₂.readReg .rsp - 8) (out₂.results.headD 0) with
          | error f₂ =>
              simp only [ExceptCoreRel]
              unfold Memory.write64? Memory.write? at hw₁ hw₂
              rw [← hrspEq, ← hc.writable] at hw₂
              split at hw₁ <;> simp_all
          | ok m₂' =>
              unfold Memory.write64? Memory.write? at hw₁ hw₂
              rw [← hrspEq, ← hc.writable] at hw₂
              split at hw₁ <;> simp_all
      | ok m₁' =>
          cases hw₂ : c₂.memory.write64? (c₂.readReg .rsp - 8) (out₂.results.headD 0) with
          | error f₂ =>
              unfold Memory.write64? Memory.write? at hw₁ hw₂
              rw [← hrspEq, ← hc.writable] at hw₂
              split at hw₁ <;> simp_all
          | ok m₂' =>
              rw [← hrspEq] at hw₂
              have hrel := write?_memWriteRel hc.writable hw₁ hw₂ hout
              have hmemCore : CoreLowEquiv
                  (match abs.spOff.getGpr .rsp with
                    | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
                    | none => abs.writeGeneralMem outSec)
                  textBase returnRip rsp₀ { c₁ with memory := m₁' } { c₂ with memory := m₂' } := by
                cases hsp : abs.spOff.getGpr .rsp with
                | some curSp =>
                    obtain ⟨hs₁, _⟩ := hc.spOff .rsp curSp hsp
                    rw [hs₁, word_add_sub_assoc] at hrel
                    exact writeStackMem_of_memWriteRel hc hrel
                | none =>
                    exact writeGeneralMem_of_memWriteRel hc hrel
              exact {
                gpr := fun r hr => by
                  by_cases heq : r = .rsp
                  · subst heq; simp only [Core.setReg, Core.readReg, Registers.set]
                    rw [← Core.readReg, ← Core.readReg, hrspEq]
                  · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hr
                    simp [Core.setReg, Core.readReg, Registers.set, heq]
                    exact hmemCore.gpr r hr
                spOff := fun r off hoff => by
                  by_cases heq : r = .rsp
                  · subst heq
                    rw [RegMap.getGpr_setGpr_same] at hoff
                    cases hsp : abs.spOff.getGpr .rsp with
                    | none => simp [hsp] at hoff
                    | some curSp =>
                        rw [hsp] at hoff
                        simp only [Option.map_some, Option.some.injEq] at hoff
                        subst hoff
                        obtain ⟨hs₁, hs₂⟩ := hc.spOff .rsp curSp hsp
                        simp only [Core.setReg, Core.readReg, Registers.set]
                        rw [← Core.readReg, ← Core.readReg, hs₁, hs₂, word_add_sub_assoc]
                        exact ⟨rfl, rfl⟩
                  · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hoff
                    simp [Core.setReg, Core.readReg, Registers.set, heq]
                    exact hmemCore.spOff r off hoff
                bufOff := fun r off sz hbo => by
                  by_cases heq : r = .rsp
                  · subst heq; simp at hbo
                  · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hbo
                    simp [Core.setReg, Core.readReg, Registers.set, heq]
                    exact hmemCore.bufOff r off sz hbo
                xmm := hmemCore.xmm
                readable := hmemCore.readable
                writable := hmemCore.writable
                roMem := hmemCore.roMem
                rwMem := hmemCore.rwMem
                pubStack := hmemCore.pubStack
                pubRegions := hmemCore.pubRegions
                retSlots := hmemCore.retSlots
              }

private theorem arithDesc_vecSem (a : Table.Arith) (w : Width) (f : OpEn) :
    (Table.arithDesc a w f).vecSem = none := by cases f <;> rfl
private theorem carryArithDesc_vecSem (n : String) (d : Nat) (wide : UInt8)
    (sem : Width → SemIn → Except SemFault SemOut) (w : Width) (f : OpEn) :
    (Table.carryArithDesc n d wide sem w f).vecSem = none := by cases f <;> rfl
private theorem movDesc_vecSem (w : Width) (f : OpEn) :
    (Table.movDesc w f).vecSem = none := by cases f <;> rfl
private theorem imulDesc_vecSem (w : Width) (f : OpEn) :
    (Table.imulDesc w f).vecSem = none := by cases f <;> rfl
private theorem testDesc_vecSem (w : Width) (f : OpEn) :
    (Table.testDesc w f).vecSem = none := by cases f <;> rfl
private theorem shiftDesc_vecSem (op : ShiftOp) (w : Width) (f : OpEn) :
    (Table.shiftDesc op w f).vecSem = none := by cases f <;> rfl
private theorem rotateDesc_vecSem (op : RotateOp) (w : Width) (f : OpEn) :
    (Table.rotateDesc op w f).vecSem = none := by cases f <;> rfl
private theorem movdquDesc_flagsOut (f : OpEn) :
    (Table.movdquDesc f).flagsOut = fun _ => .unchanged := by cases f <;> rfl
private theorem movdDesc_flagsOut (f : OpEn) :
    (Table.movdDesc f).flagsOut = fun _ => .unchanged := by cases f <;> rfl
private theorem movqDesc_flagsOut (f : OpEn) :
    (Table.movqDesc f).flagsOut = fun _ => .unchanged := by cases f <;> rfl
private theorem jmpDesc_vecSem (w s : Width) :
    (Table.jmpDesc w s).vecSem = none := by cases w <;> cases s <;> rfl

private theorem vecSem_flagsOut_unchanged {o : Op} {f : List RegVal → List RegVal}
    (hvec : (desc o).vecSem = some f) :
    (desc o).flagsOut = fun _ => .unchanged := by
  cases hmn : o.mn with
  | add | or | and | sub | xor | cmp => rw [desc, hmn, arithDesc_vecSem] at hvec; cases hvec
  | adc => rw [desc, hmn, Table.adcDesc, carryArithDesc_vecSem] at hvec; cases hvec
  | sbb => rw [desc, hmn, Table.sbbDesc, carryArithDesc_vecSem] at hvec; cases hvec
  | mov => rw [desc, hmn, movDesc_vecSem] at hvec; cases hvec
  | imul => rw [desc, hmn, imulDesc_vecSem] at hvec; cases hvec
  | test => rw [desc, hmn, testDesc_vecSem] at hvec; cases hvec
  | shl | shr | sar => rw [desc, hmn, shiftDesc_vecSem] at hvec; cases hvec
  | rol | ror => rw [desc, hmn, rotateDesc_vecSem] at hvec; cases hvec
  | jmp => rw [desc, hmn, jmpDesc_vecSem] at hvec; cases hvec
  | movdqu => rw [desc, hmn, movdquDesc_flagsOut]
  | movd => rw [desc, hmn, movdDesc_flagsOut]
  | movq => rw [desc, hmn, movqDesc_flagsOut]
  | movdqa | pxor | por | pand | paddb | paddd | paddq | psubb | psubd
  | pslld | psrld | punpckldq | punpckhdq | pshufd | pcmpeqb | pcmpeqd | pmovmskb
  | pshufb | aesenc | aesenclast | aesdec | aesdeclast | aesimc | aeskeygenassist | pclmulqdq =>
      rw [desc, hmn]; rfl
  | not | neg | dec | movzx | movsx | movsxd | lea | mul | bswap | bsr | lzcnt | tzcnt | div | idiv | cdq | cqo
  | setcc _ | cmovcc _ | push | pop | call | jcc _ | ret | popcnt
  | rorx | shlx | shrx | sarx | mulx | adcx | adox =>
      rw [desc, hmn] at hvec; cases hvec

private theorem vecSem_not_varTime {o : Op} {f : List RegVal → List RegVal}
    (hvec : (desc o).vecSem = some f) (args : List Arg) (c₁ c₂ : Core) :
    opVarTimeOperands o args c₁ = opVarTimeOperands o args c₂ ∧
    opShiftCount o args c₁ = opShiftCount o args c₂ := by
  constructor
  · unfold opVarTimeOperands
    cases hmn : o.mn <;> try rfl
    · rw [desc, hmn] at hvec; cases hvec
    · rw [desc, hmn] at hvec; cases hvec
    · rw [desc, hmn] at hvec; cases hvec
  · unfold opShiftCount
    cases hmn : o.mn <;> try rfl
    · rw [desc, hmn, shiftDesc_vecSem] at hvec; cases hvec
    · rw [desc, hmn, shiftDesc_vecSem] at hvec; cases hvec
    · rw [desc, hmn, shiftDesc_vecSem] at hvec; cases hvec
    · rw [desc, hmn, rotateDesc_vecSem] at hvec; cases hvec
    · rw [desc, hmn, rotateDesc_vecSem] at hvec; cases hvec
    · rw [desc, hmn] at hvec; cases hvec
    · rw [desc, hmn] at hvec; cases hvec
    · rw [desc, hmn] at hvec; cases hvec

private theorem sec_ne_pub_throw_ok {s : Sec} {e : CtViolation}
    (h : (if (s != .pub) = true then throw e else (pure () : Except CtViolation Unit)) = .ok ()) :
    s = .pub := by
  cases s with
  | pub => rfl
  | secret => cases h

private theorem shift_mnem_check_ok {off : Nat} {rip : Word} {abs : AbsState}
    {o : Op} {args : List Arg} {inSec : Sec}
    (h : (if (o.form == .MC) = true then
        if (abs.gpr.getGpr .rcx != .pub) = true then
          throw { offset := off, rip := rip, operation := some (.op o args), kind := .secretShiftCount }
        else pure ()
      else match args with
        | [_, .imm _] => pure ()
        | _ => if (inSec != .pub) = true then
            throw { offset := off, rip := rip, operation := some (.op o args), kind := .secretShiftCount }
          else pure ()) = (Except.ok () : Except CtViolation Unit)) :
    (o.form = .MC → abs.gpr.getGpr .rcx = .pub) ∧
    (o.form ≠ .MC → (∃ a0 v, args = [a0, .imm v]) ∨ inSec = .pub) := by
  constructor
  · intro hform
    have hmc : (o.form == .MC) = true := by simp [hform]
    simp only [hmc, ↓reduceIte] at h
    exact sec_ne_pub_throw_ok h
  · intro hform
    have hf' : (o.form == .MC) = false := beq_false_of_ne hform
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr (sec_ne_pub_throw_ok h)

private theorem vexShift_mnem_check_ok {off : Nat} {rip : Word} {abs : AbsState}
    {o : Op} {args : List Arg} {inSec : Sec}
    (h : (match args with
      | [_, _, .reg cnt] =>
          if (abs.gpr.getGpr cnt != .pub) = true then
            throw { offset := off, rip := rip, operation := some (.op o args), kind := .secretShiftCount }
          else pure ()
      | _ => if (inSec != .pub) = true then
          throw { offset := off, rip := rip, operation := some (.op o args), kind := .secretShiftCount }
        else pure ()) = (Except.ok () : Except CtViolation Unit)) :
    (∃ a0 a1 cnt, args = [a0, a1, .reg cnt] ∧ abs.gpr.getGpr cnt = .pub) ∨ inSec = .pub := by
  split at h
  · exact Or.inl ⟨_, _, _, rfl, sec_ne_pub_throw_ok h⟩
  · exact Or.inr (sec_ne_pub_throw_ok h)

private theorem checkScalarMnem_sound {off : Nat} {rip : Word} {abs : AbsState}
    {o : Op} {args : List Arg} {inSec : Sec}
    (h : checkScalarMnem off rip abs o args inSec = .ok ()) :
    ((o.mn = .div ∨ o.mn = .idiv) → inSec = .pub) ∧
    (o.mn = .bsr →
      (match (desc o).slots, args with
       | [_, srcSlot], [_, srcArg] => readSlotsSec abs [srcSlot] [srcArg]
       | _, _ => inSec) = .pub) ∧
    ((o.mn = .shl ∨ o.mn = .shr ∨ o.mn = .sar ∨ o.mn = .rol ∨ o.mn = .ror) →
      (o.form = .MC → abs.gpr.getGpr .rcx = .pub) ∧
      (o.form ≠ .MC → (∃ a0 v, args = [a0, .imm v]) ∨ inSec = .pub)) ∧
    ((o.mn = .shlx ∨ o.mn = .shrx ∨ o.mn = .sarx) →
      (∃ a0 a1 cnt, args = [a0, a1, .reg cnt] ∧ abs.gpr.getGpr cnt = .pub) ∨
      inSec = .pub) := by
  unfold checkScalarMnem at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmn
    rcases hmn with hmn | hmn <;> (rw [hmn] at h; dsimp only at h; exact sec_ne_pub_throw_ok h)
  · intro hmn; rw [hmn] at h; dsimp only at h
    exact sec_ne_pub_throw_ok h
  · intro hmn
    rcases hmn with hmn | hmn | hmn | hmn | hmn <;>
      (rw [hmn] at h; dsimp only at h; exact shift_mnem_check_ok h)
  · intro hmn
    rcases hmn with hmn | hmn | hmn <;>
      (rw [hmn] at h; dsimp only at h; exact vexShift_mnem_check_ok h)

private theorem writeScalarSlotsAbs_flag (before : AbsState) (outSec : Sec)
    (a : AbsState) (ss : List Slot) (as : List Arg) :
    (writeScalarSlotsAbs before outSec a ss as).flag = a.flag := by
  induction ss generalizing a as with
  | nil => rfl
  | cons s ss ih =>
      cases as with
      | nil => rfl
      | cons arg as =>
          unfold writeScalarSlotsAbs
          rw [ih]
          cases s.role <;> cases arg <;> try rfl
          all_goals
            dsimp only [AbsState.writeMem]
            cases before.memAddrStackOff _ with
            | some _ => rfl
            | none => dsimp only; split <;> cases outSec <;> rfl

private theorem writeScalarSlotsAbs_stackReserve (before : AbsState) (outSec : Sec)
    (a : AbsState) (ss : List Slot) (as : List Arg) :
    (writeScalarSlotsAbs before outSec a ss as).stackReserve = a.stackReserve := by
  induction ss generalizing a as with
  | nil => rfl
  | cons s ss ih =>
      cases as with
      | nil => rfl
      | cons arg as =>
          unfold writeScalarSlotsAbs
          rw [ih]
          cases s.role <;> cases arg <;> try rfl
          all_goals
            dsimp only [AbsState.writeMem]
            cases before.memAddrStackOff _ with
            | some _ => rfl
            | none => dsimp only; split <;> cases outSec <;> rfl

private theorem writeImplicitsAbs_flag (outSec : Sec) (a : AbsState) (is : List Implicit) :
    (writeImplicitsAbs outSec a is).flag = a.flag := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
      unfold writeImplicitsAbs
      rw [ih]
      cases i.role.writes <;> rfl

private theorem writeImplicitsAbs_stackReserve (outSec : Sec) (a : AbsState) (is : List Implicit) :
    (writeImplicitsAbs outSec a is).stackReserve = a.stackReserve := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
      unfold writeImplicitsAbs
      rw [ih]
      cases i.role.writes <;> rfl

private theorem writeVecSlotsAbs_flag (before : AbsState) (outSec : Sec)
    (a : AbsState) (ss : List Slot) (as : List Arg) :
    (writeVecSlotsAbs before outSec a ss as).flag = a.flag := by
  induction ss generalizing a as with
  | nil => rfl
  | cons s ss ih =>
      cases as with
      | nil => rfl
      | cons arg as =>
          unfold writeVecSlotsAbs
          rw [ih]
          cases s.role <;> cases arg <;> try rfl
          all_goals
            dsimp only [AbsState.writeMem]
            cases before.memAddrStackOff _ with
            | some _ => rfl
            | none => dsimp only; split <;> cases outSec <;> rfl

private theorem shiftDesc_mc_info (op : ShiftOp) (w : Width) :
    (Table.shiftDesc op w .MC).slots = [Table.rmSlot w .readWrite] ∧
    (Table.shiftDesc op w .MC).implicit = [⟨.rcx, .w8, .read⟩] ∧
    (Table.shiftDesc op w .MC).stack = .none := ⟨rfl, rfl, rfl⟩

private theorem rotateDesc_mc_info (op : RotateOp) (w : Width) :
    (Table.rotateDesc op w .MC).slots = [Table.rmSlot w .readWrite] ∧
    (Table.rotateDesc op w .MC).implicit = [⟨.rcx, .w8, .read⟩] ∧
    (Table.rotateDesc op w .MC).stack = .none := ⟨rfl, rfl, rfl⟩

private theorem shiftDesc_nonMC_info (op : ShiftOp) (w : Width) {f : OpEn} (hf : f ≠ .MC) :
    (Table.shiftDesc op w f).slots = [Table.rmSlot w .readWrite, Table.immSlot .imm8 w] ∧
    (Table.shiftDesc op w f).implicit = [] ∧
    (Table.shiftDesc op w f).stack = .none := by
  cases f <;> first | exact absurd rfl hf | exact ⟨rfl, rfl, rfl⟩

private theorem rotateDesc_nonMC_info (op : RotateOp) (w : Width) {f : OpEn} (hf : f ≠ .MC) :
    (Table.rotateDesc op w f).slots = [Table.rmSlot w .readWrite, Table.immSlot .imm8 w] ∧
    (Table.rotateDesc op w f).implicit = [] ∧
    (Table.rotateDesc op w f).stack = .none := by
  cases f <;> first | exact absurd rfl hf | exact ⟨rfl, rfl, rfl⟩

private theorem scalar_opVarTimeOperands_eq {abs : AbsState}
    {c₁ c₂ : Core} {o : Op} {args : List Arg} {inSec popSec : Sec}
    (hinputs : ExceptMemRel ((readSlotsSec abs (desc o).slots args).join
        ((readImplicitsSec abs (desc o).implicit).join popSec))
      (o.inputs args c₁) (o.inputs args c₂))
    (hinSplit : inSec = .pub →
      (readSlotsSec abs (desc o).slots args).join
        ((readImplicitsSec abs (desc o).implicit).join popSec) = .pub)
    (hdiv : (o.mn = .div ∨ o.mn = .idiv) → inSec = .pub)
    (hbsrDrop : o.mn = .bsr → ∀ {vs₁ vs₂ : List Word},
      o.inputs args c₁ = .ok vs₁ → o.inputs args c₂ = .ok vs₂ → vs₁.drop 1 = vs₂.drop 1) :
    opVarTimeOperands o args c₁ = opVarTimeOperands o args c₂ := by
  unfold opVarTimeOperands
  cases hmn : o.mn with
  | div =>
      have hp := hinSplit (hdiv (Or.inl hmn))
      cases hi₁ : o.inputs args c₁ <;> cases hi₂ : o.inputs args c₂ <;>
        simp only [hi₁, hi₂, ExceptMemRel] at hinputs ⊢
      exact hinputs hp
  | idiv =>
      have hp := hinSplit (hdiv (Or.inr hmn))
      cases hi₁ : o.inputs args c₁ <;> cases hi₂ : o.inputs args c₂ <;>
        simp only [hi₁, hi₂, ExceptMemRel] at hinputs ⊢
      exact hinputs hp
  | bsr =>
      cases hi₁ : o.inputs args c₁ <;> cases hi₂ : o.inputs args c₂ <;>
        simp only [hi₁, hi₂, ExceptMemRel] at hinputs ⊢
      exact hbsrDrop hmn hi₁ hi₂
  | _ => rfl

private theorem scalar_opShiftCount_eq {abs : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {o : Op} {args : List Arg} {inSec : Sec}
    (hinSlot : inSec = .pub → readSlotsSec abs (desc o).slots args = .pub)
    (hshCheck : (o.mn = .shl ∨ o.mn = .shr ∨ o.mn = .sar ∨ o.mn = .rol ∨ o.mn = .ror) →
      (o.form = .MC → abs.gpr.getGpr .rcx = .pub) ∧
      (o.form ≠ .MC → (∃ a0 v, args = [a0, .imm v]) ∨ inSec = .pub))
    (hvshCheck : (o.mn = .shlx ∨ o.mn = .shrx ∨ o.mn = .sarx) →
      (∃ a0 a1 cnt, args = [a0, a1, .reg cnt] ∧ abs.gpr.getGpr cnt = .pub) ∨ inSec = .pub) :
    opShiftCount o args c₁ = opShiftCount o args c₂ := by
  unfold opShiftCount
  cases hmn : o.mn with
  | shl | shr | sar | rol | ror =>
      have hsh := hshCheck (by simp [hmn])
      dsimp only
      by_cases hform : o.form = .MC
      · rw [hform]; dsimp only
        rw [hc.gpr .rcx (hsh.1 hform)]
      · split
        · rename_i heq; exact absurd heq hform
        · rfl
        · rfl
  | shlx | shrx | sarx =>
      have hvsh := hvshCheck (by simp [hmn])
      dsimp only
      split
      · rename_i a0 a1 cnt
        rcases hvsh with ⟨_, _, cnt', heqa, hcntPub⟩ | hinPub
        · injection heqa with _ h1; injection h1 with _ h2
          injection h2 with h3; cases h3
          rw [hc.gpr cnt hcntPub]
        · have hslotPub := hinSlot hinPub
          simp only [hmn, desc, Table.vexShiftDesc, readSlotsSec,
            Table.regSlot, Table.rmSlot] at hslotPub
          have hcntPub : abs.gpr.getGpr cnt = .pub :=
            (Sec.join_eq_pub (Sec.join_eq_pub (Sec.join_eq_pub hslotPub).2).2).1
          rw [hc.gpr cnt hcntPub]
      · rfl
  | rorx | pslld | psrld => rfl
  | _ => rfl

private theorem scalar_semSafeInputs {abs : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {o : Op} {args : List Arg} {inSec popSec : Sec} {vs₁ vs₂ : List Word}
    (hi₁ : o.inputs args c₁ = .ok vs₁) (hi₂ : o.inputs args c₂ = .ok vs₂)
    (hinputs : (readSlotsSec abs (desc o).slots args).join
        ((readImplicitsSec abs (desc o).implicit).join popSec) = .pub → vs₁ = vs₂)
    (hinSplit : inSec = .pub →
      (readSlotsSec abs (desc o).slots args).join
        ((readImplicitsSec abs (desc o).implicit).join popSec) = .pub)
    (hdiv : (o.mn = .div ∨ o.mn = .idiv) → inSec = .pub)
    (hbsrDrop : o.mn = .bsr → vs₁.drop 1 = vs₂.drop 1)
    (hshCheck : (o.mn = .shl ∨ o.mn = .shr ∨ o.mn = .sar ∨ o.mn = .rol ∨ o.mn = .ror) →
      (o.form = .MC → abs.gpr.getGpr .rcx = .pub) ∧
      (o.form ≠ .MC → (∃ a0 v, args = [a0, .imm v]) ∨ inSec = .pub))
    (hvshCheck : (o.mn = .shlx ∨ o.mn = .shrx ∨ o.mn = .sarx) →
      (∃ a0 a1 cnt, args = [a0, a1, .reg cnt] ∧ abs.gpr.getGpr cnt = .pub) ∨ inSec = .pub) :
    SemSafeInputs o vs₁ vs₂ := by
  refine ⟨op_inputs_length_eq hi₁ hi₂, ?_, hbsrDrop, ?_, ?_⟩
  · intro hmn; exact hinputs (hinSplit (hdiv hmn))
  · intro hmn
    have hsh := hshCheck hmn
    by_cases hform : o.form = .MC
    · have hrcx := hc.gpr .rcx (hsh.1 hform)
      have hdesc : (desc o).slots = [Table.rmSlot o.w .readWrite] ∧
          (desc o).implicit = [⟨.rcx, .w8, .read⟩] ∧ (desc o).stack = .none := by
        rcases hmn with hmn | hmn | hmn | hmn | hmn <;> rw [desc, hmn, hform]
        · exact shiftDesc_mc_info .shl o.w
        · exact shiftDesc_mc_info .shr o.w
        · exact shiftDesc_mc_info .sar o.w
        · exact rotateDesc_mc_info .rol o.w
        · exact rotateDesc_mc_info .ror o.w
      simp only [Op.inputs, hdesc.1, hdesc.2.1, hdesc.2.2, readImplicits, List.filterMap,
        Role.reads, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hi₁ hi₂
      cases args with
      | nil => simp [readSlots] at hi₁ hi₂; cases hi₁; cases hi₂; rfl
      | cons a0 _ =>
          simp only [readSlots, Table.rmSlot, bind, Except.bind, pure, Except.pure] at hi₁ hi₂
          cases hl1 : a0.load c₁ o.w <;> simp only [hl1] at hi₁
          · cases hi₁
          · cases hl2 : a0.load c₂ o.w <;> simp only [hl2] at hi₂
            · cases hi₂
            · cases hi₁; cases hi₂; simp [hrcx]
    · rcases hsh.2 hform with ⟨a0, v, rfl⟩ | hinPub
      · have hdesc : (desc o).slots = [Table.rmSlot o.w .readWrite, Table.immSlot .imm8 o.w] ∧
            (desc o).implicit = [] ∧ (desc o).stack = .none := by
          rcases hmn with hmn | hmn | hmn | hmn | hmn <;> rw [desc, hmn]
          · exact shiftDesc_nonMC_info .shl o.w hform
          · exact shiftDesc_nonMC_info .shr o.w hform
          · exact shiftDesc_nonMC_info .sar o.w hform
          · exact rotateDesc_nonMC_info .rol o.w hform
          · exact rotateDesc_nonMC_info .ror o.w hform
        simp only [Op.inputs, hdesc.1, hdesc.2.1, hdesc.2.2, readSlots, readImplicits,
          List.filterMap, List.append_nil, Table.rmSlot, Table.immSlot, bind, Except.bind,
          pure, Except.pure] at hi₁ hi₂
        have himm₁ : (Arg.imm v).load c₁ o.w = .ok v := rfl
        have himm₂ : (Arg.imm v).load c₂ o.w = .ok v := rfl
        rw [himm₁] at hi₁; rw [himm₂] at hi₂
        cases hl1 : a0.load c₁ o.w <;> simp only [hl1] at hi₁
        · cases hi₁
        · cases hl2 : a0.load c₂ o.w <;> simp only [hl2] at hi₂
          · cases hi₂
          · cases hi₁; cases hi₂; rfl
      · rw [hinputs (hinSplit hinPub)]
  · intro hmn
    rcases hvshCheck hmn with ⟨a0, a1, cnt, rfl, hcntPub⟩ | hinPub
    · have hcntEq := hc.gpr cnt hcntPub
      have hdesc : (desc o).slots =
          [Table.regSlot o.w .write, Table.rmSlot o.w .read, Table.regSlot o.w .read] ∧
          (desc o).implicit = [] ∧ (desc o).stack = .none := by
        rcases hmn with hmn | hmn | hmn <;> rw [desc, hmn] <;> exact ⟨rfl, rfl, rfl⟩
      simp only [Op.inputs, hdesc.1, hdesc.2.1, hdesc.2.2, readSlots, readImplicits,
        List.filterMap, List.append_nil, Table.regSlot, Table.rmSlot, bind, Except.bind,
        pure, Except.pure] at hi₁ hi₂
      have hreg₁ : (Arg.reg cnt).load c₁ o.w = .ok (c₁.readReg cnt) := rfl
      have hreg₂ : (Arg.reg cnt).load c₂ o.w = .ok (c₂.readReg cnt) := rfl
      rw [hreg₁] at hi₁; rw [hreg₂] at hi₂
      cases hl1 : a1.load c₁ o.w <;> simp only [hl1] at hi₁
      · cases hi₁
      · cases hl2 : a1.load c₂ o.w <;> simp only [hl2] at hi₂
        · cases hi₂
        · cases hi₁; cases hi₂; simp [hcntEq]
    · rw [hinputs (hinSplit hinPub)]

private theorem bsr_drop_sound {abs : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {o : Op} {args : List Arg} {inSec popSec : Sec} {vs₁ vs₂ : List Word}
    (hmn : o.mn = .bsr)
    (haddr : checkSlotAddresses abs (desc o).slots args = none)
    (hsrc : (match (desc o).slots, args with
      | [_, srcSlot], [_, srcArg] => readSlotsSec abs [srcSlot] [srcArg]
      | _, _ => inSec) = .pub)
    (hinputs : ExceptMemRel ((readSlotsSec abs (desc o).slots args).join
        ((readImplicitsSec abs (desc o).implicit).join popSec))
      (o.inputs args c₁) (o.inputs args c₂))
    (hinSplit : inSec = .pub →
      (readSlotsSec abs (desc o).slots args).join
        ((readImplicitsSec abs (desc o).implicit).join popSec) = .pub)
    (hi₁ : o.inputs args c₁ = .ok vs₁) (hi₂ : o.inputs args c₂ = .ok vs₂) :
    vs₁.drop 1 = vs₂.drop 1 := by
  cases hargs : args with
  | cons a0 rest =>
      cases rest with
      | cons a1 tail =>
          cases tail with
          | nil =>
              simp only [hmn, desc, Table.bsrDesc, hargs] at hsrc hi₁ hi₂ haddr
              simp only [Op.inputs, desc, hmn, Table.bsrDesc, readImplicits, List.filterMap,
                List.append_nil, bind, Except.bind, pure, Except.pure] at hi₁ hi₂
              have haddr1 : checkSlotAddresses abs [Table.rmSlot o.w .read] [a1] = none := by
                unfold checkSlotAddresses at haddr
                cases a0 <;> simp only [Table.regSlot] at haddr
                · exact haddr
                · exact haddr
                · split at haddr
                  · exact haddr
                  · cases haddr
                · exact haddr
              have hrs1 := readSlots_sound hc [Table.rmSlot o.w .read] [a1] haddr1
              unfold readSlots at hi₁ hi₂
              simp only [Table.regSlot, bind, Except.bind, pure, Except.pure] at hi₁ hi₂
              cases ha01 : a0.load c₁ o.w <;> simp only [ha01] at hi₁
              · cases hi₁
              · cases ha02 : a0.load c₂ o.w <;> simp only [ha02] at hi₂
                · cases hi₂
                · cases hr1 : readSlots c₁ [Table.rmSlot o.w .read] [a1] <;> simp only [hr1] at hi₁
                  · cases hi₁
                  · cases hr2 : readSlots c₂ [Table.rmSlot o.w .read] [a1] <;> simp only [hr2] at hi₂
                    · cases hi₂
                    · simp only [hr1, hr2, ExceptMemRel] at hrs1
                      cases hi₁; cases hi₂
                      exact hrs1 hsrc
          | cons _ _ =>
              simp only [hmn, desc, Table.bsrDesc, hargs] at hsrc
              rw [hi₁, hi₂] at hinputs; rw [hinputs (hinSplit hsrc)]
      | nil =>
          simp only [hmn, desc, Table.bsrDesc, hargs] at hsrc
          rw [hi₁, hi₂] at hinputs; rw [hinputs (hinSplit hsrc)]
  | nil =>
      simp only [hmn, desc, Table.bsrDesc, hargs] at hsrc
      rw [hi₁, hi₂] at hinputs; rw [hinputs (hinSplit hsrc)]

private theorem coreLowEquiv_updateFlagsForOp {a : AbsState} {textBase returnRip rsp₀ : Word}
    {c₁ c₂ : Core} {o : Op} {args : List Arg} {eff : Flag → FlagEffect} {s : Sec}
    (h : CoreLowEquiv a textBase returnRip rsp₀ c₁ c₂) :
    CoreLowEquiv (a.updateFlagsForOp o args eff s) textBase returnRip rsp₀ c₁ c₂ :=
  { gpr := h.gpr, spOff := h.spOff, bufOff := h.bufOff, xmm := h.xmm, readable := h.readable,
    writable := h.writable, roMem := h.roMem, rwMem := h.rwMem, pubStack := h.pubStack,
    pubRegions := h.pubRegions, retSlots := h.retSlots }

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Relational soundness for one non-control table row `o` checked by `checkLinearOp`. -/
theorem checkLinearOp_sound {off : Nat} {rip textBase returnRip rsp₀ : Word}
    {abs post : AbsState} {o : Op} {args : List Arg} {s₁ s₂ : ByteEval.State}
    (heq : LowEquiv abs textBase returnRip rsp₀ s₁ s₂)
    (hchk : checkLinearOp off rip abs o args = .ok post) :
    o.reads args s₁.core = o.reads args s₂.core ∧
    o.writes args s₁.core = o.writes args s₂.core ∧
    opVarTimeOperands o args s₁.core = opVarTimeOperands o args s₂.core ∧
    opShiftCount o args s₁.core = opShiftCount o args s₂.core ∧
    match o.exec args s₁.core s₁.flags, o.exec args s₂.core s₂.flags with
    | .error f₁, .error f₂ => f₁ = f₂
    | .ok (c₁', fl₁'), .ok (c₂', fl₂') =>
        CoreLowEquiv post textBase returnRip rsp₀ c₁' c₂' ∧
        FlagsSameDefined fl₁' fl₂' ∧
        (∀ fl, post.flag.get fl = .pub → fl₁'.get fl = fl₂'.get fl)
    | _, _ => False := by
  unfold checkLinearOp at hchk
  simp only [isHwFpOp_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hchk
  cases haddr : checkSlotAddresses abs (desc o).slots args with
  | some bad =>
      simp only [haddr] at hchk
      cases hchk
  | none =>
      simp only [haddr] at hchk
      have hrsp : (desc o).stack ≠ .none → abs.gpr.getGpr .rsp = .pub := by
        intro hne
        cases hs : abs.gpr.getGpr .rsp with
        | pub => rfl
        | secret =>
            have h1 : (((desc o).stack != .none) && (abs.gpr.getGpr .rsp != .pub)) = true := by
              simp [hne, hs]
            simp only [h1, ↓reduceIte] at hchk
            cases hchk
      have hcondRsp : (((desc o).stack != .none) && (abs.gpr.getGpr .rsp != .pub)) = false := by
        cases hst : (desc o).stack with
        | none => rfl
        | push | pop => simp [hrsp (by rw [hst]; decide)]
      simp only [hcondRsp, Bool.false_eq_true, ↓reduceIte] at hchk
      have hreads : o.reads args s₁.core = o.reads args s₂.core := by
        unfold Op.reads Op.pops
        rw [slotReads_eq heq.core _ _ haddr]
        cases hst : (desc o).stack with
        | none | push => rfl
        | pop => rw [heq.core.gpr .rsp (hrsp (by rw [hst]; decide))]
      have hwrites : o.writes args s₁.core = o.writes args s₂.core := by
        unfold Op.writes Op.pushes
        rw [slotWrites_eq heq.core _ _ haddr]
        cases hst : (desc o).stack with
        | none | pop => rfl
        | push => rw [heq.core.gpr .rsp (hrsp (by rw [hst]; decide))]
      cases hvec : (desc o).vecSem with
      | some f =>
          simp only [hvec, pure, Except.pure, Except.ok.injEq] at hchk
          subst hchk
          obtain ⟨hvt, hsc⟩ := vecSem_not_varTime hvec args s₁.core s₂.core
          refine ⟨hreads, hwrites, hvt, hsc, ?_⟩
          have hflOut := vecSem_flagsOut_unchanged hvec
          have hmergeEq : ∀ (fl c : ByteEval.Flags), fl.merge (desc o).flagsOut c = fl := by
            intro fl c; rw [hflOut]; cases fl; rfl
          unfold Op.exec Op.run
          simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError]
          by_cases hsz : isVecSelfZero o args = true
          · simp only [hsz, ↓reduceIte]
            obtain ⟨x, f', _, hf', hr₁, hr₂, hv₁, hv₂⟩ := isVecSelfZero_eq hsz s₁.core s₂.core
            rw [hvec] at hf'; cases hf'
            simp only [hr₁, hr₂, hv₁, hv₂]
            have hwv := writeVecSlots_sound heq.core abs s₁.core s₂.core (desc o).slots args
              [.vec 0] [.vec 0] heq.core haddr (fun _ => rfl) (outSec := .pub)
            cases h1 : writeVecSlots s₁.core s₁.core (desc o).slots args [.vec 0] <;>
              cases h2 : writeVecSlots s₂.core s₂.core (desc o).slots args [.vec 0] <;>
              simp only [h1, h2, ExceptCoreRel] at hwv ⊢
            · rw [hwv]
            · rw [hmergeEq, hmergeEq]
              refine ⟨hwv, heq.flagDef, fun fl hfl => heq.flagPub fl ?_⟩
              rwa [writeVecSlotsAbs_flag] at hfl
          · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
            have hrv := readVecSlots_sound heq.core (desc o).slots args haddr
            cases h1 : readVecSlots s₁.core (desc o).slots args <;>
              cases h2 : readVecSlots s₂.core (desc o).slots args <;>
              simp only [h1, h2, ExceptMemRel] at hrv ⊢
            · rw [hrv]
            · rename_i vs₁ vs₂
              have hwv := writeVecSlots_sound heq.core abs s₁.core s₂.core (desc o).slots args
                (f vs₁) (f vs₂) heq.core haddr (fun hp => by rw [hrv hp])
                (outSec := readSlotsSec abs (desc o).slots args)
              cases hw1 : writeVecSlots s₁.core s₁.core (desc o).slots args (f vs₁) <;>
                cases hw2 : writeVecSlots s₂.core s₂.core (desc o).slots args (f vs₂) <;>
                simp only [hw1, hw2, ExceptCoreRel] at hwv ⊢
              · rw [hwv]
              · rw [hmergeEq, hmergeEq]
                refine ⟨hwv, heq.flagDef, fun fl hfl => heq.flagPub fl ?_⟩
                rwa [writeVecSlotsAbs_flag] at hfl
      | none =>
          simp only [hvec] at hchk
          let slotSec := readSlotsSec abs (desc o).slots args
          let impSec := readImplicitsSec abs (desc o).implicit
          let flagInSec := readFlagsSec abs (desc o).flagsIn
          let popSec := match (desc o).stack with
            | .pop => match abs.spOff.getGpr .rsp with
                      | some curSp => abs.readStackSec curSp 8
                      | none => abs.anyMemSec
            | .push | .none => .pub
          let inSec := slotSec.join (impSec.join (flagInSec.join popSec))
          obtain ⟨⟨⟩, hcm, hchk⟩ := except_bind_eq_ok hchk
          have hcm : checkScalarMnem off rip abs o args inSec = .ok () := hcm
          simp only [pure, Except.pure, Except.ok.injEq] at hchk
          have hmnChecks := checkScalarMnem_sound hcm
          have hinputs := op_inputs_sound heq.core o args haddr hrsp
          have hinSplit : inSec = .pub →
              (slotSec.join (impSec.join popSec) = .pub) ∧ flagInSec = .pub := by
            intro hp
            have ⟨h1, h2⟩ := Sec.join_eq_pub hp
            have ⟨h3, h4⟩ := Sec.join_eq_pub h2
            have ⟨h5, h6⟩ := Sec.join_eq_pub h4
            exact ⟨by simp [h1, h3, h6], h5⟩
          have hbsrDrop : o.mn = .bsr →
              ∀ {vs₁ vs₂ : List Word},
                o.inputs args s₁.core = .ok vs₁ → o.inputs args s₂.core = .ok vs₂ →
                vs₁.drop 1 = vs₂.drop 1 :=
            fun hmn {_ _} hi₁ hi₂ =>
              bsr_drop_sound heq.core hmn haddr (hmnChecks.2.1 hmn) hinputs
                (fun hp => (hinSplit hp).1) hi₁ hi₂
          have hvt : opVarTimeOperands o args s₁.core = opVarTimeOperands o args s₂.core :=
            scalar_opVarTimeOperands_eq hinputs (fun hp => (hinSplit hp).1)
              hmnChecks.1 hbsrDrop
          have hsc : opShiftCount o args s₁.core = opShiftCount o args s₂.core :=
            scalar_opShiftCount_eq heq.core (fun hp => (Sec.join_eq_pub hp).1)
              hmnChecks.2.2.1 hmnChecks.2.2.2
          refine ⟨hreads, hwrites, hvt, hsc, ?_⟩
          unfold Op.exec Op.run
          simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError]
          let outSec := if isScalarSelfZero o args then .pub else inSec
          cases hi₁ : o.inputs args s₁.core <;> cases hi₂ : o.inputs args s₂.core <;>
            simp only [hi₁, hi₂, ExceptMemRel] at hinputs ⊢
          · rw [hinputs]
          · rename_i vs₁ vs₂
            have hobsDef : FlagsSameDefined (s₁.flags.restrict (desc o).flagsIn)
                (s₂.flags.restrict (desc o).flagsIn) :=
              flags_restrict_sameDefined heq.flagDef (desc o).flagsIn
            have hsafe : SemSafeInputs o vs₁ vs₂ :=
              scalar_semSafeInputs heq.core hi₁ hi₂ hinputs (fun hp => (hinSplit hp).1)
                hmnChecks.1 (fun hmn => hbsrDrop hmn hi₁ hi₂)
                hmnChecks.2.2.1 hmnChecks.2.2.2
            have hsemRel := sem_ct_sound o hsafe hobsDef
            have hsemEq : outSec = .pub →
                (desc o).sem ⟨vs₁, s₁.flags.restrict (desc o).flagsIn⟩ =
                (desc o).sem ⟨vs₂, s₂.flags.restrict (desc o).flagsIn⟩ := by
              intro hp
              by_cases hsz : isScalarSelfZero o args = true
              · obtain ⟨r, out, _, hi1', hi2', hs1', hs2'⟩ :=
                  isScalarSelfZero_sem_eq hsz s₁.core s₂.core
                    (s₁.flags.restrict (desc o).flagsIn) (s₂.flags.restrict (desc o).flagsIn)
                rw [hi1'] at hi₁; cases hi₁
                rw [hi2'] at hi₂; cases hi₂
                rw [hs1', hs2']
              · simp only [outSec, hsz, Bool.false_eq_true, ↓reduceIte] at hp
                obtain ⟨h1, h2⟩ := hinSplit hp
                rw [hinputs h1, flags_restrict_eq_of_pub heq.flagPub h2]
            cases hs₁ : (desc o).sem ⟨vs₁, s₁.flags.restrict (desc o).flagsIn⟩ <;>
              cases hs₂ : (desc o).sem ⟨vs₂, s₂.flags.restrict (desc o).flagsIn⟩ <;>
              simp only [hs₁, hs₂, ExceptSemRel] at hsemRel ⊢
            · rw [hsemRel]
            · rename_i out₁ out₂
              have houtEq : outSec = .pub → out₁ = out₂ := by
                intro hp
                have h := hsemEq hp
                rw [hs₁, hs₂, Except.ok.injEq] at h
                exact h
              have hstage := op_stage_sound heq.core o outSec out₁ out₂ hrsp
                (fun hp => by rw [houtEq hp])
              cases hst₁ : o.stage s₁.core out₁ <;> cases hst₂ : o.stage s₂.core out₂ <;>
                simp only [hst₁, hst₂, ExceptCoreRel] at hstage ⊢
              · rw [hstage]
              · rename_i st₁ st₂
                have hws := writeSlots_sound heq.core _ st₁ st₂ (desc o).slots args
                  out₁.results out₂.results hstage haddr (fun hp => by rw [houtEq hp]) (outSec := outSec)
                cases hw₁ : writeSlots s₁.core st₁ (desc o).slots args out₁.results <;>
                  cases hw₂ : writeSlots s₂.core st₂ (desc o).slots args out₂.results <;>
                  simp only [hw₁, hw₂, ExceptCoreRel] at hws ⊢
                · rw [hws]
                · rename_i w₁ w₂
                  have hwi := writeImplicits_sound _ w₁ w₂ (desc o).implicit
                    out₁.implicit out₂.implicit hws (fun hp => by rw [houtEq hp]) (outSec := outSec)
                  have hrun₁ : o.run args s₁.core (s₁.flags.restrict (desc o).flagsIn) =
                      .ok (writeImplicits w₁ (desc o).implicit out₁.implicit, out₁) := by
                    simp [Op.run, hvec, hi₁, hs₁, hst₁, hw₁, bind, Except.bind, pure, Except.pure,
                      Except.mapError]
                  have hrun₂ : o.run args s₂.core (s₂.flags.restrict (desc o).flagsIn) =
                      .ok (writeImplicits w₂ (desc o).implicit out₂.implicit, out₂) := by
                    simp [Op.run, hvec, hi₂, hs₂, hst₂, hw₂, bind, Except.bind, pure, Except.pure,
                      Except.mapError]
                  have hstageRes : (match (desc o).stack with
                    | .push =>
                        let afterWrite :=
                          match abs.spOff.getGpr .rsp with
                          | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
                          | none => abs.writeGeneralMem outSec
                        { afterWrite with
                          gpr := afterWrite.gpr.setGpr .rsp .pub
                          spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
                          bufOff := afterWrite.bufOff.setGpr .rsp none }
                    | .pop =>
                        { abs with
                          gpr := abs.gpr.setGpr .rsp .pub
                          spOff := abs.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· + 8))
                          bufOff := abs.bufOff.setGpr .rsp none }
                    | .none => abs).stackReserve = abs.stackReserve := by
                    cases (desc o).stack with
                    | none | pop => rfl
                    | push =>
                        cases abs.spOff.getGpr .rsp with
                        | some _ => rfl
                        | none => cases outSec <;> rfl
                  have hresEq : abs.stackReserve =
                      (writeImplicitsAbs outSec (writeScalarSlotsAbs abs outSec
                        (match (desc o).stack with
                          | .push =>
                              let afterWrite :=
                                match abs.spOff.getGpr .rsp with
                                | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
                                | none => abs.writeGeneralMem outSec
                              { afterWrite with
                                gpr := afterWrite.gpr.setGpr .rsp .pub
                                spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
                                bufOff := afterWrite.bufOff.setGpr .rsp none }
                          | .pop =>
                              { abs with
                                gpr := abs.gpr.setGpr .rsp .pub
                                spOff := abs.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· + 8))
                                bufOff := abs.bufOff.setGpr .rsp none }
                          | .none => abs)
                        (desc o).slots args) (desc o).implicit).stackReserve := by
                    rw [writeImplicitsAbs_stackReserve, writeScalarSlotsAbs_stackReserve, hstageRes]
                  have hsp := applySpOffTracking_sound heq.core hwi hresEq hrun₁ hrun₂
                  have hflDef' := flags_merge_sameDefined heq.flagDef hsemRel (desc o).flagsOut
                  have hstageFl : (match (desc o).stack with
                    | .push =>
                        let afterWrite :=
                          match abs.spOff.getGpr .rsp with
                          | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
                          | none => abs.writeGeneralMem outSec
                        { afterWrite with
                          gpr := afterWrite.gpr.setGpr .rsp .pub
                          spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
                          bufOff := afterWrite.bufOff.setGpr .rsp none }
                    | .pop =>
                        { abs with
                          gpr := abs.gpr.setGpr .rsp .pub
                          spOff := abs.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· + 8))
                          bufOff := abs.bufOff.setGpr .rsp none }
                    | .none => abs).flag = abs.flag := by
                    cases (desc o).stack with
                    | none | pop => rfl
                    | push =>
                        cases abs.spOff.getGpr .rsp with
                        | some _ => rfl
                        | none => cases outSec <;> rfl
                  have hpostEq : post =
                      let staged := match (desc o).stack with
                        | .push =>
                            let afterWrite :=
                              match abs.spOff.getGpr .rsp with
                              | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
                              | none => abs.writeGeneralMem outSec
                            { afterWrite with
                              gpr := afterWrite.gpr.setGpr .rsp .pub
                              spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
                              bufOff := afterWrite.bufOff.setGpr .rsp none }
                        | .pop =>
                            { abs with
                              gpr := abs.gpr.setGpr .rsp .pub
                              spOff := abs.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· + 8))
                              bufOff := abs.bufOff.setGpr .rsp none }
                        | .none => abs
                      let afterSlots := writeScalarSlotsAbs abs outSec staged (desc o).slots args
                      let afterImps := writeImplicitsAbs outSec afterSlots (desc o).implicit
                      let afterSp := applySpOffTracking abs afterImps o args
                      afterSp.updateFlagsForOp o args (desc o).flagsOut outSec := by
                    rw [← hchk]
                    by_cases h1 : isScalarSelfZero o args = true
                    · simp only [outSec, h1, ↓reduceIte]; rfl
                    · simp only [outSec, h1, Bool.false_eq_true, ↓reduceIte]; rfl
                  rw [hpostEq]
                  refine ⟨coreLowEquiv_updateFlagsForOp hsp, hflDef', fun fl hfl => ?_⟩
                  apply flags_merge_pub_forOp (abs := abs) heq.flagPub
                    (fun hp => by rw [houtEq hp]) (desc o).flagsOut fl
                  simpa only [AbsState.updateFlagsForOp, FlagMap.get_ofFlag, applySpOffTracking_flag,
                    writeImplicitsAbs_flag, writeScalarSlotsAbs_flag, hstageFl] using hfl

end IxCC.X86.Ct
