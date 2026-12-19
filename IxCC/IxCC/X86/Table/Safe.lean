import IxCC.X86.Table.Rows

/-!
# Row safety preconditions

Each row's `safe` field is a decidable precondition under which its
semantic function cannot fault. `Op.safe_ok` proves that for every row, so a
compiler that establishes `safe` (a nonzero divisor above `div`'s high half,
defined flags for `jcc`, `setcc` and `cmovcc`) knows the row succeeds on its
inputs. The rows without a precondition never fault semantically; they can
still fault on memory, which footprints and permissions handle.
-/

namespace IxCC.X86

namespace Table

theorem aluSem_ok (operation : AluOp) (width : Width) (input : SemIn) :
    ∃ out, aluSem operation width input = .ok out := by
  unfold aluSem
  split <;> exact ⟨_, rfl⟩

theorem cmpSem_ok (width : Width) (input : SemIn) : ∃ out, cmpSem width input = .ok out := by
  unfold cmpSem
  split <;> exact ⟨_, rfl⟩

theorem Arith.sem_ok (arith : Arith) (width : Width) (input : SemIn) :
    ∃ out, arith.sem width input = .ok out := by
  cases hoperation : arith.operation with
  | some operation => simpa [Arith.sem, hoperation] using aluSem_ok operation width input
  | none => simpa [Arith.sem, hoperation] using cmpSem_ok width input

theorem moveSem_ok (input : SemIn) : ∃ out, moveSem input = .ok out := by
  unfold moveSem
  split <;> exact ⟨_, rfl⟩

theorem zeroExtendSem_ok (source : Width) (input : SemIn) : ∃ out, zeroExtendSem source input = .ok out := by
  unfold zeroExtendSem
  split <;> exact ⟨_, rfl⟩

theorem signExtendSem_ok (source : Width) (input : SemIn) : ∃ out, signExtendSem source input = .ok out := by
  unfold signExtendSem
  split <;> exact ⟨_, rfl⟩

theorem notSem_ok (input : SemIn) : ∃ out, notSem input = .ok out := by
  unfold notSem
  split <;> exact ⟨_, rfl⟩

theorem negSem_ok (width : Width) (input : SemIn) : ∃ out, negSem width input = .ok out := by
  unfold negSem
  split <;> exact ⟨_, rfl⟩

theorem decSem_ok (width : Width) (input : SemIn) : ∃ out, decSem width input = .ok out := by
  unfold decSem
  split <;> exact ⟨_, rfl⟩

theorem bswapSem_ok (width : Width) (input : SemIn) : ∃ out, bswapSem width input = .ok out := by
  unfold bswapSem
  split <;> exact ⟨_, rfl⟩

theorem popcntSem_ok (width : Width) (input : SemIn) : ∃ out, popcntSem width input = .ok out := by
  unfold popcntSem
  split <;> exact ⟨_, rfl⟩

theorem lzcntSem_ok (width : Width) (input : SemIn) : ∃ out, lzcntSem width input = .ok out := by
  unfold lzcntSem
  split <;> exact ⟨_, rfl⟩

theorem tzcntSem_ok (width : Width) (input : SemIn) : ∃ out, tzcntSem width input = .ok out := by
  unfold tzcntSem
  split <;> exact ⟨_, rfl⟩

theorem signExtendToRdxSem_ok (width : Width) (input : SemIn) :
    ∃ out, signExtendToRdxSem width input = .ok out := by
  unfold signExtendToRdxSem
  split <;> exact ⟨_, rfl⟩

/-- `idiv` succeeds under its precondition: nonzero divisor and quotient within signed `width` bits. -/
theorem idivSem_ok (width : Width) (input : SemIn) (safe : idivSafe width input = true) :
    ∃ out, idivSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  match args, safe with
  | [divisor, low, high], safe =>
      obtain ⟨⟨q, r⟩, hres⟩ := Option.isSome_iff_exists.mp safe
      simp only [idivSem, hres]
      exact ⟨_, rfl⟩
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => exact ⟨_, rfl⟩

theorem rorxSem_ok (width : Width) (input : SemIn) : ∃ out, rorxSem width input = .ok out := by
  unfold rorxSem
  split <;> exact ⟨_, rfl⟩

theorem vexShiftSem_ok (op : ShiftOp) (width : Width) (input : SemIn) :
    ∃ out, vexShiftSem op width input = .ok out := by
  unfold vexShiftSem
  split <;> exact ⟨_, rfl⟩

theorem mulxSem_ok (width : Width) (input : SemIn) : ∃ out, mulxSem width input = .ok out := by
  unfold mulxSem
  split <;> exact ⟨_, rfl⟩

theorem adcxSem_ok (width : Width) (input : SemIn) (safe : input.flags.carry.isSome = true) :
    ∃ out, adcxSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.mp safe
  simp only at hcf
  match args with
  | [left, right] => simp [adcxSem, hcf]
  | [] | [_] | _ :: _ :: _ :: _ => exact ⟨_, rfl⟩

theorem adoxSem_ok (width : Width) (input : SemIn) (safe : input.flags.overflow.isSome = true) :
    ∃ out, adoxSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨of_, hof⟩ := Option.isSome_iff_exists.mp safe
  simp only at hof
  match args with
  | [left, right] => simp [adoxSem, hof]
  | [] | [_] | _ :: _ :: _ :: _ => exact ⟨_, rfl⟩

theorem adcSem_ok (width : Width) (input : SemIn) (safe : input.flags.carry.isSome = true) :
    ∃ out, adcSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.mp safe
  simp only at hcf
  match args with
  | [left, right] => simp [adcSem, hcf]
  | [] | [_] | _ :: _ :: _ :: _ => exact ⟨_, rfl⟩

theorem sbbSem_ok (width : Width) (input : SemIn) (safe : input.flags.carry.isSome = true) :
    ∃ out, sbbSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.mp safe
  simp only at hcf
  match args with
  | [left, right] => simp [sbbSem, hcf]
  | [] | [_] | _ :: _ :: _ :: _ => exact ⟨_, rfl⟩

theorem bsrSem_ok (width : Width) (input : SemIn) (safe : bsrSafe width input = true) :
    ∃ out, bsrSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  match args, safe with
  | [oldDst, src], safe =>
      simp only [bsrSafe, bne_iff_ne, ne_eq] at safe
      have hnz : ((width.truncate src).toNat == 0) = false := beq_false_of_ne safe
      simp only [bsrSem, hnz, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => exact ⟨_, rfl⟩

theorem mulSem_ok (width : Width) (input : SemIn) : ∃ out, mulSem width input = .ok out := by
  unfold mulSem
  split <;> exact ⟨_, rfl⟩

theorem umulSem_ok (width : Width) (input : SemIn) : ∃ out, umulSem width input = .ok out := by
  unfold umulSem
  split <;> exact ⟨_, rfl⟩

theorem testSem_ok (width : Width) (input : SemIn) : ∃ out, testSem width input = .ok out := by
  unfold testSem
  split <;> exact ⟨_, rfl⟩

theorem shiftSem_ok (operation : ShiftOp) (width : Width) (input : SemIn) :
    ∃ out, shiftSem operation width input = .ok out := by
  unfold shiftSem
  split <;> exact ⟨_, rfl⟩

theorem rotateSem_ok (operation : RotateOp) (width : Width) (input : SemIn) :
    ∃ out, rotateSem operation width input = .ok out := by
  unfold rotateSem
  split <;> exact ⟨_, rfl⟩

/-- `div` succeeds under its precondition: a nonzero divisor above the high
half of the dividend. -/
theorem divSem_ok (width : Width) (input : SemIn) (safe : divSafe width input = true) :
    ∃ out, divSem width input = .ok out := by
  obtain ⟨args, flags⟩ := input
  match args, safe with
  | [divisor, low, high], safe =>
      simp only [divSafe, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at safe
      have fits : ((width.truncate divisor).toNat == 0 ||
          decide ((width.truncate divisor).toNat ≤ (width.truncate high).toNat)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Nat.not_le]
        exact safe
      simp only [divSem, fits, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => exact ⟨_, rfl⟩

theorem jccSem_ok (condition : Condition) (input : SemIn) (safe : (input.flags.test condition).isSome = true) :
    ∃ out, jccSem condition input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨holds, found⟩ := Option.isSome_iff_exists.mp safe
  simp only at found
  simp [jccSem, found]

theorem setccSem_ok (condition : Condition) (input : SemIn) (safe : (input.flags.test condition).isSome = true) :
    ∃ out, setccSem condition input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨holds, found⟩ := Option.isSome_iff_exists.mp safe
  simp only at found
  simp [setccSem, found]

theorem cmovSem_ok (condition : Condition) (input : SemIn) (safe : (input.flags.test condition).isSome = true) :
    ∃ out, cmovSem condition input = .ok out := by
  obtain ⟨args, flags⟩ := input
  obtain ⟨holds, found⟩ := Option.isSome_iff_exists.mp safe
  simp only at found
  match args with
  | [destination, source] => simp [cmovSem, found]
  | [] | [_] | _ :: _ :: _ :: _ => exact ⟨_, rfl⟩

end Table

open Table in
/-- Every row's semantics succeeds under the row's safety precondition
(`safe_ok`): `div` with a nonzero divisor above the high half,
the flag readers with their condition's flags defined, and every other row
unconditionally. -/
theorem Op.safe_ok (o : Op) (input : SemIn) (safe : (desc o).safe input = true) :
    ∃ out, (desc o).sem input = .ok out := by
  cases hmn : o.mn with
  | add | or | and | sub | xor | cmp =>
      cases hform : o.form <;> simp only [desc, hmn, hform, arithDesc] at safe ⊢ <;> exact Arith.sem_ok _ _ _
  | adc =>
      cases hform : o.form <;> simp only [desc, hmn, hform, adcDesc, carryArithDesc] at safe ⊢ <;> exact adcSem_ok _ _ safe
  | sbb =>
      cases hform : o.form <;> simp only [desc, hmn, hform, sbbDesc, carryArithDesc] at safe ⊢ <;> exact sbbSem_ok _ _ safe
  | test =>
      cases hform : o.form <;> simp only [desc, hmn, hform, testDesc] at safe ⊢ <;> exact testSem_ok _ _
  | not => simp only [desc, hmn, notDesc] at safe ⊢; exact notSem_ok _
  | neg => simp only [desc, hmn, negDesc] at safe ⊢; exact negSem_ok _ _
  | dec => simp only [desc, hmn, decDesc] at safe ⊢; exact decSem_ok _ _
  | shl | shr | sar =>
      cases hform : o.form <;> simp only [desc, hmn, hform, shiftDesc] at safe ⊢ <;> exact shiftSem_ok _ _ _
  | rol | ror =>
      cases hform : o.form <;> simp only [desc, hmn, hform, rotateDesc] at safe ⊢ <;> exact rotateSem_ok _ _ _
  | bswap => simp only [desc, hmn, bswapDesc] at safe ⊢; exact bswapSem_ok _ _
  | bsr => simp only [desc, hmn, bsrDesc] at safe ⊢; exact bsrSem_ok _ _ safe
  | lzcnt => simp only [desc, hmn, lzcntDesc] at safe ⊢; exact lzcntSem_ok _ _
  | tzcnt => simp only [desc, hmn, tzcntDesc] at safe ⊢; exact tzcntSem_ok _ _
  | mov =>
      cases hform : o.form <;> simp only [desc, hmn, hform, movDesc] at safe ⊢ <;> exact moveSem_ok _
  | movzx => simp only [desc, hmn, movzxDesc] at safe ⊢; exact zeroExtendSem_ok _ _
  | movsx => simp only [desc, hmn, movsxDesc] at safe ⊢; exact signExtendSem_ok _ _
  | movsxd => simp only [desc, hmn, movsxdDesc] at safe ⊢; exact signExtendSem_ok _ _
  | lea => simp only [desc, hmn, leaDesc] at safe ⊢; exact moveSem_ok _
  | imul =>
      cases hform : o.form <;> simp only [desc, hmn, hform, imulDesc] at safe ⊢ <;> exact mulSem_ok _ _
  | mul => simp only [desc, hmn, umulDesc] at safe ⊢; exact umulSem_ok _ _
  | div => simp only [desc, hmn, divDesc] at safe ⊢; exact divSem_ok _ _ safe
  | idiv => simp only [desc, hmn, idivDesc] at safe ⊢; exact idivSem_ok _ _ safe
  | cdq => simp only [desc, hmn, cdqDesc] at safe ⊢; exact signExtendToRdxSem_ok _ _
  | cqo => simp only [desc, hmn, cqoDesc] at safe ⊢; exact signExtendToRdxSem_ok _ _
  | setcc => simp only [desc, hmn, setccDesc] at safe ⊢; exact setccSem_ok _ _ safe
  | cmovcc => simp only [desc, hmn, cmovDesc] at safe ⊢; exact cmovSem_ok _ _ safe
  | push => simp only [desc, hmn, pushDesc] at safe ⊢; exact moveSem_ok _
  | pop => simp only [desc, hmn, popDesc] at safe ⊢; exact moveSem_ok _
  | call => simp only [desc, hmn, callDesc] at safe ⊢; exact ⟨_, rfl⟩
  | jmp => simp only [desc, hmn, jmpDesc] at safe ⊢; exact ⟨_, rfl⟩
  | ret => simp only [desc, hmn, retDesc] at safe ⊢; exact ⟨_, rfl⟩
  | jcc => simp only [desc, hmn, jccDesc] at safe ⊢; exact jccSem_ok _ _ safe
  | movdqu => cases hform : o.form <;> simp only [desc, hmn, hform, movdquDesc] at safe ⊢ <;> exact ⟨_, rfl⟩
  | movdqa => simp only [desc, hmn, movdqaDesc] at safe ⊢; exact ⟨_, rfl⟩
  | pxor | por | pand | paddb | paddd | paddq | psubb | psubd | punpckldq | punpckhdq | pcmpeqb | pcmpeqd =>
      simp only [desc, hmn, vecBinDesc] at safe ⊢; exact ⟨_, rfl⟩
  | pslld | psrld => simp only [desc, hmn, vecShift32Desc] at safe ⊢; exact ⟨_, rfl⟩
  | pshufd => simp only [desc, hmn, pshufdDesc] at safe ⊢; exact ⟨_, rfl⟩
  | pmovmskb => simp only [desc, hmn, pmovmskbDesc] at safe ⊢; exact ⟨_, rfl⟩
  | movd => cases hform : o.form <;> simp only [desc, hmn, hform, movdDesc] at safe ⊢ <;> exact ⟨_, rfl⟩
  | movq => cases hform : o.form <;> simp only [desc, hmn, hform, movqDesc] at safe ⊢ <;> exact ⟨_, rfl⟩
  | pshufb => simp only [desc, hmn, pshufbDesc] at safe ⊢; exact ⟨_, rfl⟩
  | popcnt => simp only [desc, hmn, popcntDesc] at safe ⊢; exact popcntSem_ok _ _
  | aesenc | aesenclast | aesdec | aesdeclast =>
      simp only [desc, hmn, aesBinDesc] at safe ⊢; exact ⟨_, rfl⟩
  | aesimc => simp only [desc, hmn, aesImcDesc] at safe ⊢; exact ⟨_, rfl⟩
  | aeskeygenassist => simp only [desc, hmn, aesKeygenAssistDesc] at safe ⊢; exact ⟨_, rfl⟩
  | pclmulqdq => simp only [desc, hmn, pclmulqdqDesc] at safe ⊢; exact ⟨_, rfl⟩
  | rorx => simp only [desc, hmn, rorxDesc] at safe ⊢; exact rorxSem_ok _ _
  | shlx | shrx | sarx => simp only [desc, hmn, vexShiftDesc] at safe ⊢; exact vexShiftSem_ok _ _ _
  | mulx => simp only [desc, hmn, mulxDesc] at safe ⊢; exact mulxSem_ok _ _
  | adcx => simp only [desc, hmn, adcxDesc] at safe ⊢; exact adcxSem_ok _ _ safe
  | adox => simp only [desc, hmn, adoxDesc] at safe ⊢; exact adoxSem_ok _ _ safe

/-- Every scalar row (`vecSem = none`) has exclusively non-vector slots (`slot.vec = false`). -/
theorem Op.scalar_noVec (o : Op) (h : (desc o).vecSem = none) :
    (desc o).slots.all (fun s => !s.vec) = true := by
  cases hmn : o.mn with
  | add | or | and | sub | xor | cmp =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.arithDesc, Table.rmSlot, Table.regSlot, Table.immSlot]
  | adc =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.adcDesc, Table.carryArithDesc, Table.rmSlot, Table.regSlot, Table.immSlot]
  | sbb =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.sbbDesc, Table.carryArithDesc, Table.rmSlot, Table.regSlot, Table.immSlot]
  | test =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.testDesc, Table.rmSlot, Table.regSlot, Table.immSlot]
  | not => simp [desc, hmn, Table.notDesc, Table.rmSlot]
  | neg => simp [desc, hmn, Table.negDesc, Table.rmSlot]
  | dec => simp [desc, hmn, Table.decDesc, Table.rmSlot]
  | shl | shr | sar =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.shiftDesc, Table.rmSlot, Table.immSlot]
  | rol | ror =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.rotateDesc, Table.rmSlot, Table.immSlot]
  | bswap => simp [desc, hmn, Table.bswapDesc, Table.regSlot]
  | bsr => simp [desc, hmn, Table.bsrDesc, Table.regSlot, Table.rmSlot]
  | lzcnt => simp [desc, hmn, Table.lzcntDesc, Table.regSlot, Table.rmSlot]
  | tzcnt => simp [desc, hmn, Table.tzcntDesc, Table.regSlot, Table.rmSlot]
  | mov =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.movDesc, Table.rmSlot, Table.regSlot, Table.immSlot]
  | movzx => simp [desc, hmn, Table.movzxDesc, Table.regSlot, Table.rmSlot]
  | movsx => simp [desc, hmn, Table.movsxDesc, Table.regSlot, Table.rmSlot]
  | movsxd => simp [desc, hmn, Table.movsxdDesc, Table.regSlot, Table.rmSlot]
  | lea => simp [desc, hmn, Table.leaDesc, Table.regSlot]
  | imul =>
      cases hform : o.form <;>
        simp [desc, hmn, hform, Table.imulDesc, Table.regSlot, Table.rmSlot, Table.immSlot]
  | mul => simp [desc, hmn, Table.umulDesc, Table.rmSlot]
  | div => simp [desc, hmn, Table.divDesc, Table.rmSlot]
  | idiv => simp [desc, hmn, Table.idivDesc, Table.rmSlot]
  | cdq => simp [desc, hmn, Table.cdqDesc]
  | cqo => simp [desc, hmn, Table.cqoDesc]
  | setcc => simp [desc, hmn, Table.setccDesc, Table.rmSlot]
  | cmovcc => simp [desc, hmn, Table.cmovDesc, Table.regSlot, Table.rmSlot]
  | push => simp [desc, hmn, Table.pushDesc, Table.regSlot]
  | pop => simp [desc, hmn, Table.popDesc, Table.regSlot]
  | call => simp [desc, hmn, Table.callDesc, Table.relSlot]
  | jmp =>
      cases hw : o.w <;> cases hs : o.src <;>
        simp [desc, hmn, hw, hs, Table.jmpDesc, Table.relSlot, Table.rel8Slot, Table.rmSlot]
  | ret => simp [desc, hmn, Table.retDesc]
  | jcc =>
      cases hw : o.w <;>
        simp [desc, hmn, hw, Table.jccDesc, Table.relSlot, Table.rel8Slot]
  | movdqu =>
      cases hform : o.form <;> simp [desc, hmn, hform, Table.movdquDesc] at h
  | movdqa => simp [desc, hmn, Table.movdqaDesc] at h
  | pxor | por | pand | paddb | paddd | paddq | psubb | psubd | punpckldq | punpckhdq | pcmpeqb | pcmpeqd =>
      simp [desc, hmn, Table.vecBinDesc] at h
  | pslld | psrld => simp [desc, hmn, Table.vecShift32Desc] at h
  | pshufd => simp [desc, hmn, Table.pshufdDesc] at h
  | pmovmskb => simp [desc, hmn, Table.pmovmskbDesc] at h
  | movd => cases hform : o.form <;> simp [desc, hmn, hform, Table.movdDesc] at h
  | movq => cases hform : o.form <;> simp [desc, hmn, hform, Table.movqDesc] at h
  | pshufb => simp [desc, hmn, Table.pshufbDesc] at h
  | popcnt => simp [desc, hmn, Table.popcntDesc, Table.regSlot, Table.rmSlot]
  | aesenc | aesenclast | aesdec | aesdeclast => simp [desc, hmn, Table.aesBinDesc] at h
  | aesimc => simp [desc, hmn, Table.aesImcDesc] at h
  | aeskeygenassist => simp [desc, hmn, Table.aesKeygenAssistDesc] at h
  | pclmulqdq => simp [desc, hmn, Table.pclmulqdqDesc] at h
  | rorx => simp [desc, hmn, Table.rorxDesc, Table.regSlot, Table.rmSlot, Table.immSlot]
  | shlx | shrx | sarx => simp [desc, hmn, Table.vexShiftDesc, Table.regSlot, Table.rmSlot]
  | mulx => simp [desc, hmn, Table.mulxDesc, Table.regSlot, Table.rmSlot]
  | adcx => simp [desc, hmn, Table.adcxDesc, Table.regSlot, Table.rmSlot]
  | adox => simp [desc, hmn, Table.adoxDesc, Table.regSlot, Table.rmSlot]

/-- Every vector row (`vecSem = some _`) has no stack effect. -/
theorem Op.vec_noStack (o : Op) {f : List RegVal → List RegVal} (h : (desc o).vecSem = some f) :
    (desc o).stack = .none := by
  cases hmn : o.mn with
  | add | or | and | sub | xor | cmp =>
      cases hform : o.form <;> simp [desc, hmn, hform, Table.arithDesc] at h
  | adc => cases hform : o.form <;> simp [desc, hmn, hform, Table.adcDesc, Table.carryArithDesc] at h
  | sbb => cases hform : o.form <;> simp [desc, hmn, hform, Table.sbbDesc, Table.carryArithDesc] at h
  | test => cases hform : o.form <;> simp [desc, hmn, hform, Table.testDesc] at h
  | not => simp [desc, hmn, Table.notDesc] at h
  | neg => simp [desc, hmn, Table.negDesc] at h
  | dec => simp [desc, hmn, Table.decDesc] at h
  | shl | shr | sar => cases hform : o.form <;> simp [desc, hmn, hform, Table.shiftDesc] at h
  | rol | ror => cases hform : o.form <;> simp [desc, hmn, hform, Table.rotateDesc] at h
  | bswap => simp [desc, hmn, Table.bswapDesc] at h
  | bsr => simp [desc, hmn, Table.bsrDesc] at h
  | lzcnt => simp [desc, hmn, Table.lzcntDesc] at h
  | tzcnt => simp [desc, hmn, Table.tzcntDesc] at h
  | mov => cases hform : o.form <;> simp [desc, hmn, hform, Table.movDesc] at h
  | movzx => simp [desc, hmn, Table.movzxDesc] at h
  | movsx => simp [desc, hmn, Table.movsxDesc] at h
  | movsxd => simp [desc, hmn, Table.movsxdDesc] at h
  | lea => simp [desc, hmn, Table.leaDesc] at h
  | imul => cases hform : o.form <;> simp [desc, hmn, hform, Table.imulDesc] at h
  | mul => simp [desc, hmn, Table.umulDesc] at h
  | div => simp [desc, hmn, Table.divDesc] at h
  | idiv => simp [desc, hmn, Table.idivDesc] at h
  | cdq => simp [desc, hmn, Table.cdqDesc] at h
  | cqo => simp [desc, hmn, Table.cqoDesc] at h
  | setcc => simp [desc, hmn, Table.setccDesc] at h
  | cmovcc => simp [desc, hmn, Table.cmovDesc] at h
  | push => simp [desc, hmn, Table.pushDesc] at h
  | pop => simp [desc, hmn, Table.popDesc] at h
  | call => simp [desc, hmn, Table.callDesc] at h
  | jmp => simp [desc, hmn, Table.jmpDesc] at h
  | ret => simp [desc, hmn, Table.retDesc] at h
  | jcc => simp [desc, hmn, Table.jccDesc] at h
  | movdqu => cases hform : o.form <;> simp [desc, hmn, hform, Table.movdquDesc]
  | movdqa => simp [desc, hmn, Table.movdqaDesc]
  | pxor | por | pand | paddb | paddd | paddq | psubb | psubd | punpckldq | punpckhdq | pcmpeqb | pcmpeqd =>
      simp [desc, hmn, Table.vecBinDesc]
  | pslld | psrld => simp [desc, hmn, Table.vecShift32Desc]
  | pshufd => simp [desc, hmn, Table.pshufdDesc]
  | pmovmskb => simp [desc, hmn, Table.pmovmskbDesc]
  | movd => cases hform : o.form <;> simp [desc, hmn, hform, Table.movdDesc]
  | movq => cases hform : o.form <;> simp [desc, hmn, hform, Table.movqDesc]
  | pshufb => simp [desc, hmn, Table.pshufbDesc]
  | popcnt => simp [desc, hmn, Table.popcntDesc] at h
  | aesenc | aesenclast | aesdec | aesdeclast => simp [desc, hmn, Table.aesBinDesc]
  | aesimc => simp [desc, hmn, Table.aesImcDesc]
  | aeskeygenassist => simp [desc, hmn, Table.aesKeygenAssistDesc]
  | pclmulqdq => simp [desc, hmn, Table.pclmulqdqDesc]
  | rorx => simp [desc, hmn, Table.rorxDesc] at h
  | shlx | shrx | sarx => simp [desc, hmn, Table.vexShiftDesc] at h
  | mulx => simp [desc, hmn, Table.mulxDesc] at h
  | adcx => simp [desc, hmn, Table.adcxDesc] at h
  | adox => simp [desc, hmn, Table.adoxDesc] at h

end IxCC.X86
