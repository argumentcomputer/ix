import IxCC.X86.Decode
import IxCC.X86.DecodeWindow
import IxCC.X86.Basic
import IxCC.X86.Fp.Decode
import IxCC.X86.Avx2.Avx512.Ext

/-! Local execution of independently decoded instructions with byte RIP and
the four condition flags read by the emitted branches. Linear rows run the
table's executor `Op.exec` on the machine's flags, exactly the executor and
semantic function the typed machine uses; control rows move RIP and the
stack. Memory permissions are the per-byte local model. Undefined flags
(IMUL's SF and ZF, a shift's OF) stay unknown, so an unsupported read is a fault rather
than a guess. -/

namespace IxCC.X86

namespace Decode.Operation

/-- `call rel32` with a displacement's 32-bit pattern. -/
def call (displacement : Imm32) : Operation := .op Op.callRel32 [.imm (signExtend32 displacement)]
/-- `jmp rel32`. -/
def jump (displacement : Imm32) : Operation := .op Op.jmpRel32 [.imm (signExtend32 displacement)]
/-- `jcc rel32`. -/
def branch (condition : Condition) (displacement : Imm32) : Operation :=
  .op (Op.jccRel32 condition) [.imm (signExtend32 displacement)]
/-- `jmp rel8` (`EB ib`). -/
def jump8 (displacement : UInt8) : Operation := .op Op.jmpRel8 [.imm (signExtend8 displacement)]
/-- `jcc rel8` (`70+cc ib`). -/
def branch8 (condition : Condition) (displacement : UInt8) : Operation :=
  .op (Op.jccRel8 condition) [.imm (signExtend8 displacement)]
/-- 2-byte `nop` (`66 90`). -/
def nop2 : Operation := .op Op.nop2 []
/-- `ret`. -/
def ret : Operation := .op Op.retZO []

end Decode.Operation

namespace ByteEval

structure State where
  core : Core
  rip : Word
  flags : Flags := {}

inductive Fault where
  | memory (fault : MemoryFault)
  | decode (rip : Word)
  | undefinedCondition (condition : Condition)
  /-- `#DE` from `div`. -/
  | divideError
  /-- `#GP(0)` from `ldmxcsr` with reserved MXCSR bits `[31:16]` nonzero. -/
  | reservedMxcsr (val : UInt32)
  /-- `#GP(0)` alignment fault from `vmovdqa64` when `addr % 64 ≠ 0`. -/
  | unaligned64 (addr : Word)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def Fault.ofExec : ExecFault → Fault
  | .memory fault => .memory fault
  | .semantic (.undefinedCondition condition) => .undefinedCondition condition
  | .semantic .divideError => .divideError

/-- Arithmetic RIP addition wraps at 64 bits, as do effective addresses. -/
def relative (next : Word) (displacement : Imm32) : Word := next + signExtend32 displacement

/-- Short 8-bit PC-relative RIP addition. -/
def relative8 (next : Word) (displacement : UInt8) : Word := next + signExtend8 displacement

/-- Execute one decoded row. Control rows use their canonical rel32 value;
a conditional row asks its semantics whether it is taken. -/
def execute (decoded : Decode.Decoded) (state : State) : Except Fault State := do
  let core := state.core
  let next := state.rip + UInt64.ofNat decoded.length
  match decoded.operation with
  | .op o args =>
    match o.mn, args with
    | .call, [.imm displacement] =>
        let stack := core.readReg .rsp - 8
        let memory ← (core.memory.write64? stack next).mapError Fault.memory
        return { state with core := { core.setReg .rsp stack with memory }, rip := next + displacement }
    | .jmp, [.imm displacement] => return { state with rip := next + displacement }
    | .jcc _, [.imm displacement] =>
        let out ← ((desc o).sem ⟨[displacement], state.flags.restrict (desc o).flagsIn⟩).mapError
          (Fault.ofExec ∘ ExecFault.semantic)
        return { state with rip := if out.taken == some true then next + displacement else next }
    | .ret, [] =>
        let stack := core.readReg .rsp
        let target ← (core.memory.read64? stack).mapError Fault.memory
        return { state with core := core.setReg .rsp (stack + 8), rip := target }
    | _, _ =>
        let (core, flags) ← (o.exec args core state.flags).mapError Fault.ofExec
        return { core, rip := next, flags }

/-- Decoded 512-bit AVX-512 instruction (core EVEX / `vzeroupper` or extended `IxMP` EVEX). -/
inductive DecodedAvx512 where
  | core (instr : Avx2.Avx512.Avx512Instr) (length : Nat)
  | ext (instr : Avx2.Avx512.Ext.Avx512ExtInstr) (length : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Convert `Core`'s `Fin 32 → BitVec 512` ZMM bank into `Avx512.ZmmRegisters`. -/
def zmmOfCore (z : ZMMRegisters) : Avx2.Avx512.ZmmRegisters :=
  fun r => z ⟨r.code, r.code_lt⟩

/-- Convert `Avx512.ZmmRegisters` back into `Core`'s `Fin 32 → BitVec 512` ZMM bank. -/
def coreOfZmm (z : Avx2.Avx512.ZmmRegisters) : ZMMRegisters :=
  fun i => z ((Avx2.Avx512.Zmm.ofCode? i.val).getD .zmm0)

theorem zmmOfCore_coreOfZmm (z : Avx2.Avx512.ZmmRegisters) : zmmOfCore (coreOfZmm z) = z := by
  funext r
  simp [zmmOfCore, coreOfZmm, Avx2.Avx512.Zmm.ofCode_code]

theorem coreOfZmm_zmmOfCore (z : ZMMRegisters) : coreOfZmm (zmmOfCore z) = z := by
  funext ⟨i, hi⟩
  have hcode : ((Avx2.Avx512.Zmm.ofCode? i).getD .zmm0).code = i := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
    | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
    | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
    | _ + 32, h => omega
  simp only [coreOfZmm, zmmOfCore]
  exact congrArg z (Fin.ext hcode)

/-- Decode a 512-bit AVX-512 instruction (`Avx512.decodeAt` or `Avx512.Ext.decodeExtAt`). -/
def decodeAvx512At (text : ByteArray) (offset : Nat) : Option DecodedAvx512 :=
  match Avx2.Avx512.decodeAt text offset with
  | some d => some (.core d.instr d.length)
  | none =>
      match Avx2.Avx512.Ext.decodeExtAt text offset with
      | some d => some (.ext d.instr d.length)
      | none => none

private theorem parseEvex_stable : Decode.Stable Avx2.Avx512.parseEvex := by
  unfold Avx2.Avx512.parseEvex
  stable

private theorem evexDisplacement_stable (dispScale mode : Nat) :
    Decode.Stable (Avx2.Avx512.evexDisplacement dispScale mode) := by
  unfold Avx2.Avx512.evexDisplacement
  stable

private theorem decodeEvexMemory_stable (dispScale : Nat) (rexX rexB : Bool) (modrm : UInt8) :
    Decode.Stable (Avx2.Avx512.decodeEvexMemory dispScale rexX rexB modrm) := by
  unfold Avx2.Avx512.decodeEvexMemory
  stable
  all_goals first | exact Decode.readLE_stable 4 | exact evexDisplacement_stable dispScale _

private theorem decodeEvex_stable : Decode.Stable Avx2.Avx512.decodeEvex := by
  unfold Avx2.Avx512.decodeEvex
  stable
  all_goals first | exact parseEvex_stable | exact decodeEvexMemory_stable _ _ _ _

private theorem avx512_decode_stable : Decode.Stable Avx2.Avx512.decode := by
  constructor
  intro input value rest h
  by_cases hcz : ∃ tail, input = 0xC5 :: 0xF8 :: 0x77 :: tail
  · obtain ⟨tail, rfl⟩ := hcz
    simp only [Avx2.Avx512.decode, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[0xC5, 0xF8, 0x77], rfl, fun _ => rfl⟩
  · have hdec : Avx2.Avx512.decode input = Avx2.Avx512.decodeEvex input := by
      unfold Avx2.Avx512.decode
      split
      · rename_i tail; exact absurd ⟨tail, rfl⟩ hcz
      · rfl
    rw [hdec] at h
    obtain ⟨consumed, hEq, hExt⟩ := decodeEvex_stable.holds h
    have hhead : ∃ c0 cs, consumed = c0 :: cs ∧ c0 = 0x62 := by
      cases consumed with
      | nil =>
          have h0 := hExt []
          simp only [List.nil_append] at h0
          simp [Avx2.Avx512.decodeEvex, Avx2.Avx512.parseEvex, bind, StateT.bind, Decode.byte] at h0
      | cons c0 cs =>
          have h0 := hExt []
          simp only [List.append_nil] at h0
          by_cases hc0 : c0 = 0x62
          · exact ⟨c0, cs, rfl, hc0⟩
          · have hb : (c0 != 0x62) = true := bne_iff_ne.mpr hc0
            simp only [Avx2.Avx512.decodeEvex, bind, StateT.bind, Avx2.Avx512.parseEvex, Decode.byte,
              Option.bind_some, hb, ↓reduceIte, Decode.fail, Option.bind_none] at h0
            cases h0
    obtain ⟨c0, cs, rfl, rfl⟩ := hhead
    refine ⟨0x62 :: cs, hEq, fun suffix => ?_⟩
    show Avx2.Avx512.decode (0x62 :: (cs ++ suffix)) = some (value, suffix)
    change Avx2.Avx512.decodeEvex (0x62 :: (cs ++ suffix)) = some (value, suffix)
    exact hExt suffix

private theorem avx512_decodeExt_stable : Decode.Stable Avx2.Avx512.Ext.decodeExt := by
  unfold Avx2.Avx512.Ext.decodeExt
  stable
  all_goals first | exact parseEvex_stable | exact decodeEvexMemory_stable _ _ _ _

private theorem parseEvex_none_of_head_ne {b : UInt8} (h62 : b ≠ 0x62) (tail : List UInt8) :
    Avx2.Avx512.parseEvex (b :: tail) = none := by
  have hb : (b != 0x62) = true := bne_iff_ne.mpr h62
  unfold Avx2.Avx512.parseEvex
  simp only [bind, StateT.bind, Decode.byte, Option.bind_some, hb, ↓reduceIte, Decode.fail, Option.bind_none]

private theorem avx512_decode_none_of_head_ne {b : UInt8} (h62 : b ≠ 0x62) (hc5 : b ≠ 0xC5)
    (tail : List UInt8) : Avx2.Avx512.decode (b :: tail) = none := by
  unfold Avx2.Avx512.decode
  split
  · rename_i r heq; injection heq with hb _; exact absurd hb hc5
  · change (Avx2.Avx512.parseEvex (b :: tail)).bind _ = none
    rw [parseEvex_none_of_head_ne h62 tail]; rfl

private theorem avx512_decodeExt_none_of_head_ne {b : UInt8} (h62 : b ≠ 0x62)
    (tail : List UInt8) : Avx2.Avx512.Ext.decodeExt (b :: tail) = none := by
  unfold Avx2.Avx512.Ext.decodeExt
  change (Avx2.Avx512.parseEvex (b :: tail)).bind _ = none
  rw [parseEvex_none_of_head_ne h62 tail]; rfl

private theorem match_ext_rr_cases (m1 m2 : Nat) (m3 : Bool) (m4 : Nat)
    (f1 f2 f3 f4 f5 f6 f7 : Decode.Parser Avx2.Avx512.Ext.Avx512ExtInstr)
    (r : List UInt8) (res : Avx2.Avx512.Ext.Avx512ExtInstr × List UInt8)
    (h : (match m1, m2, m3, m4 with
      | 1, 1, true, 0xF4 => f1
      | 2, 1, true, 0x3B => f2
      | 2, 1, true, 0x7E => f3
      | 2, 1, true, 0x7C => f4
      | 1, 1, true, 0x6C => f5
      | 1, 1, true, 0x6D => f6
      | 3, 1, true, 0x43 => f7
      | _, _, _, _ => Decode.fail) r = some res) :
    (m1 = 1 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0xF4) ∨
    (m1 = 2 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x3B) ∨
    (m1 = 2 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x7E) ∨
    (m1 = 2 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x7C) ∨
    (m1 = 1 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x6C) ∨
    (m1 = 1 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x6D) ∨
    (m1 = 3 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x43) := by
  by_cases hc :
      (m1 = 1 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0xF4) ∨
      (m1 = 2 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x3B) ∨
      (m1 = 2 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x7E) ∨
      (m1 = 2 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x7C) ∨
      (m1 = 1 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x6C) ∨
      (m1 = 1 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x6D) ∨
      (m1 = 3 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x43)
  · exact hc
  · exfalso
    have hfail :
        (match m1, m2, m3, m4 with
          | 1, 1, true, 0xF4 => f1
          | 2, 1, true, 0x3B => f2
          | 2, 1, true, 0x7E => f3
          | 2, 1, true, 0x7C => f4
          | 1, 1, true, 0x6C => f5
          | 1, 1, true, 0x6D => f6
          | 3, 1, true, 0x43 => f7
          | _, _, _, _ => Decode.fail) = Decode.fail := by
      split
      · exact absurd (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hc
      · exact absurd (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hc
      · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) hc
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) hc
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))) hc
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))) hc
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))) hc
      · rfl
    rw [hfail] at h; cases h

private theorem match_ext_mem_cases (m1 m2 : Nat) (m3 : Bool) (m4 : Nat)
    (f1 : Decode.Parser Avx2.Avx512.Ext.Avx512ExtInstr)
    (r : List UInt8) (res : Avx2.Avx512.Ext.Avx512ExtInstr × List UInt8)
    (h : (match m1, m2, m3, m4 with
      | 3, 1, true, 0x38 => f1
      | _, _, _, _ => Decode.fail) r = some res) :
    m1 = 3 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x38 := by
  by_cases hc : m1 = 3 ∧ m2 = 1 ∧ m3 = true ∧ m4 = 0x38
  · exact hc
  · exfalso
    have hfail :
        (match m1, m2, m3, m4 with
          | 3, 1, true, 0x38 => f1
          | _, _, _, _ => Decode.fail) = Decode.fail := by
      split
      · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hc
      · rfl
    rw [hfail] at h; cases h

private theorem avx512_decode_none_of_decodeExt_some {xs : List UInt8}
    {res : Avx2.Avx512.Ext.Avx512ExtInstr × List UInt8}
    (h : Avx2.Avx512.Ext.decodeExt xs = some res) : Avx2.Avx512.decode xs = none := by
  have h62 : ∃ tail, xs = 0x62 :: tail := by
    cases xs with
    | nil => simp [Avx2.Avx512.Ext.decodeExt, Avx2.Avx512.parseEvex, bind, StateT.bind, Decode.byte] at h
    | cons b tail =>
        by_cases hb : b = 0x62
        · subst hb; exact ⟨tail, rfl⟩
        · rw [avx512_decodeExt_none_of_head_ne hb] at h; cases h
  obtain ⟨tail, rfl⟩ := h62
  unfold Avx2.Avx512.Ext.decodeExt at h
  change (Avx2.Avx512.parseEvex (0x62 :: tail)).bind _ = some res at h
  unfold Avx2.Avx512.decode
  change (Avx2.Avx512.parseEvex (0x62 :: tail)).bind _ = none
  cases hpe : Avx2.Avx512.parseEvex (0x62 :: tail) with
  | none => rw [hpe] at h; cases h
  | some p =>
      obtain ⟨e, r1⟩ := p
      rw [hpe] at h
      simp only [Option.bind_some] at h ⊢
      cases r1 with
      | nil => simp [bind, StateT.bind, Decode.byte] at h
      | cons op r2 =>
          simp only [bind, StateT.bind, Decode.byte, Option.bind_some] at h ⊢
          cases hfl : (e.z || e.ll != 2 || e.bcast || e.aaa != 0) with
          | true =>
              simp only [hfl, ↓reduceIte] at h
              cases h
          | false =>
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases r2 with
              | nil => simp [bind, StateT.bind, Decode.byte] at h
              | cons modrm r3 =>
                  simp only [bind, StateT.bind, Decode.byte, Option.bind_some] at h ⊢
                  by_cases hm : Decode.modMode modrm = 3
                  · have hmb : (Decode.modMode modrm == 3) = true := beq_iff_eq.mpr hm
                    simp only [hmb, ↓reduceIte] at h ⊢
                    cases hrm : Avx2.Avx512.Zmm.ofBits e.x e.b (Decode.modRM modrm) with
                    | none => rfl
                    | some rm =>
                        simp only [Decode.lift, StateT.bind, pure, StateT.pure]
                        rcases match_ext_rr_cases e.map e.pp e.w op.toNat _ _ _ _ _ _ _ r3 res h with
                          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
                          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
                        all_goals simp only [h1, h2, h3, h4]; rfl
                  · have hmb : (Decode.modMode modrm == 3) = false := beq_eq_false_iff_ne.mpr hm
                    simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases hvp : (e.vp || e.vvvv != 0) with
                    | true => rfl
                    | false =>
                        simp only [StateT.bind, pure, Bool.false_eq_true, ↓reduceIte]
                        cases hrg : Avx2.Avx512.Zmm.ofBits e.rp e.r (Decode.modReg modrm) with
                        | none => rfl
                        | some reg =>
                            simp only [Decode.lift, pure, StateT.pure]
                            obtain ⟨h1, h2, h3, h4⟩ := match_ext_mem_cases e.map e.pp e.w op.toNat _ r3 res h
                            simp only [h1, h2, h3, h4]; rfl

private theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
      unfold ByteArray.toList.loop
      rw [ite_eq_right (show ¬ i < bs.size by omega)]
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
        List.append_nil]
  | k + 1, i, r, h => by
      have hi : i < bs.size := by omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left hi, byteArray_toList_loop bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop bs _ 0 [] rfl]
  simp

private theorem extract_toList_eq_drop (text : ByteArray) (offset : Nat) :
    (text.extract offset text.size).toList = text.data.toList.drop offset := by
  rw [byteArray_toList_eq]
  apply List.ext_getElem?
  intro i
  rw [Array.getElem?_toList, List.getElem?_drop, Array.getElem?_toList]
  have hsz : (text.extract offset text.size).data.size = text.size - offset := by
    change (text.extract offset text.size).size = text.size - offset
    rw [ByteArray.size_extract, Nat.min_self]
  by_cases hi : i < text.size - offset
  · have hi1 : i < (text.extract offset text.size).data.size := by omega
    have hi2 : offset + i < text.data.size := by change offset + i < text.size; omega
    rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2]
    congr 1
    change (text.extract offset text.size)[i] = text[offset + i]
    rw [ByteArray.getElem_extract]
  · have hi1 : (text.extract offset text.size).data.size ≤ i := by omega
    have hi2 : text.data.size ≤ offset + i := by change text.size ≤ offset + i; omega
    rw [Array.getElem?_eq_none hi1, Array.getElem?_eq_none hi2]

theorem decodeAvx512At_none_of_ge {text : ByteArray} {offset : Nat} (h : text.size ≤ offset) :
    decodeAvx512At text offset = none := by
  have hdrop : (text.extract offset text.size).toList = [] := by
    rw [extract_toList_eq_drop, List.drop_eq_nil_iff]
    rw [Array.length_toList]; exact h
  have h1 : Avx2.Avx512.decodeAt text offset = none := by
    unfold Avx2.Avx512.decodeAt
    by_cases hle : offset ≤ text.size
    · simp [hle, hdrop, Avx2.Avx512.decode, Avx2.Avx512.decodeEvex, Avx2.Avx512.parseEvex,
        bind, StateT.bind, Decode.byte]
    · simp [hle]
  have h2 : Avx2.Avx512.Ext.decodeExtAt text offset = none := by
    unfold Avx2.Avx512.Ext.decodeExtAt
    by_cases hle : offset ≤ text.size
    · simp [hle, hdrop, Avx2.Avx512.Ext.decodeExt, Avx2.Avx512.parseEvex, bind, StateT.bind, Decode.byte]
    · simp [hle]
  simp [decodeAvx512At, h1, h2]

theorem decodeAvx512At_lt {text : ByteArray} {offset : Nat} {d : DecodedAvx512}
    (h : decodeAvx512At text offset = some d) : offset < text.size := by
  refine Nat.lt_of_not_le fun hc => ?_
  rw [decodeAvx512At_none_of_ge hc] at h
  cases h

theorem decodeAvx512At_none_of_head {text : ByteArray} {offset : Nat} {b : UInt8}
    (hb : text[offset]? = some b) (h62 : b ≠ 0x62) (hc5 : b ≠ 0xC5) :
    decodeAvx512At text offset = none := by
  have hlt : offset < text.size := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [getElem?_neg text offset (Nat.not_lt.mpr hc)] at hb; cases hb
  have hdrop : ∃ tail, (text.extract offset text.size).toList = b :: tail := by
    rw [extract_toList_eq_drop]
    have hidx : text.data.toList[offset]? = some b := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show offset < text.data.size from hlt)]
      rw [getElem?_pos text offset hlt] at hb
      simpa [ByteArray.getElem_eq_getElem_data] using hb
    have hcons := List.drop_eq_getElem_cons (l := text.data.toList) (i := offset)
      (by rw [Array.length_toList]; exact hlt)
    have hget : text.data.toList[offset]'(by rw [Array.length_toList]; exact hlt) = b := by
      rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hlt)] at hidx
      exact Option.some.inj hidx
    exact ⟨text.data.toList.drop (offset + 1), by rw [hcons, hget]⟩
  obtain ⟨tail, htail⟩ := hdrop
  have h1 : Avx2.Avx512.decodeAt text offset = none := by
    unfold Avx2.Avx512.decodeAt
    simp [Nat.le_of_lt hlt, htail, avx512_decode_none_of_head_ne h62 hc5]
  have h2 : Avx2.Avx512.Ext.decodeExtAt text offset = none := by
    unfold Avx2.Avx512.Ext.decodeExtAt
    simp [Nat.le_of_lt hlt, htail, avx512_decodeExt_none_of_head_ne h62]
  simp [decodeAvx512At, h1, h2]

theorem decodeAvx512At_window {text image : ByteArray} {off j : Nat} {d : DecodedAvx512}
    (hdrop : image.data.toList.drop off = text.data.toList ++ image.data.toList.drop (off + text.size))
    (hd : decodeAvx512At text j = some d) :
    decodeAvx512At image (off + j) = some d := by
  have hjlt : j < text.size := decodeAvx512At_lt hd
  have himgDrop : (image.extract (off + j) image.size).toList =
      (text.extract j text.size).toList ++ image.data.toList.drop (off + text.size) := by
    rw [extract_toList_eq_drop, extract_toList_eq_drop, ← List.drop_drop, hdrop,
      List.drop_append_of_le_length (by rw [Array.length_toList]; exact Nat.le_of_lt hjlt)]
  have hoffLe : off + j ≤ image.size := by
    have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, Array.length_toList] at hlen
    change j < text.data.size at hjlt
    change off + j ≤ image.data.size
    omega
  unfold decodeAvx512At at hd ⊢
  cases hc : Avx2.Avx512.decodeAt text j with
  | some d1 =>
      rw [hc] at hd; cases hd
      unfold Avx2.Avx512.decodeAt at hc
      simp only [Nat.le_of_lt hjlt, ↓reduceIte, bind, Option.bind, pure] at hc
      cases hp : Avx2.Avx512.decode (text.extract j text.size).toList with
      | none => rw [hp] at hc; cases hc
      | some res =>
          rw [hp] at hc; cases hc
          obtain ⟨consumed, hEq, hExt⟩ := avx512_decode_stable.holds hp
          have hpImg : Avx2.Avx512.decode (image.extract (off + j) image.size).toList =
              some (res.1, res.2 ++ image.data.toList.drop (off + text.size)) := by
            rw [himgDrop, hEq, List.append_assoc]; exact hExt _
          have hcImg : Avx2.Avx512.decodeAt image (off + j) = some ⟨res.1, (text.extract j text.size).toList.length - res.2.length⟩ := by
            unfold Avx2.Avx512.decodeAt
            simp only [hoffLe, ↓reduceIte, hpImg, bind, Option.bind, pure, Option.some.injEq,
              Avx2.Avx512.Decoded512.mk.injEq, true_and]
            rw [himgDrop, List.length_append, List.length_append]
            have hle : res.2.length ≤ (text.extract j text.size).toList.length := by
              rw [hEq, List.length_append]; omega
            omega
          rw [hcImg]
  | none =>
      rw [hc] at hd
      cases he : Avx2.Avx512.Ext.decodeExtAt text j with
      | none => rw [he] at hd; cases hd
      | some d2 =>
          rw [he] at hd; cases hd
          unfold Avx2.Avx512.Ext.decodeExtAt at he
          simp only [Nat.le_of_lt hjlt, ↓reduceIte, bind, Option.bind, pure] at he
          cases hp : Avx2.Avx512.Ext.decodeExt (text.extract j text.size).toList with
          | none => rw [hp] at he; cases he
          | some res =>
              rw [hp] at he; cases he
              obtain ⟨consumed, hEq, hExt⟩ := avx512_decodeExt_stable.holds hp
              have hpImg : Avx2.Avx512.Ext.decodeExt (image.extract (off + j) image.size).toList =
                  some (res.1, res.2 ++ image.data.toList.drop (off + text.size)) := by
                rw [himgDrop, hEq, List.append_assoc]; exact hExt _
              have hcImgNone : Avx2.Avx512.decodeAt image (off + j) = none := by
                unfold Avx2.Avx512.decodeAt
                simp only [hoffLe, ↓reduceIte, avx512_decode_none_of_decodeExt_some hpImg, bind, Option.bind]
              have heImg : Avx2.Avx512.Ext.decodeExtAt image (off + j) =
                  some ⟨res.1, (text.extract j text.size).toList.length - res.2.length⟩ := by
                unfold Avx2.Avx512.Ext.decodeExtAt
                simp only [hoffLe, ↓reduceIte, hpImg, bind, Option.bind, pure, Option.some.injEq,
                  Avx2.Avx512.Ext.DecodedExt.mk.injEq, true_and]
                rw [himgDrop, List.length_append, List.length_append]
                have hle : res.2.length ≤ (text.extract j text.size).toList.length := by
                  rw [hEq, List.length_append]; omega
                omega
              rw [hcImgNone, heImg]

private theorem one_0x62_none (rest : List UInt8) : Decode.one (0x62 :: rest) = none := by
  have htbl8 : Table.lookup (Table.key .none false .legacy 0x62 8) = none := by decide
  have htblD : ∀ d < 8, Table.lookup (Table.key .none false .legacy 0x62 d) = none := by
    intro d hd; match d with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  change Decode.body .none none .legacy 0x62 rest = none
  unfold Decode.body
  dsimp only [Decode.Rex.bits, Option.getD]
  rw [htbl8]
  cases rest with
  | nil => rfl
  | cons b bs =>
      have hd : Decode.modReg b < 8 := Nat.mod_lt _ (by decide)
      simp only [bind, StateT.bind, Decode.byte, Option.bind_some, Decode.lift, htblD _ hd]; rfl

private theorem one_0xC5_none (rest : List UInt8) : Decode.one (0xC5 :: rest) = none := by
  have htbl8 : Table.lookup (Table.key .none false .legacy 0xC5 8) = none := by decide
  have htblD : ∀ d < 8, Table.lookup (Table.key .none false .legacy 0xC5 d) = none := by
    intro d hd; match d with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  change Decode.body .none none .legacy 0xC5 rest = none
  unfold Decode.body
  dsimp only [Decode.Rex.bits, Option.getD]
  rw [htbl8]
  cases rest with
  | nil => rfl
  | cons b bs =>
      have hd : Decode.modReg b < 8 := Nat.mod_lt _ (by decide)
      simp only [bind, StateT.bind, Decode.byte, Option.bind_some, Decode.lift, htblD _ hd]; rfl

theorem decodeAt_none_of_avx512 {text : ByteArray} {offset : Nat} {d : DecodedAvx512}
    (h : decodeAvx512At text offset = some d) : Decode.decodeAt text offset = none := by
  have hlt := decodeAvx512At_lt h
  have hdrop : ∃ b tail, text.data.toList.drop offset = b :: tail ∧ (b = 0x62 ∨ b = 0xC5) := by
    cases hd : text.data.toList.drop offset with
    | nil =>
        have hlen := congrArg List.length hd
        simp only [List.length_drop, List.length_nil, Array.length_toList] at hlen
        change offset < text.data.size at hlt; omega
    | cons b tail =>
        by_cases h62 : b = 0x62
        · exact ⟨b, tail, rfl, .inl h62⟩
        · by_cases hc5 : b = 0xC5
          · exact ⟨b, tail, rfl, .inr hc5⟩
          · exfalso
            have hget : text[offset]? = some b := by
              rw [getElem?_pos text offset hlt]
              have hcons := List.drop_eq_getElem_cons (l := text.data.toList) (i := offset)
                (by rw [Array.length_toList]; exact hlt)
              rw [hd] at hcons
              injection hcons with hb _
              simpa [ByteArray.getElem_eq_getElem_data] using congrArg some hb.symm
            rw [decodeAvx512At_none_of_head hget h62 hc5] at h
            cases h
  obtain ⟨b, tail, hcons, hb⟩ := hdrop
  unfold Decode.decodeAt
  have hnotge : ¬ offset ≥ text.size := by omega
  simp only [hnotge, ↓reduceIte, hcons]
  rcases hb with rfl | rfl
  · simp [one_0x62_none, bind, Option.bind]
  · simp [one_0xC5_none, bind, Option.bind]

private theorem parser_bind_some {α β : Type} {p : Decode.Parser α} {f : α → Decode.Parser β}
    {s : List UInt8} {r : β × List UInt8}
    (h : StateT.bind p f s = some r) : ∃ a s', p s = some (a, s') ∧ f a s' = some r := by
  unfold StateT.bind at h
  cases hp : p s with
  | none => rw [hp] at h; cases h
  | some as => rw [hp] at h; exact ⟨as.1, as.2, rfl, h⟩

private theorem decodeEvexFp_ne_ldmxcsr {xs : List UInt8} {instr : Fp.FpInstr} {rest : List UInt8}
    {addr : MemAddr} (h : Fp.decodeEvexFp xs = some (instr, rest)) (hi : instr = .ldmxcsr addr) : False := by
  subst hi
  unfold Fp.decodeEvexFp at h
  obtain ⟨e, r0, _, h⟩ := parser_bind_some h
  cases hfl : (e.z || e.ll != 2 || e.bcast || e.aaa != 0) with
  | true =>
      simp only [hfl, ↓reduceIte, bind, StateT.bind, Decode.fail, Option.bind_none] at h
      cases h
  | false =>
      simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨op, r1, _, h⟩ := parser_bind_some h
      obtain ⟨modrm, r2, _, h⟩ := parser_bind_some h
      cases hm : (Decode.modMode modrm == 3) with
      | true =>
          simp only [hm, ↓reduceIte] at h
          obtain ⟨dst, r3, _, h⟩ := parser_bind_some h
          obtain ⟨s1, r4, _, h⟩ := parser_bind_some h
          obtain ⟨s2, r5, _, h⟩ := parser_bind_some h
          generalize e.map = m, e.pp = pp, e.w = w, op.toNat = opN at h
          split at h <;> simp [Decode.fail, pure, StateT.pure] at h
      | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
          cases hvp : (e.vp || e.vvvv != 0) with
          | true =>
              simp only [hvp, ↓reduceIte, bind, StateT.bind, Decode.fail, Option.bind_none] at h
              cases h
          | false =>
              simp only [hvp, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨reg, r3, _, h⟩ := parser_bind_some h
              generalize e.map = m, e.pp = pp, e.w = w, op.toNat = opN at h
              split at h
              · obtain ⟨ma, r4, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
              · obtain ⟨ma, r4, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
              · simp [Decode.fail] at h

private theorem decodeVexFp_ne_ldmxcsr {xs : List UInt8} {instr : Fp.FpInstr} {rest : List UInt8}
    {addr : MemAddr} (h : Fp.decodeVexFp xs = some (instr, rest)) (hi : instr = .ldmxcsr addr) : False := by
  subst hi
  unfold Fp.decodeVexFp at h
  obtain ⟨v, r0, _, h⟩ := parser_bind_some h
  obtain ⟨op, r1, _, h⟩ := parser_bind_some h
  obtain ⟨modrm, r2, _, h⟩ := parser_bind_some h
  cases hm : (Decode.modMode modrm == 3) with
  | true =>
      simp only [hm, ↓reduceIte] at h
      cases hx : v.x with
      | true => simp [hx, Decode.fail] at h
      | false =>
          simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
          generalize v.map = m, v.pp = pp, v.l = l, v.w = w, op.toNat = opN at h
          split at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; obtain ⟨_, _, _, h⟩ := parser_bind_some h
            obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · cases hv : (v.vvvv == 0) with
            | true =>
                simp only [hv, ↓reduceIte] at h
                obtain ⟨_, _, _, h⟩ := parser_bind_some h
                obtain ⟨_, _, _, h⟩ := parser_bind_some h
                simp [pure, StateT.pure] at h
            | false => simp [hv, Decode.fail] at h
          · simp [Decode.fail] at h
  | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases hfl : (!v.l || v.w || v.vvvv != 0) with
      | true => simp [hfl, Decode.fail] at h
      | false =>
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨reg, r3, _, h⟩ := parser_bind_some h
          generalize v.map = m, v.pp = pp, op.toNat = opN at h
          split at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · obtain ⟨_, _, _, h⟩ := parser_bind_some h; simp [pure, StateT.pure] at h
          · simp [Decode.fail] at h

private theorem decodeAvx512At_none_of_ldmxcsr {text : ByteArray} {offset : Nat}
    {addr : MemAddr} {len : Nat}
    (hld : Fp.decodeLdmxcsrAt text offset = some (addr, len)) :
    decodeAvx512At text offset = none := by
  unfold Fp.decodeLdmxcsrAt Fp.decodeAt at hld
  dsimp only at hld
  cases hd : Fp.decode (text.toList.drop offset) with
  | none => rw [hd] at hld; cases hld
  | some res =>
      obtain ⟨instr, rest⟩ := res
      rw [hd] at hld
      have hinstr : instr = .ldmxcsr addr := by
        dsimp only at hld
        split at hld
        · rename_i heq
          split at heq
          · injection heq with h1; injection h1
            simp only [Option.some.injEq, Prod.mk.injEq] at hld
            rw [← hld.1]; assumption
          · cases heq
        · cases hld
      cases hdrop : text.toList.drop offset with
      | nil =>
          rw [hdrop] at hd
          simp [Fp.decode, Fp.decodeLegacyFp, bind, StateT.bind, Decode.byte] at hd
      | cons b tail =>
          have h62 : b ≠ 0x62 := by
            intro hb; subst hb; rw [hdrop] at hd
            exact decodeEvexFp_ne_ldmxcsr hd hinstr
          have hc5 : b ≠ 0xC5 := by
            intro hb; subst hb; rw [hdrop] at hd
            exact decodeVexFp_ne_ldmxcsr hd hinstr
          have hlt : offset < text.size := by
            rw [byteArray_toList_eq] at hdrop
            have hlen := congrArg List.length hdrop
            simp only [List.length_drop, List.length_cons, Array.length_toList] at hlen
            change offset < text.data.size
            omega
          have hget : text[offset]? = some b := by
            rw [getElem?_pos text offset hlt]
            rw [byteArray_toList_eq] at hdrop
            have hcons := List.drop_eq_getElem_cons (l := text.data.toList) (i := offset)
              (by rw [Array.length_toList]; exact hlt)
            rw [hdrop] at hcons
            injection hcons with hb _
            simpa [ByteArray.getElem_eq_getElem_data] using congrArg some hb.symm
          exact decodeAvx512At_none_of_head hget h62 hc5

/-- Execute one decoded AVX-512 instruction on `ByteEval.State`, updating `core.memory`,
`core.xmms` (for `zmm0..zmm15`), `core.zmms`, and `rip` while preserving GPRs and `flags`. -/
def executeAvx512 (decoded : DecodedAvx512) (state : State) : Except Fault State :=
  let st512 : Avx2.Avx512.Avx512State :=
    { core := state.core
      zmms := zmmOfCore state.core.zmms
      rip := state.rip
      flags := state.flags }
  let (res, len) := match decoded with
    | .core i len => (Avx2.Avx512.Avx512State.execInstr i st512, len)
    | .ext i len => (Avx2.Avx512.Ext.execExtInstr i st512, len)
  match res with
  | .ok st' =>
      .ok { core := { st'.core with zmms := coreOfZmm st'.zmms }
            rip := state.rip + UInt64.ofNat len
            flags := state.flags }
  | .error (.memory f) => .error (.memory f)
  | .error (.unaligned64 a) => .error (.unaligned64 a)
  | .error (.decode rip) => .error (.decode rip)

def step (text : ByteArray) (textBase : Word) (state : State) : Except Fault State :=
  let off := (state.rip - textBase).toNat
  match Decode.decodeAt text off with
  | some decoded => execute decoded state
  | none =>
      match decodeAvx512At text off with
      | some decoded512 => executeAvx512 decoded512 state
      | none => .error (.decode state.rip)

def run (text : ByteArray) (textBase : Word) : Nat → State → Except Fault State
  | 0, state => .ok state
  | fuel + 1, state => do
      let next ← step text textBase state
      run text textBase fuel next

/-! ## MXCSR-Extended State (`FpState`) & `ldmxcsr` Execution -/

/-- Canonical deterministic MXCSR default (`0x1F80`: RNE, all exceptions masked,
`FTZ = 0`, `DAZ = 0`). -/
def defaultMxcsr : UInt32 := Fp.defaultMxcsr

/-- Extended byte-machine state carrying `mxcsr : UInt32 := 0x1F80` alongside the
existing 3-field `ByteEval.State` (keeping all existing `ByteEval.State`
positional literals and downstream proofs intact). -/
structure FpState where
  base : State
  mxcsr : UInt32 := 0x1F80

namespace FpState

def ofState (state : State) (mxcsr : UInt32 := defaultMxcsr) : FpState :=
  { base := state, mxcsr }

def core (s : FpState) : Core := s.base.core
def rip (s : FpState) : Word := s.base.rip
def flags (s : FpState) : Flags := s.base.flags

end FpState

/-- Single step on `FpState`: decodes and executes all standard `X86.Op` rows
via `Decode.decodeAt` / `execute` (preserving `state.mxcsr`), and falls back to
`X86.Fp.decodeLdmxcsrAt` (`0F AE /2`) updating `state.mxcsr` from a checked
32-bit memory read (failing closed on unreadable memory). -/
def fpStep (text : ByteArray) (textBase : Word) (state : FpState) : Except Fault FpState :=
  let off := (state.base.rip - textBase).toNat
  match Decode.decodeAt text off with
  | some decoded => do
      let nextBase ← execute decoded state.base
      return { state with base := nextBase }
  | none =>
      match decodeAvx512At text off with
      | some decoded512 => do
          let nextBase ← executeAvx512 decoded512 state.base
          return { state with base := nextBase }
      | none =>
          match Fp.decodeLdmxcsrAt text off with
          | some (addr, len) => do
              let ea := addr.eval state.base.core
              let word ← (state.base.core.memory.read? .w32 ea).mapError Fault.memory
              let val := word.toUInt32
              if (val &&& 0xFFFF0000) != 0 then
                .error (.reservedMxcsr val)
              else
                return {
                  base := { state.base with rip := state.base.rip + UInt64.ofNat len }
                  mxcsr := val
                }
          | none => .error (.decode state.base.rip)

/-- Multi-step execution on `FpState`. -/
def fpRun (text : ByteArray) (textBase : Word) : Nat → FpState → Except Fault FpState
  | 0, state => .ok state
  | fuel + 1, state => do
      let next ← fpStep text textBase state
      fpRun text textBase fuel next

/-- Any successful standard `ByteEval.step` lifts identically onto `FpState`,
preserving `mxcsr`. -/
theorem fpStep_lift_step {text : ByteArray} {textBase : Word} {state : FpState} {next : State}
    (h : step text textBase state.base = .ok next) :
    fpStep text textBase state = .ok { state with base := next } := by
  unfold step at h
  unfold fpStep
  dsimp only at h ⊢
  cases hd : Decode.decodeAt text (state.base.rip - textBase).toNat with
  | some decoded =>
      rw [hd] at h
      simp only [h, bind, Except.bind, pure, Except.pure]
  | none =>
      rw [hd] at h
      cases h512 : decodeAvx512At text (state.base.rip - textBase).toNat with
      | none => rw [h512] at h; cases h
      | some d512 =>
          rw [h512] at h
          simp only [h, bind, Except.bind, pure, Except.pure]

/-- Any `Decode.decodeAt` row preserves `mxcsr` under `fpStep`. -/
theorem fpStep_preserves_mxcsr {text : ByteArray} {textBase : Word} {state next : FpState}
    {decoded : Decode.Decoded}
    (hd : Decode.decodeAt text (state.base.rip - textBase).toNat = some decoded)
    (h : fpStep text textBase state = .ok next) :
    next.mxcsr = state.mxcsr := by
  unfold fpStep at h
  dsimp only at h
  rw [hd] at h
  cases hx : execute decoded state.base with
  | error e => simp [hx, bind, Except.bind] at h
  | ok b =>
      simp [hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      rfl

/-- `fpStep` executes `ldmxcsr [addr]` (`0F AE /2`) updating `state.mxcsr` to
the loaded 32-bit word when readable and reserved MXCSR bits `[31:16]` are zero. -/
theorem fpStep_ldmxcsr {text : ByteArray} {textBase : Word} {state : FpState}
    {addr : MemAddr} {len : Nat} {word : Word}
    (hnone : Decode.decodeAt text (state.base.rip - textBase).toNat = none)
    (hld : Fp.decodeLdmxcsrAt text (state.base.rip - textBase).toNat = some (addr, len))
    (hread : state.base.core.memory.read? .w32 (addr.eval state.base.core) = .ok word)
    (hvalid : ((word.toUInt32 &&& 0xFFFF0000) != 0) = false) :
    fpStep text textBase state =
      .ok { base := { state.base with rip := state.base.rip + UInt64.ofNat len }
            mxcsr := word.toUInt32 } := by
  have h512 := decodeAvx512At_none_of_ldmxcsr hld
  simp [fpStep, hnone, h512, hld, hread, hvalid, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- `fpStep` raises `.reservedMxcsr` (`#GP(0)`) on `ldmxcsr [addr]` whenever reserved MXCSR
bits `[31:16]` of the loaded 32-bit word are nonzero (Intel SDM `LDMXCSR`). -/
theorem fpStep_ldmxcsr_reserved_fault {text : ByteArray} {textBase : Word} {state : FpState}
    {addr : MemAddr} {len : Nat} {word : Word}
    (hnone : Decode.decodeAt text (state.base.rip - textBase).toNat = none)
    (hld : Fp.decodeLdmxcsrAt text (state.base.rip - textBase).toNat = some (addr, len))
    (hread : state.base.core.memory.read? .w32 (addr.eval state.base.core) = .ok word)
    (hres : ((word.toUInt32 &&& 0xFFFF0000) != 0) = true) :
    fpStep text textBase state = .error (.reservedMxcsr word.toUInt32) := by
  have h512 := decodeAvx512At_none_of_ldmxcsr hld
  simp [fpStep, hnone, h512, hld, hread, hres, bind, Except.bind, Except.mapError]

/-- `fpStep` fails closed on `ldmxcsr [addr]` when the 4-byte memory read faults. -/
theorem fpStep_ldmxcsr_fault {text : ByteArray} {textBase : Word} {state : FpState}
    {addr : MemAddr} {len : Nat} {fault : MemoryFault}
    (hnone : Decode.decodeAt text (state.base.rip - textBase).toNat = none)
    (hld : Fp.decodeLdmxcsrAt text (state.base.rip - textBase).toNat = some (addr, len))
    (hread : state.base.core.memory.read? .w32 (addr.eval state.base.core) = .error fault) :
    fpStep text textBase state = .error (.memory fault) := by
  have h512 := decodeAvx512At_none_of_ldmxcsr hld
  simp [fpStep, hnone, h512, hld, hread, bind, Except.bind, Except.mapError]

/-- Any successful `ByteEval.run` lifts identically onto `FpState`, preserving `mxcsr`. -/
theorem fpRun_lift_run {text : ByteArray} {textBase : Word} :
    ∀ (fuel : Nat) {state : FpState} {next : State},
      run text textBase fuel state.base = .ok next →
      fpRun text textBase fuel state = .ok { state with base := next }
  | 0, state, next, h => by
      simp [run] at h
      subst h
      rfl
  | fuel + 1, state, next, h => by
      unfold run at h
      unfold fpRun
      cases hs : step text textBase state.base with
      | error e => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp [hs, bind, Except.bind] at h
          rw [fpStep_lift_step hs]
          exact fpRun_lift_run fuel h

end ByteEval
end IxCC.X86
