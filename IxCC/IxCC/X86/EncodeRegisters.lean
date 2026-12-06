import IxCC.X86.EncodeMemory

/-! The decoder's stages on encoder output: the optional operand-size and
REX prefixes, the opcode map, the row lookup, and the operand fields of
each ModRM use (none, a register, or an opcode extension). -/

namespace IxCC.X86.Encode

/-! ## Prefixes and opcode -/

/-- Whether the encoder emits a REX prefix. -/
def rexPresent (enc : EncDesc) (f : Fields) : Bool :=
  enc.rexW || rexR enc f || (tail enc f).rexX || (tail enc f).rexB || byteForce enc f

def rexBits (enc : EncDesc) (f : Fields) : Decode.Rex :=
  ⟨enc.rexW, rexR enc f, (tail enc f).rexX, (tail enc f).rexB⟩

/-- The REX prefix as the decoder sees it. -/
def rexView (enc : EncDesc) (f : Fields) : Option Decode.Rex :=
  if rexPresent enc f then some (rexBits enc f) else none

theorem rexPrefix_view (enc : EncDesc) (f : Fields) :
    rexPrefix enc f = match rexView enc f with
      | some rex => [rexByte rex.w rex.r rex.x rex.b]
      | none => [] := by
  unfold rexPrefix rexView rexPresent rexBits
  by_cases present : (enc.rexW || rexR enc f || (tail enc f).rexX || (tail enc f).rexB ||
      byteForce enc f) = true
  · simp only [present, ite_true]
  · simp only [present, ite_false, Bool.false_eq_true]

theorem rexView_bits (enc : EncDesc) (f : Fields) : Decode.Rex.bits (rexView enc f) = rexBits enc f := by
  unfold rexView Decode.Rex.bits rexBits
  split
  · rfl
  · rename_i absent
    simp only [rexPresent, Bool.or_eq_true, not_or, Bool.not_eq_true] at absent
    simp [absent]

/-- The opcode byte, with an embedded register's low bits. -/
def opcodeByte (enc : EncDesc) (f : Fields) : UInt8 :=
  match enc.emb with
  | .regLow3 => enc.opcode + UInt8.ofNat (match f.reg with
      | some register => registerLow (regOpCode register)
      | none => 0)
  | .none => enc.opcode

theorem opcodeBytes_split (enc : EncDesc) (f : Fields) :
    opcodeBytes enc f = enc.map.bytes ++ [opcodeByte enc f] := rfl

@[simp] theorem rexByte_ne_c4 (w r x b : Bool) : rexByte w r x b ≠ 0xc4 := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

theorem stages_decode (enc : EncDesc) (f : Fields) (after : List UInt8)
    (nonVex : enc.map.isVex = false)
    (clear : Table.opcodeClear enc.map (opcodeByte enc f) = true) :
    Decode.one (enc.lprefix.bytes ++ rexPrefix enc f ++ opcodeBytes enc f ++ after) =
      Decode.body enc.lprefix (rexView enc f) enc.map (opcodeByte enc f) after := by
  rw [rexPrefix_view, opcodeBytes_split]
  cases hmap : enc.map with
  | vex0F | vex0F38 | vex0F3A => simp [hmap] at nonVex
  | x0F38 =>
      cases hview : rexView enc f with
      | some rex =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage]
      | none =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage]
  | x0F3A =>
      cases hview : rexView enc f with
      | some rex =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage]
      | none =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage]
  | x0F =>
      simp only [Table.opcodeClear, hmap, Bool.and_eq_true, bne_iff_ne, ne_eq] at clear
      obtain ⟨not38, not3A⟩ := clear
      cases hview : rexView enc f with
      | some rex =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage, not38, not3A]
      | none =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage, not38, not3A]
  | legacy =>
      simp only [Table.opcodeClear, hmap, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at clear
      obtain ⟨⟨⟨⟨⟨not66, notF2⟩, notF3⟩, notMap⟩, notVex⟩, notRex⟩ := clear
      have noRex : Decode.rex? (opcodeByte enc f) = none := by
        unfold Decode.rex?
        split
        · rename_i inside
          simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
          omega
        · rfl
      cases hview : rexView enc f with
      | some rex =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage, notMap]
      | none =>
          cases hp : enc.lprefix <;>
            simp [LegacyPrefix.bytes, OpMap.bytes, Decode.one, Decode.rexStage, Decode.opcodeStage,
              noRex, not66, notF2, notF3, notMap, notVex]

theorem vexVvvvCode_lt (vvvv : Option RegOp) : vexVvvvCode vvvv < 16 := by
  cases vvvv with
  | none => simp [vexVvvvCode]
  | some r =>
      cases r with
      | gpr g => cases g <;> decide
      | xmm x => cases x <;> decide

theorem vexByte1_props (r x b : Bool) (map : OpMap) (hvex : map.isVex = true) :
    let b1 := vexByte1 r x b map
    Decode.vexMap? (b1.toNat % 32) = some map ∧
    (b1.toNat / 128 == 0) = r ∧
    (b1.toNat / 64 % 2 == 0) = x ∧
    (b1.toNat / 32 % 2 == 0) = b := by
  cases map <;> simp only [OpMap.isVex, reduceCtorEq] at hvex
  all_goals cases r <;> cases x <;> cases b <;> decide

theorem vexByte2_props (w : Bool) (vvvv : Option RegOp) (lp : LegacyPrefix) :
    let b2 := vexByte2 w vvvv lp
    b2.toNat / 4 % 2 ≠ 1 ∧
    (b2.toNat / 128 == 1) = w ∧
    15 - b2.toNat / 8 % 16 = vexVvvvCode vvvv ∧
    Decode.vexPP (b2.toNat % 4) = lp := by
  have hv := vexVvvvCode_lt vvvv
  have hmod : vexVvvvCode vvvv % 16 = vexVvvvCode vvvv := Nat.mod_eq_of_lt hv
  dsimp only [vexByte2]
  rw [hmod]
  cases w <;> cases lp <;> simp only [LegacyPrefix.vexPP, ↓reduceIte, Bool.false_eq_true]
  all_goals
    have hnat : ∀ n, n < 256 → (UInt8.ofNat n).toNat = n := fun n hn => by
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    rw [hnat _ (by omega)]
    refine ⟨by omega, ?_, by omega, ?_⟩
    · first | exact beq_false_of_ne (by omega) | exact beq_iff_eq.mpr (by omega)
    · first
      | (rw [show _ % 4 = 0 by omega]; rfl)
      | (rw [show _ % 4 = 1 by omega]; rfl)
      | (rw [show _ % 4 = 2 by omega]; rfl)
      | (rw [show _ % 4 = 3 by omega]; rfl)

theorem vex_stages_decode (enc : EncDesc) (f : Fields) (after : List UInt8)
    (hvex : enc.map.isVex = true) :
    Decode.one (0xc4 :: vexByte1 (rexR enc f) (tail enc f).rexX (tail enc f).rexB enc.map ::
      vexByte2 enc.rexW f.vvvv enc.lprefix :: enc.opcode :: after) =
      Decode.vexBody enc.lprefix (rexBits enc f) (vexVvvvCode f.vvvv) enc.map enc.opcode after := by
  obtain ⟨hmap, hR, hX, hB⟩ := vexByte1_props (rexR enc f) (tail enc f).rexX (tail enc f).rexB enc.map hvex
  obtain ⟨hL, hW, hV, hPP⟩ := vexByte2_props enc.rexW f.vvvv enc.lprefix
  simp [Decode.one, Decode.vexStage, hmap, hL, hW, hR, hX, hB, hV, hPP, rexBits]

theorem vexBody_plain {o : Op} (row : o ∈ Op.rows) (f : Fields) {opcode : UInt8}
    (member : opcode ∈ (desc o).enc.opcodes) (plain : ∀ digit, (desc o).enc.modrm ≠ .digit digit)
    (after : List UInt8) :
    Decode.vexBody (desc o).enc.lprefix (rexBits (desc o).enc f) (vexVvvvCode f.vvvv)
      (desc o).enc.map opcode after =
      Decode.vexOperands o (rexBits (desc o).enc f) (vexVvvvCode f.vvvv) opcode none after := by
  have reach := List.all_eq_true.mp (Op.reachable_of_row row) opcode member
  have found : Table.lookup (Table.key (desc o).enc.lprefix (desc o).enc.rexW (desc o).enc.map opcode 8) = some o := by
    cases hmodrm : (desc o).enc.modrm with
    | digit digit => exact absurd hmodrm (plain digit)
    | none | reg => simpa [hmodrm] using reach
  simp [Decode.vexBody, rexBits, found]

theorem vexBody_group {o : Op} (row : o ∈ Op.rows) (f : Fields) {opcode : UInt8}
    (member : opcode ∈ (desc o).enc.opcodes) {digit : Nat} (group : (desc o).enc.modrm = .digit digit)
    (modrm : UInt8) (hdigit : Decode.modReg modrm = digit) (after : List UInt8) :
    Decode.vexBody (desc o).enc.lprefix (rexBits (desc o).enc f) (vexVvvvCode f.vvvv)
      (desc o).enc.map opcode (modrm :: after) =
      Decode.vexOperands o (rexBits (desc o).enc f) (vexVvvvCode f.vvvv) opcode (some modrm) after := by
  have reach := List.all_eq_true.mp (Op.reachable_of_row row) opcode member
  simp only [group, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at reach
  obtain ⟨⟨_, absent⟩, found⟩ := reach
  simp [Decode.vexBody, rexBits, absent, found, hdigit]

theorem body_plain {o : Op} (row : o ∈ Op.rows) (f : Fields) {opcode : UInt8}
    (member : opcode ∈ (desc o).enc.opcodes) (plain : ∀ digit, (desc o).enc.modrm ≠ .digit digit)
    (after : List UInt8) :
    Decode.body (desc o).enc.lprefix (rexView (desc o).enc f) (desc o).enc.map opcode after =
      Decode.operands o (rexView (desc o).enc f) opcode none after := by
  have reach := List.all_eq_true.mp (Op.reachable_of_row row) opcode member
  have found : Table.lookup (Table.key (desc o).enc.lprefix (desc o).enc.rexW (desc o).enc.map opcode 8) = some o := by
    cases hmodrm : (desc o).enc.modrm with
    | digit digit => exact absurd hmodrm (plain digit)
    | none | reg => simpa [hmodrm] using reach
  simp [Decode.body, rexView_bits, rexBits, found]

theorem body_group {o : Op} (row : o ∈ Op.rows) (f : Fields) {opcode : UInt8}
    (member : opcode ∈ (desc o).enc.opcodes) {digit : Nat} (group : (desc o).enc.modrm = .digit digit)
    (modrm : UInt8) (hdigit : Decode.modReg modrm = digit) (after : List UInt8) :
    Decode.body (desc o).enc.lprefix (rexView (desc o).enc f) (desc o).enc.map opcode (modrm :: after) =
      Decode.operands o (rexView (desc o).enc f) opcode (some modrm) after := by
  have reach := List.all_eq_true.mp (Op.reachable_of_row row) opcode member
  simp only [group, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at reach
  obtain ⟨⟨_, absent⟩, found⟩ := reach
  simp [Decode.body, rexView_bits, rexBits, absent, found, hdigit]

theorem opcode_member (enc : EncDesc) : enc.opcode ∈ enc.opcodes := by
  unfold EncDesc.opcodes
  split
  · exact List.mem_map.mpr ⟨0, by simp, by simp⟩
  · simp

theorem digit_lt {o : Op} (row : o ∈ Op.rows) {digit : Nat} (group : (desc o).enc.modrm = .digit digit) :
    digit < 8 := by
  have entry := List.all_eq_true.mp (Op.reachable_of_row row) _ (opcode_member (desc o).enc)
  simp only [group, Bool.and_eq_true, decide_eq_true_eq] at entry
  exact entry.1.1

/-! ## Operand fields -/

/-- An r/m operand: a register (GPR or XMM, matching `rmXmm`) or a canonical memory address. -/
def RMArg (rmXmm : Bool) : Arg → Prop
  | .reg _ => rmXmm = false
  | .xmm _ => rmXmm = true
  | .mem address => address.canonical = true
  | .imm _ => False

theorem rmOperand_decode (rmXmm : Bool) (rex : Decode.Rex) (regField : Nat) (arg : Arg) (ok : RMArg rmXmm arg)
    (hx : rex.x = (rmTail regField arg).rexX) (hb : rex.b = (rmTail regField arg).rexB)
    (rest : List UInt8) :
    ∃ modrm more, (rmTail regField arg).bytes = modrm :: more ∧ Decode.modReg modrm = regField % 8 ∧
      Decode.rmOperand rmXmm rex modrm (more ++ rest) = some (arg, rest) := by
  cases arg with
  | reg register =>
      simp only [RMArg] at ok
      subst ok
      simp only [rmTail] at hx hb
      refine ⟨modRM 3 regField (registerLow (gprCode register)), [], rfl, by simp, ?_⟩
      simp [Decode.rmOperand, hx, hb, RegOp.toArg]
  | xmm register =>
      simp only [RMArg] at ok
      subst ok
      simp only [rmTail] at hx hb
      refine ⟨modRM 3 regField (registerLow (xmmCode register)), [], rfl, by simp, ?_⟩
      simp [Decode.rmOperand, hx, hb, RegOp.toArg]
  | mem address =>
      obtain ⟨modrm, more, shape, notReg, field, parsed⟩ :=
        memoryTail_decode rex regField address ok hx hb rest
      refine ⟨modrm, more, shape, field, ?_⟩
      simp [Decode.rmOperand, notReg, parsed]
  | imm value => exact False.elim ok

theorem byteRegistersOk_view (enc : EncDesc) (f : Fields) :
    Decode.byteRegistersOk enc (rexView enc f).isSome f.reg f.rm = true := by
  unfold Decode.byteRegistersOk rexView
  split
  · simp
  · rename_i absent
    simp only [rexPresent, Bool.or_eq_true, not_or, Bool.not_eq_true] at absent
    have force := absent.2
    simp only [byteForce, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at force
    simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff]
    refine ⟨?_, ?_⟩
    · rcases force.1 with byteReg | high
      · exact Or.inl byteReg
      · exact Or.inr high
    · rcases force.2 with byteRM | high
      · exact Or.inl byteRM
      · right
        cases hrm : f.rm with
        | none => rfl
        | some arg =>
            rw [hrm] at high
            cases arg <;> simp_all

end IxCC.X86.Encode
