import IxCC.X86.StreamK

/-!
# Certified compact x86-64 encoding (`rel8` branches/jumps and aligned multi-byte NOPs)

This module extends the certified x86-64 stream encoder and validator with an
explicit per-block `EncodingPlan` specifying:

- `jccShort`: emit 2-byte `jcc rel8` (`70+cc ib`) instead of 6-byte `jcc rel32`
  (`0F 80+cc id`);
- `jmpShort`: emit 2-byte `jmp rel8` (`EB ib`) instead of 5-byte `jmp rel32`
  (`E9 id`) for `.jump`, `.tailCall`, and the false-edge jump of `.branch ... .rel32`;
- `padBefore`: emit `padBefore` bytes of canonical multi-byte NOP padding
  (`66 90`, `0F 1F /0`, `66 0F 1F /0`) immediately before the block's entry so
  loop headers and function entries can be 16-byte aligned.

All existing typed `Program`, `Block`, `Terminator`, and `Reach` types remain
unchanged, and `EncodingPlan.default n` reduces identically to `Encode.encode`
and `Stream.check`. Both an `O(n)` indexed validator (`checkWithIndexed`) and
an `O(n log n)` kernel-evaluable validator (`checkWithK`, using
`Stream.OffsetTree` and `Decode.oneFast`) are provided alongside the reference
specification (`checkWith`).
-/

namespace IxCC.X86.Compact

open IxCC.X86

/-- Per-block compact encoding controls. -/
structure BlockEnc where
  /-- Encode `jcc` as 2-byte `jcc rel8` (`70+cc ib`) instead of 6-byte `jcc rel32`. -/
  jccShort : Bool := false
  /-- Encode `jmp` (or the false-edge jump of a non-fall-through branch) as 2-byte `jmp rel8` (`EB ib`). -/
  jmpShort : Bool := false
  /-- Elide `.jump target` (0 bytes) when `block` is non-empty and falls straight into `target`. -/
  jmpFall : Bool := false
  /-- Number of canonical multi-byte NOP bytes emitted before the block's entry (`0` or `≥ 2`). -/
  padBefore : Nat := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Per-block encoding plan for an entire program. -/
structure EncodingPlan where
  blocks : Array BlockEnc
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- The baseline `rel32`, unaligned encoding plan. -/
def EncodingPlan.default (n : Nat) : EncodingPlan :=
  { blocks := Array.replicate n {} }

/-- Per-block plan lookup with default fallback for out-of-range indices. -/
def EncodingPlan.at (plan : EncodingPlan) (index : Nat) : BlockEnc :=
  plan.blocks[index]?.getD {}

@[simp] theorem EncodingPlan.at_default (n index : Nat) :
    (EncodingPlan.default n).at index = {} := by
  simp only [EncodingPlan.at, EncodingPlan.default]
  by_cases h : index < n
  · simp [h]
  · simp [h]

/-! ## Canonical multi-byte NOP padding -/

/-- Canonical multi-byte NOP row `(op, args)` for lengths `2..9`.
Single-byte `0x90` is excluded from the ISA table so lone `0x90` remains
rejected by the decoder; alignment padding uses `66 90` (2B), `0F 1F /0`
(3, 7, 8B), and `66 0F 1F /0` (4, 5, 6, 9B). -/
def nopRow : Nat → Op × List Arg
  | 2 => (Op.nop2, [])
  | 3 => (Op.nopM32, [.mem { base := some .rax }])
  | 4 => (Op.nopM16, [.mem { base := some .rax }])
  | 5 => (Op.nopM16, [.mem { base := some .rax, index := some .rax, scale := .one }])
  | 6 => (Op.nopM16, [.mem { base := some .rbp, index := some .rax, scale := .one }])
  | 7 => (Op.nopM32, [.mem { base := some .rax, displacement := 128 }])
  | 8 => (Op.nopM32, [.mem { base := some .rax, index := some .rax, scale := .one, displacement := 128 }])
  | _ => (Op.nopM16, [.mem { base := some .rax, index := some .rax, scale := .one, displacement := 128 }])

/-- The exact decoded operation of a canonical `k`-byte NOP (`2 ≤ k ≤ 9`). -/
def nopOperation (k : Nat) : Decode.Operation :=
  let r := nopRow k
  .op r.1 r.2

/-- Decompose a valid pad byte count (`k ≠ 1`) into a minimal sequence of
multi-byte NOP lengths in `[2, 9]`. For `k ≤ 18` (`k ≠ 1`), at most 2 NOP
instructions are emitted. -/
def nopLengths (k : Nat) : List Nat :=
  if k < 2 then []
  else if k ≤ 9 then [k]
  else if k == 10 then [7, 3]
  else 9 :: nopLengths (k - 9)
termination_by k

/-- Raw byte list of a `k`-byte canonical multi-byte NOP pad. -/
def nopPadList (k : Nat) : List UInt8 :=
  (nopLengths k).flatMap fun len =>
    let r := nopRow len
    Encode.encodeList r.1 r.2

/-- ByteArray of a `k`-byte canonical multi-byte NOP pad. -/
def nopPadBytes (k : Nat) : ByteArray :=
  Encode.bytes (nopPadList k)

/-- Minimum valid multi-byte NOP pad (`≠ 1`) that aligns `cursor` to a multiple
of `align`. When `align = 16` and `cursor % 16 = 15`, emits 17 bytes (`9 + 8`,
two NOP instructions) so the aligned block still begins at `0 mod 16`. -/
def padForAlign (cursor align : Nat) : Nat :=
  if align ≤ 1 then 0
  else
    let rem := (align - cursor % align) % align
    if rem == 1 then align + 1 else rem

/-- Maximum number of NOP instructions in any single block's pad. -/
def maxPadSteps (plan : EncodingPlan) : Nat :=
  plan.blocks.foldl (fun acc enc => max acc (nopLengths enc.padBefore).length) 0

@[simp] theorem nopLengths_zero : nopLengths 0 = [] := by
  unfold nopLengths; rfl

@[simp] theorem nopPadList_zero : nopPadList 0 = [] := by
  simp [nopPadList]

@[simp] theorem nopPadBytes_zero : nopPadBytes 0 = ByteArray.empty := by
  simp [nopPadBytes, Encode.bytes]; rfl

theorem nopRow_size {k : Nat} (lo : 2 ≤ k) (hi : k ≤ 9) :
    (Encode.encodeList (nopRow k).1 (nopRow k).2).length = k := by
  have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem nopLengths_bounds : ∀ (k : Nat) {len : Nat}, len ∈ nopLengths k → 2 ≤ len ∧ len ≤ 9 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro len hmem
    unfold nopLengths at hmem
    by_cases h1 : k < 2
    · simp [h1] at hmem
    · by_cases h2 : k ≤ 9
      · simp only [h1, h2, ↓reduceIte, List.mem_singleton] at hmem
        omega
      · by_cases h3 : k == 10
        · simp only [h1, h2, h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          omega
        · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true] at hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · omega
          · exact ih (k - 9) (by omega) htail

theorem nopLengths_sum : ∀ (k : Nat), k ≠ 1 → (nopLengths k).sum = k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hne
    unfold nopLengths
    by_cases h1 : k < 2
    · have hk0 : k = 0 := by omega
      simp [hk0]
    · by_cases h2 : k ≤ 9
      · simp [h1, h2]
      · by_cases h3 : k == 10
        · have hk10 : k = 10 := beq_iff_eq.mp h3
          simp [hk10]
        · have hne10 : k ≠ 10 := fun h => h3 (beq_iff_eq.mpr h)
          simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.sum_cons]
          have hsub := ih (k - 9) (by omega) (by omega)
          omega

theorem nopPadList_length {k : Nat} (hne : k ≠ 1) : (nopPadList k).length = k := by
  unfold nopPadList
  rw [List.length_flatMap]
  have hmap : (nopLengths k).map (fun len => (Encode.encodeList (nopRow len).1 (nopRow len).2).length) =
      (nopLengths k).map id :=
    List.map_congr_left fun len hmem => by
      have ⟨lo, hi⟩ := nopLengths_bounds k hmem
      exact nopRow_size lo hi
  rw [hmap, List.map_id]
  exact nopLengths_sum k hne

theorem nopPadBytes_size {k : Nat} (hne : k ≠ 1) : (nopPadBytes k).size = k := by
  simpa [nopPadBytes, Encode.bytes, ByteArray.size] using nopPadList_length hne

theorem padForAlign_valid (cursor align : Nat) : padForAlign cursor align ≠ 1 := by
  unfold padForAlign
  split
  · omega
  · rename_i h
    dsimp only
    split
    · omega
    · rename_i hne
      intro heq
      exact hne (beq_iff_eq.mpr heq)

theorem padForAlign_mod (cursor align : Nat) (hpos : 0 < align) :
    (cursor + padForAlign cursor align) % align = 0 := by
  unfold padForAlign
  by_cases hle : align ≤ 1
  · have ha : align = 1 := by omega
    simp [ha, Nat.mod_one]
  · simp only [hle, ↓reduceIte]
    have hlt : cursor % align < align := Nat.mod_lt cursor hpos
    by_cases hrem : (align - cursor % align) % align == 1
    · simp only [hrem, ↓reduceIte]
      have hr : (align - cursor % align) % align = 1 := beq_iff_eq.mp hrem
      have hdiv : cursor = align * (cursor / align) + cursor % align := (Nat.div_add_mod cursor align).symm
      by_cases h0 : cursor % align = 0
      · simp [h0] at hr
      · have hsmall : align - cursor % align < align := by omega
        rw [Nat.mod_eq_of_lt hsmall] at hr
        have hc : cursor % align = align - 1 := by omega
        have heq : cursor + (align + 1) = (cursor / align + 2) * align := by
          rw [Nat.add_mul, Nat.mul_comm (cursor / align) align]; omega
        rw [heq, Nat.mul_mod_left]
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : cursor % align = 0
      · simp [h0]
      · have hsmall : align - cursor % align < align := by omega
        rw [Nat.mod_eq_of_lt hsmall]
        have hdiv : cursor = align * (cursor / align) + cursor % align := (Nat.div_add_mod cursor align).symm
        have heq : cursor + (align - cursor % align) = (cursor / align + 1) * align := by
          rw [Nat.add_mul, Nat.mul_comm (cursor / align) align]; omega
        rw [heq, Nat.mul_mod_left]

/-! ## Canonical byte positions under an `EncodingPlan` -/

def terminatorSizeWith (enc : BlockEnc) : Terminator → Nat
  | .jump _ => if enc.jmpFall then 0 else if enc.jmpShort then 2 else 5
  | .tailCall _ => if enc.jmpShort then 2 else 5
  | .branch producer args _ _ _ .rel32 =>
      (Encode.encodeOp producer args).size + (if enc.jccShort then 2 else 6) + (if enc.jmpShort then 2 else 5)
  | .branch producer args _ _ _ .fall =>
      (Encode.encodeOp producer args).size + (if enc.jccShort then 2 else 6)
  | .ret => 1
  | .externBlob k => k.size

def blockBodySizeWith (enc : BlockEnc) (block : Block) : Nat :=
  (Stream.instructionSizes block).sum + terminatorSizeWith enc block.terminator

def blockSlotSizeWith (enc : BlockEnc) (block : Block) : Nat :=
  enc.padBefore + blockBodySizeWith enc block

def slotSizesWith (program : Program) (plan : EncodingPlan) : List Nat :=
  program.blocks.toList.zipIdx.map fun (block, index) => blockSlotSizeWith (plan.at index) block

def textSizeWith (program : Program) (plan : EncodingPlan) : Nat :=
  (slotSizesWith program plan).sum

def slotOffsetWith (program : Program) (plan : EncodingPlan) (index : Nat) : Nat :=
  Stream.prefixSize (slotSizesWith program plan) index

def blockStartWith (program : Program) (plan : EncodingPlan) (index : Nat) : Nat :=
  slotOffsetWith program plan index + (plan.at index).padBefore

def blockOffsetsWith (program : Program) (plan : EncodingPlan) : Array Nat :=
  (List.range program.blocks.size).toArray.map (blockStartWith program plan)

def pcOffsetWith? (program : Program) (plan : EncodingPlan) (pc : PC) : Option Nat := do
  let block ← program.blocks[pc.block.toNat]?
  if pc.offset.toNat ≤ block.instructions.size then
    some (blockStartWith program plan pc.block.toNat + Stream.instructionOffset block pc.offset.toNat)
  else none

theorem terminatorSizeWith_pos_of_ne_fall (enc : BlockEnc) (terminator : Terminator)
    (h : enc.jmpFall = false ∨ ∀ t, terminator ≠ .jump t) :
    0 < terminatorSizeWith enc terminator := by
  rcases enc with ⟨jccShort, jmpShort, jmpFall, padBefore⟩
  cases terminator with
  | jump t =>
    rcases h with rfl | hne
    · cases jmpShort <;> simp [terminatorSizeWith]
    · exact absurd rfl (hne t)
  | tailCall _ => cases jmpShort <;> simp [terminatorSizeWith]
  | ret => simp [terminatorSizeWith]
  | externBlob k => exact k.size_pos
  | branch _ _ _ _ _ reach =>
    cases reach <;> cases jccShort <;> cases jmpShort <;> simp [terminatorSizeWith] <;> omega

theorem blockBodySizeWith_pos (enc : BlockEnc) (block : Block)
    (h : enc.jmpFall = true → 0 < block.instructions.size) :
    0 < blockBodySizeWith enc block := by
  unfold blockBodySizeWith
  cases hf : enc.jmpFall with
  | false =>
    have := terminatorSizeWith_pos_of_ne_fall enc block.terminator (.inl hf)
    omega
  | true =>
    have hsz := h hf
    have h0 : block.instructions.toList.length = block.instructions.size := Array.length_toList
    cases hlist : block.instructions.toList with
    | nil => rw [hlist] at h0; simp at h0; omega
    | cons first rest =>
      have hpos := Stream.instructionSize_pos first
      simp only [Stream.instructionSizes, hlist, List.map_cons, List.sum_cons]
      omega

@[simp] theorem terminatorSizeWith_default (terminator : Terminator) :
    terminatorSizeWith {} terminator = Stream.terminatorSize terminator := by
  cases terminator with
  | branch _ _ _ _ _ reach => cases reach <;> simp [terminatorSizeWith, Stream.terminatorSize]
  | _ => simp [terminatorSizeWith, Stream.terminatorSize]

@[simp] theorem blockBodySizeWith_default (block : Block) :
    blockBodySizeWith {} block = Stream.blockSize block := by
  simp [blockBodySizeWith, Stream.blockSize]

@[simp] theorem blockSlotSizeWith_default (block : Block) :
    blockSlotSizeWith {} block = Stream.blockSize block := by
  simp [blockSlotSizeWith]

theorem slotSizesWith_length (program : Program) (plan : EncodingPlan) :
    (slotSizesWith program plan).length = program.blocks.size := by
  simp [slotSizesWith]

theorem slotSizesWith_getElem? {program : Program} {plan : EncodingPlan} {index : Nat} {block : Block}
    (found : program.blocks[index]? = some block) :
    (slotSizesWith program plan)[index]? = some (blockSlotSizeWith (plan.at index) block) := by
  have hlt : index < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
  have heq : program.blocks[index] = block := (Array.getElem?_eq_some_iff.mp found).2
  have hlen : index < (slotSizesWith program plan).length := by simpa [slotSizesWith_length] using hlt
  rw [List.getElem?_eq_getElem hlen]
  simp [slotSizesWith, heq]

theorem slotSizesWith_default (program : Program) (n : Nat) :
    slotSizesWith program (.default n) = Stream.blockSizes program := by
  apply List.ext_getElem?
  intro index
  by_cases h : index < program.blocks.size
  · have found : program.blocks[index]? = some program.blocks[index] := Array.getElem?_eq_getElem h
    rw [slotSizesWith_getElem? found, EncodingPlan.at_default, blockSlotSizeWith_default]
    simp [Stream.blockSizes, h]
  · rw [List.getElem?_eq_none (by simpa [slotSizesWith_length] using Nat.le_of_not_lt h)]
    rw [List.getElem?_eq_none (by simp [Stream.blockSizes]; omega)]

theorem textSizeWith_default (program : Program) (n : Nat) :
    textSizeWith program (.default n) = Stream.textSize program := by
  simp [textSizeWith, Stream.textSize, slotSizesWith_default]

theorem slotOffsetWith_default (program : Program) (n index : Nat) :
    slotOffsetWith program (.default n) index = Stream.blockOffset program index := by
  simp [slotOffsetWith, Stream.blockOffset, slotSizesWith_default]

theorem blockStartWith_default (program : Program) (n index : Nat) :
    blockStartWith program (.default n) index = Stream.blockOffset program index := by
  simp [blockStartWith, slotOffsetWith_default]

theorem blockOffsetsWith_default (program : Program) (n : Nat) :
    blockOffsetsWith program (.default n) = Stream.blockOffsets program := by
  simp [blockOffsetsWith, Stream.blockOffsets, blockStartWith_default]

theorem slotOffsetWith_zero (program : Program) (plan : EncodingPlan) :
    slotOffsetWith program plan 0 = 0 := Stream.prefix_zero _

theorem slotOffsetWith_next {program : Program} {plan : EncodingPlan} {index : Nat} {block : Block}
    (found : program.blocks[index]? = some block) :
    slotOffsetWith program plan (index + 1) =
      slotOffsetWith program plan index + blockSlotSizeWith (plan.at index) block := by
  rw [slotOffsetWith, Stream.prefix_succ, slotSizesWith_getElem? found]
  rfl

theorem slotOffsetWith_end (program : Program) (plan : EncodingPlan) :
    slotOffsetWith program plan program.blocks.size = textSizeWith program plan := by
  unfold slotOffsetWith Stream.prefixSize textSizeWith
  rw [List.take_of_length_le (by simp [slotSizesWith_length])]

theorem slot_end_le {program : Program} {plan : EncodingPlan} {index : Nat} {block : Block}
    (found : program.blocks[index]? = some block) :
    slotOffsetWith program plan index + blockSlotSizeWith (plan.at index) block ≤ textSizeWith program plan := by
  rw [← slotOffsetWith_next found]
  exact Stream.prefix_le_sum _ _

theorem terminator_bound_with {program : Program} {plan : EncodingPlan} {index : Nat} {block : Block}
    (found : program.blocks[index]? = some block) :
    blockStartWith program plan index + Stream.instructionOffset block block.instructions.size +
      terminatorSizeWith (plan.at index) block.terminator ≤ textSizeWith program plan := by
  have h := slot_end_le (plan := plan) found
  simp only [blockStartWith, blockSlotSizeWith, blockBodySizeWith, Stream.instructionOffset_end] at h ⊢
  omega

theorem blockStartWith_lt {program : Program} {plan : EncodingPlan} {index : Nat} {block : Block}
    (found : program.blocks[index]? = some block)
    (hnonEmpty : (plan.at index).jmpFall = true → 0 < block.instructions.size) :
    blockStartWith program plan index < textSizeWith program plan := by
  have h := slot_end_le (plan := plan) found
  have hpos := blockBodySizeWith_pos (plan.at index) block hnonEmpty
  simp only [blockStartWith, blockSlotSizeWith] at h ⊢
  omega

theorem pcOffsetWith_info {program : Program} {plan : EncodingPlan} {pc : PC} {offset : Nat}
    (found : pcOffsetWith? program plan pc = some offset) :
    ∃ block, program.blocks[pc.block.toNat]? = some block ∧ pc.offset.toNat ≤ block.instructions.size ∧
      offset = blockStartWith program plan pc.block.toNat + Stream.instructionOffset block pc.offset.toNat := by
  unfold pcOffsetWith? at found
  cases blockFound : program.blocks[pc.block.toNat]? with
  | none => simp [blockFound] at found
  | some block =>
    simp only [blockFound, bind, Option.bind] at found
    split at found
    · rename_i hle
      exact ⟨block, rfl, hle, (Option.some.inj found).symm⟩
    · contradiction

theorem block_entry_with {program : Program} {plan : EncodingPlan} {block : Block} {id : BlockId}
    (found : program.blocks[id.toNat]? = some block) :
    pcOffsetWith? program plan ⟨id, 0⟩ = some (blockStartWith program plan id.toNat) := by
  simp [pcOffsetWith?, found, Stream.instructionOffset_zero]

theorem pcOffsetWith_next {checked : Checked} {plan : EncodingPlan} {pc : PC} {block : Block}
    {instruction : Instr}
    (found : checked.program.blocks[pc.block.toNat]? = some block)
    (located : block.instructions[pc.offset.toNat]? = some instruction) :
    pcOffsetWith? checked.program plan { pc with offset := pc.offset + 1 } =
      some (blockStartWith checked.program plan pc.block.toNat +
        Stream.instructionOffset block pc.offset.toNat + Stream.instructionSize instruction) := by
  have next := Stream.pc_next found located
  have bound := (Array.getElem?_eq_some_iff.mp located).1
  simp only [pcOffsetWith?, found, next.2, bind, Option.bind]
  have hle : pc.offset.toNat + 1 ≤ block.instructions.size := by omega
  simp only [hle, ↓reduceIte, Stream.instructionOffset_next located, Nat.add_assoc]

end IxCC.X86.Compact

/-! ## Compact encoder (`EncodeCompact`) -/

namespace IxCC.X86.EncodeCompact

open IxCC.X86 IxCC.X86.Encode IxCC.X86.Compact

inductive FixupWidth where
  | rel32
  | rel8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

structure Fixup where
  offset : Nat
  width : FixupWidth
  target : Encode.FixupTarget
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

structure Chunk where
  bytes : ByteArray
  fixups : Array Fixup
  deriving Inhabited

def Chunk.empty : Chunk := { bytes := ByteArray.empty, fixups := #[] }

def Chunk.ofEncode (chunk : Encode.Chunk) : Chunk :=
  { bytes := chunk.bytes
    fixups := chunk.fixups.map fun f => { offset := f.offset, width := .rel32, target := f.target } }

def Chunk.raw (encoded : ByteArray) : Chunk :=
  { bytes := encoded, fixups := #[] }

def Chunk.append (left right : Chunk) : Chunk :=
  { bytes := left.bytes ++ right.bytes
    fixups := left.fixups ++ right.fixups.map fun fixup =>
      { fixup with offset := left.bytes.size + fixup.offset } }

def rel32Chunk (o : Op) (target : Encode.FixupTarget) : Chunk :=
  Chunk.ofEncode (Encode.rel32 o target)

def rel8Chunk (o : Op) (target : Encode.FixupTarget) : Chunk :=
  let encoded := encodeOp o [.imm 0]
  { bytes := encoded
    fixups := #[{ offset := encoded.size - 1, width := .rel8, target }] }

def encodeTerminatorWith (enc : BlockEnc) : Terminator → Chunk
  | .jump target =>
      if enc.jmpFall then Chunk.raw ByteArray.empty
      else if enc.jmpShort then rel8Chunk Op.jmpRel8 (.block target)
      else rel32Chunk Op.jmpRel32 (.block target)
  | .tailCall target =>
      if enc.jmpShort then rel8Chunk Op.jmpRel8 (.block target)
      else rel32Chunk Op.jmpRel32 (.block target)
  | .branch producer args condition ifTrue ifFalse .rel32 =>
      let jcc := if enc.jccShort then rel8Chunk (Op.jccRel8 condition) (.block ifTrue)
        else rel32Chunk (Op.jccRel32 condition) (.block ifTrue)
      let jmp := if enc.jmpShort then rel8Chunk Op.jmpRel8 (.block ifFalse)
        else rel32Chunk Op.jmpRel32 (.block ifFalse)
      (Chunk.raw (encodeOp producer args)).append (jcc.append jmp)
  | .branch producer args condition ifTrue _ .fall =>
      let jcc := if enc.jccShort then rel8Chunk (Op.jccRel8 condition) (.block ifTrue)
        else rel32Chunk (Op.jccRel32 condition) (.block ifTrue)
      (Chunk.raw (encodeOp producer args)).append jcc
  | .ret => Chunk.raw (encodeOp Op.retZO [])
  | .externBlob k => Chunk.raw k.bytes

def encodeBlockWith (enc : BlockEnc) (block : Block) : Chunk :=
  let pad := Chunk.raw (nopPadBytes enc.padBefore)
  let instructions := block.instructions.foldl
    (fun output instruction => output.append (Chunk.ofEncode (encodeInstr instruction)))
    pad
  instructions.append (encodeTerminatorWith enc block.terminator)

def layoutSlots (chunks : Array Chunk) : Array Nat := Id.run do
  let mut offsets := #[]
  let mut cursor := 0
  for chunk in chunks do
    offsets := offsets.push cursor
    cursor := cursor + chunk.bytes.size
  return offsets

def concatenateChunks (chunks : Array Chunk) : ByteArray :=
  chunks.foldl (fun output chunk => output ++ chunk.bytes) ByteArray.empty

def locatedCompactFixups (chunks : Array Chunk) (slotOffsets : Array Nat) : Array Fixup := Id.run do
  let mut output := #[]
  for index in List.range chunks.size do
    let base := slotOffsets[index]!
    for fixup in chunks[index]!.fixups do
      output := output.push { fixup with offset := base + fixup.offset }
  return output

/-- Encode a checked program according to `plan`, emitting multi-byte NOP
padding before aligned blocks and patching both `rel32` and `rel8` fixups. -/
def encodeWith (checked : Checked) (plan : EncodingPlan) : Except Encode.Error Encode.Output := do
  let n := checked.program.blocks.size
  if (List.range n).any (fun index => (plan.at index).padBefore == 1) then
    throw .malformedControl
  let chunks : Array Chunk := (List.range n).toArray.map fun index =>
    encodeBlockWith (plan.at index) checked.program.blocks[index]!
  let slotOffsets := layoutSlots chunks
  let blockOffsets : Array Nat := (List.range n).toArray.map fun index =>
    slotOffsets[index]! + (plan.at index).padBefore
  let mut text := concatenateChunks chunks
  let mut relocations : Array Encode.Relocation := #[]
  for fixup in locatedCompactFixups chunks slotOffsets do
    match fixup.target with
    | .intrinsic intrinsic =>
        relocations := relocations.push
          { offset := fixup.offset, symbol := intrinsicSymbol intrinsic }
    | .block target =>
        let some targetOffset := blockOffsets[target.toNat]?
          | throw (.missingBlock target)
        match fixup.width with
        | .rel32 =>
            let afterPatch := fixup.offset + 4
            let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned32 displacement then
              text ← patchSigned32 text fixup.offset displacement
            else
              throw (Encode.Error.displacementOutOfRange afterPatch targetOffset)
        | .rel8 =>
            let afterPatch := fixup.offset + 1
            let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned8 displacement then
              text ← patchSigned8 text fixup.offset displacement
            else
              throw (Encode.Error.displacementOutOfRange afterPatch targetOffset)
  return { text, blockOffsets, relocations }

end IxCC.X86.EncodeCompact

/-! ## Certified compact stream validation (`StreamCompact`) -/

namespace IxCC.X86.StreamCompact

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream

def displacement8 (next target : Nat) : UInt8 :=
  Encode.signed8Byte ((target : Int) - next)

def targets32 (program : Program) (plan : EncodingPlan) (text : ByteArray) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned32 ((blockStartWith program plan target.toNat : Int) - (offset + length)) &&
    decodes text offset (operation (displacement (offset + length) (blockStartWith program plan target.toNat))) length

def targets8 (program : Program) (plan : EncodingPlan) (text : ByteArray) (offset : Nat)
    (operation : UInt8 → Decode.Operation) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned8 ((blockStartWith program plan target.toNat : Int) - (offset + 2)) &&
    decodes text offset (operation (displacement8 (offset + 2) (blockStartWith program plan target.toNat))) 2

def fallsWith (program : Program) (plan : EncodingPlan) (offset : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) && slotOffsetWith program plan target.toNat == offset

/-- Check that every canonical NOP in `lengths` decodes at consecutive offsets starting at `offset`. -/
def nopLengthsMatch (dec : ByteArray → Nat → Decode.Operation → Nat → Bool)
    (text : ByteArray) : Nat → List Nat → Bool
  | _, [] => true
  | offset, len :: rest =>
      dec text offset (nopOperation len) len && nopLengthsMatch dec text (offset + len) rest

def nopPadMatches (text : ByteArray) (offset pad : Nat) : Bool :=
  decide (pad ≠ 1) && nopLengthsMatch decodes text offset (nopLengths pad)

def instructionMatchesWith (program : Program) (plan : EncodingPlan) (text : ByteArray)
    (externals : ExternalTargets) (offset : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => targets32 program plan text offset .call 5 target
  | .callRuntime intrinsic =>
      match externals intrinsic with
      | none => decodes text offset (.call 0) 5
      | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
          decodes text offset (.call (externalDisplacement (offset + 5) target)) 5
  | .fused producer pargs consumer cargs =>
      let size := (Encode.encodeOp producer pargs).size
      decodes text offset (.op producer pargs) size &&
        decodes text (offset + size) (.op consumer cargs) (Encode.encodeOp consumer cargs).size
  | .chain first rest => rowsMatch decodes text offset (first :: rest)
  | _ => decodes text offset (Encode.instructionOperation instruction) (instructionSize instruction)

def terminatorMatchesWith (program : Program) (plan : EncodingPlan) (enc : BlockEnc)
    (text : ByteArray) (offset : Nat) : Terminator → Bool
  | .jump target =>
      if enc.jmpFall then fallsWith program plan offset target
      else if enc.jmpShort then targets8 program plan text offset .jump8 target
      else targets32 program plan text offset .jump 5 target
  | .tailCall target =>
      if enc.jmpShort then targets8 program plan text offset .jump8 target
      else targets32 program plan text offset .jump 5 target
  | .ret => decodes text offset .ret 1
  | .externBlob k => bytesMatchList text offset k.bytesList
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeOp producer args).size
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8 program plan text (offset + size) (.branch8 condition) yes
        else targets32 program plan text (offset + size) (.branch condition) 6 yes
      let jmpOk := if enc.jmpShort then targets8 program plan text (offset + size + jccLen) .jump8 no
        else targets32 program plan text (offset + size + jccLen) .jump 5 no
      decodes text offset (.op producer args) size && jccOk && jmpOk
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeOp producer args).size
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8 program plan text (offset + size) (.branch8 condition) yes
        else targets32 program plan text (offset + size) (.branch condition) 6 yes
      decodes text offset (.op producer args) size && jccOk && fallsWith program plan (offset + size + jccLen) no

def expectedRelocationsWith (program : Program) (plan : EncodingPlan) : Array Encode.Relocation :=
  ((program.blocks.toList.zipIdx).flatMap fun (block, blockIndex) =>
    block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
      match instruction with
      | .callRuntime intrinsic => some {
          offset := blockStartWith program plan blockIndex + instructionOffset block instructionIndex + 1
          symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
      | _ => none).toArray

def blockMatchesWith (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets) (blockIndex : Nat) : Bool :=
  match program.blocks[blockIndex]? with
  | none => false
  | some block =>
      let enc := plan.at blockIndex
      let slot := slotOffsetWith program plan blockIndex
      let start := blockStartWith program plan blockIndex
      nopPadMatches output.text slot enc.padBefore &&
        (!enc.jmpFall || !block.instructions.isEmpty) &&
        (List.range block.instructions.size).all (fun index =>
          match block.instructions[index]? with
          | none => false
          | some instruction => instructionMatchesWith program plan output.text externals
              (start + instructionOffset block index) instruction) &&
        terminatorMatchesWith program plan enc output.text
          (start + instructionOffset block block.instructions.size) block.terminator

def checkWith (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) : Bool :=
  decide (textSizeWith program plan < UInt64.size) &&
    output.text.size == textSizeWith program plan &&
    output.blockOffsets == blockOffsetsWith program plan &&
    output.relocations == expectedRelocationsWith program plan &&
    (List.range program.blocks.size).all (blockMatchesWith program plan output externals)

/-- Fail-closed compact stream certificate. -/
structure Valid (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) : Prop where
  textBound : textSizeWith program plan < UInt64.size
  textLength : output.text.size = textSizeWith program plan
  offsets : output.blockOffsets = blockOffsetsWith program plan
  relocations : output.relocations = expectedRelocationsWith program plan
  pad : ∀ blockIndex < program.blocks.size,
    nopPadMatches output.text (slotOffsetWith program plan blockIndex) (plan.at blockIndex).padBefore = true
  jmpFallNonEmpty : ∀ blockIndex block, program.blocks[blockIndex]? = some block →
    (plan.at blockIndex).jmpFall = true → 0 < block.instructions.size
  instruction : ∀ blockIndex block, program.blocks[blockIndex]? = some block →
    ∀ index instruction, block.instructions[index]? = some instruction →
      instructionMatchesWith program plan output.text externals
        (blockStartWith program plan blockIndex + instructionOffset block index) instruction = true
  terminator : ∀ blockIndex block, program.blocks[blockIndex]? = some block →
    terminatorMatchesWith program plan (plan.at blockIndex) output.text
      (blockStartWith program plan blockIndex + instructionOffset block block.instructions.size) block.terminator = true

theorem Valid.blockStartWith_lt {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid program plan output externals)
    {index : Nat} {block : Block} (found : program.blocks[index]? = some block) :
    Compact.blockStartWith program plan index < Compact.textSizeWith program plan :=
  Compact.blockStartWith_lt found (valid.jmpFallNonEmpty index block found)

theorem Valid.pcOffsetWith_small {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid program plan output externals)
    {pc : PC} {offset : Nat} (found : Compact.pcOffsetWith? program plan pc = some offset) :
    offset < Compact.textSizeWith program plan := by
  obtain ⟨block, blockFound, bound, heq⟩ := Compact.pcOffsetWith_info found
  subst heq
  by_cases hlt : pc.offset.toNat < block.instructions.size
  · have hpos : ∀ s ∈ instructionSizes block, 0 < s := fun s hs => by
      simp only [instructionSizes, List.mem_map] at hs
      obtain ⟨instr, _, rfl⟩ := hs
      exact instructionSize_pos instr
    have hstrict := prefix_strict (instructionSizes block) hpos hlt (by simp [instructionSizes])
    have hterm := Compact.terminator_bound_with (plan := plan) blockFound
    unfold instructionOffset at hterm ⊢
    omega
  · have heqPos : pc.offset.toNat = block.instructions.size := by omega
    rw [heqPos]
    cases hterm : block.terminator with
    | jump target =>
      cases hfall : (plan.at pc.block.toNat).jmpFall with
      | true =>
        have hacc := valid.terminator pc.block.toNat block blockFound
        simp only [hterm, terminatorMatchesWith, hfall, ↓reduceIte, fallsWith,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hacc
        obtain ⟨htLt, hslot⟩ := hacc
        have htFound : program.blocks[target.toNat]? = some program.blocks[target.toNat] :=
          Array.getElem?_eq_getElem htLt
        have hltT := valid.blockStartWith_lt htFound
        unfold Compact.blockStartWith at hltT
        omega
      | false =>
        have hb := Compact.terminator_bound_with (plan := plan) blockFound
        have hp := Compact.terminatorSizeWith_pos_of_ne_fall (plan.at pc.block.toNat) block.terminator (.inl hfall)
        omega
    | tailCall _ | ret | externBlob _ | branch _ _ _ _ _ _ =>
      have hb := Compact.terminator_bound_with (plan := plan) blockFound
      have hp := Compact.terminatorSizeWith_pos_of_ne_fall (plan.at pc.block.toNat) block.terminator (.inr (by rw [hterm]; intro _; simp))
      omega

theorem checkWith_sound {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (accepted : checkWith program plan output externals = true) :
    Valid program plan output externals := by
  simp only [checkWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at accepted
  obtain ⟨bound, length, offsets, relocations, blocks⟩ := accepted
  refine ⟨bound, length, offsets, relocations, ?_, ?_, ?_, ?_⟩
  · intro blockIndex blockBound
    have row := List.all_eq_true.mp blocks blockIndex (List.mem_range.mpr blockBound)
    have found : program.blocks[blockIndex]? = some program.blocks[blockIndex] :=
      Array.getElem?_eq_getElem blockBound
    simp only [blockMatchesWith, found, Bool.and_eq_true] at row
    exact row.1.1.1
  · intro blockIndex block found hfall
    have blockBound : blockIndex < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
    have row := List.all_eq_true.mp blocks blockIndex (List.mem_range.mpr blockBound)
    simp only [blockMatchesWith, found, hfall, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true] at row
    have hne : (!block.instructions.isEmpty) = true := by
      rcases row.1.1.2 with h | h
      · cases h
      · exact h
    cases hsz : block.instructions.size with
    | zero => simp [Array.isEmpty, hsz] at hne
    | succ _ => exact Nat.succ_pos _
  · intro blockIndex block found index instruction foundInstruction
    have blockBound : blockIndex < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
    have row := List.all_eq_true.mp blocks blockIndex (List.mem_range.mpr blockBound)
    simp only [blockMatchesWith, found, Bool.and_eq_true] at row
    have indexBound : index < block.instructions.size := (Array.getElem?_eq_some_iff.mp foundInstruction).1
    have cell := List.all_eq_true.mp row.1.2 index (List.mem_range.mpr indexBound)
    simpa [foundInstruction] using cell
  · intro blockIndex block found
    have blockBound : blockIndex < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
    have row := List.all_eq_true.mp blocks blockIndex (List.mem_range.mpr blockBound)
    simp only [blockMatchesWith, found, Bool.and_eq_true] at row
    exact row.2

structure Certified (checked : Checked) (plan : EncodingPlan) where
  output : Encode.Output
  valid : Valid checked.program plan output

/-! ## `O(n)` indexed compact validator (`checkWithIndexed`) -/

private def positionsArr (sizes : List Nat) : Array Nat :=
  (sizes.scanl (· + ·) 0).toArray

private theorem positionsArr_size (sizes : List Nat) : (positionsArr sizes).size = sizes.length + 1 := by
  simp [positionsArr]

private theorem positionsArr_at (sizes : List Nat) {index : Nat} (bound : index ≤ sizes.length) :
    (positionsArr sizes)[index]? = some (prefixSize sizes index) := by
  simp [positionsArr, List.getElem?_scanl, bound, prefixSize, List.sum_eq_foldl_nat]

structure CompactBlockIndex where
  positions : Array Nat
  bodyBytes : Nat
  slotBytes : Nat
  deriving Inhabited

def indexBlockWith (enc : BlockEnc) (block : Block) : CompactBlockIndex :=
  let positions := positionsArr (instructionSizes block)
  let bodyBytes := positions[block.instructions.size]?.getD 0
  ⟨positions, bodyBytes, enc.padBefore + (bodyBytes + terminatorSizeWith enc block.terminator)⟩

theorem indexBlockWith_position (enc : BlockEnc) (block : Block) {index : Nat}
    (bound : index ≤ block.instructions.size) :
    (indexBlockWith enc block).positions[index]? = some (instructionOffset block index) :=
  positionsArr_at _ (by simpa [instructionSizes] using bound)

theorem indexBlockWith_body (enc : BlockEnc) (block : Block) :
    (indexBlockWith enc block).bodyBytes = instructionOffset block block.instructions.size := by
  have found := indexBlockWith_position enc block (Nat.le_refl block.instructions.size)
  simpa [indexBlockWith] using congrArg (fun v => v.getD 0) found

theorem indexBlockWith_slot (enc : BlockEnc) (block : Block) :
    (indexBlockWith enc block).slotBytes = blockSlotSizeWith enc block := by
  change enc.padBefore + ((indexBlockWith enc block).bodyBytes + terminatorSizeWith enc block.terminator) = _
  rw [indexBlockWith_body, instructionOffset_end]
  rfl

structure CompactIndex where
  blocks : Array CompactBlockIndex
  slots : Array Nat
  starts : Array Nat
  textBytes : Nat

def buildCompactIndex (program : Program) (plan : EncodingPlan) : CompactIndex :=
  let indexed := (program.blocks.toList.zipIdx.map fun (block, i) => indexBlockWith (plan.at i) block).toArray
  let pos := positionsArr (indexed.toList.map (·.slotBytes))
  let slots := pos.pop
  let starts := (List.range program.blocks.size).toArray.map fun i =>
    slots[i]?.getD 0 + (plan.at i).padBefore
  ⟨indexed, slots, starts, pos[indexed.size]?.getD 0⟩

private theorem indexed_slotSizes (program : Program) (plan : EncodingPlan) :
    ((program.blocks.toList.zipIdx.map fun (block, i) => indexBlockWith (plan.at i) block).map (·.slotBytes)) =
      slotSizesWith program plan := by
  simp [List.map_map, Function.comp_def, indexBlockWith_slot, slotSizesWith]

theorem buildCompactIndex_slot (program : Program) (plan : EncodingPlan) {index : Nat}
    (bound : index < program.blocks.size) :
    (buildCompactIndex program plan).slots[index]? = some (slotOffsetWith program plan index) := by
  have small : index ≤ (slotSizesWith program plan).length := by
    simpa [slotSizesWith_length] using Nat.le_of_lt bound
  simp only [buildCompactIndex, indexed_slotSizes, Array.getElem?_pop,
    positionsArr_size, slotSizesWith_length, Nat.add_sub_cancel, bound, ↓reduceIte]
  exact positionsArr_at _ small

theorem buildCompactIndex_start (program : Program) (plan : EncodingPlan) {index : Nat}
    (bound : index < program.blocks.size) :
    (buildCompactIndex program plan).starts[index]? = some (blockStartWith program plan index) := by
  have hslot := buildCompactIndex_slot program plan bound
  simp only [buildCompactIndex, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range bound,
    Option.map_some]
  simp only [buildCompactIndex] at hslot
  rw [hslot]
  rfl

theorem buildCompactIndex_starts (program : Program) (plan : EncodingPlan) :
    (buildCompactIndex program plan).starts = blockOffsetsWith program plan := by
  apply Array.ext_getElem?
  intro index
  by_cases bound : index < program.blocks.size
  · rw [buildCompactIndex_start program plan bound]
    simp [blockOffsetsWith, bound]
  · have hsize : (buildCompactIndex program plan).starts.size = program.blocks.size := by
      simp [buildCompactIndex]
    rw [Array.getElem?_eq_none (by omega)]
    simp [blockOffsetsWith, bound]

theorem buildCompactIndex_text (program : Program) (plan : EncodingPlan) :
    (buildCompactIndex program plan).textBytes = textSizeWith program plan := by
  have bound : program.blocks.size ≤ (slotSizesWith program plan).length := by simp [slotSizesWith_length]
  have found := positionsArr_at (slotSizesWith program plan) bound
  simp only [buildCompactIndex, indexed_slotSizes, List.size_toArray,
    List.length_map, List.length_zipIdx, Array.length_toList]
  rw [found]
  exact slotOffsetWith_end program plan

private theorem buildCompactIndex_block {program : Program} {plan : EncodingPlan} {index : Nat} {block : Block}
    (found : program.blocks[index]? = some block) :
    (buildCompactIndex program plan).blocks[index]? = some (indexBlockWith (plan.at index) block) := by
  have hlt : index < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
  have heq : program.blocks[index] = block := (Array.getElem?_eq_some_iff.mp found).2
  simp [buildCompactIndex, hlt, heq]

private def decodesFast (text : ByteArray) (offset : Nat) (operation : Decode.Operation) (length : Nat) : Bool :=
  Decode.decodeWindowAt text offset == some ⟨operation, length⟩

private def targets32Indexed (program : Program) (idx : CompactIndex) (text : ByteArray) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) : Bool :=
  let targetOffset := idx.starts[target.toNat]?.getD 0
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned32 ((targetOffset : Int) - (offset + length)) &&
    decodesFast text offset (operation (displacement (offset + length) targetOffset)) length

private def targets8Indexed (program : Program) (idx : CompactIndex) (text : ByteArray) (offset : Nat)
    (operation : UInt8 → Decode.Operation) (target : BlockId) : Bool :=
  let targetOffset := idx.starts[target.toNat]?.getD 0
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned8 ((targetOffset : Int) - (offset + 2)) &&
    decodesFast text offset (operation (displacement8 (offset + 2) targetOffset)) 2

private def fallsIndexed (program : Program) (idx : CompactIndex) (offset : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) && idx.slots[target.toNat]?.getD 0 == offset

private def nopPadMatchesFast (text : ByteArray) (offset pad : Nat) : Bool :=
  decide (pad ≠ 1) && nopLengthsMatch decodesFast text offset (nopLengths pad)

private def instructionIndexedWith (program : Program) (idx : CompactIndex) (text : ByteArray)
    (externals : ExternalTargets) (offset : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => targets32Indexed program idx text offset .call 5 target
  | .callRuntime intrinsic =>
      match externals intrinsic with
      | none => decodesFast text offset (.call 0) 5
      | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
          decodesFast text offset (.call (externalDisplacement (offset + 5) target)) 5
  | .fused producer pargs consumer cargs =>
      let size := (Encode.encodeOp producer pargs).size
      decodesFast text offset (.op producer pargs) size &&
        decodesFast text (offset + size) (.op consumer cargs) (Encode.encodeOp consumer cargs).size
  | .chain first rest => rowsMatch decodesFast text offset (first :: rest)
  | _ => decodesFast text offset (Encode.instructionOperation instruction) (instructionSize instruction)

private def terminatorIndexedWith (program : Program) (idx : CompactIndex) (enc : BlockEnc)
    (text : ByteArray) (offset : Nat) : Terminator → Bool
  | .jump target =>
      if enc.jmpFall then fallsIndexed program idx offset target
      else if enc.jmpShort then targets8Indexed program idx text offset .jump8 target
      else targets32Indexed program idx text offset .jump 5 target
  | .tailCall target =>
      if enc.jmpShort then targets8Indexed program idx text offset .jump8 target
      else targets32Indexed program idx text offset .jump 5 target
  | .ret => decodesFast text offset .ret 1
  | .externBlob k => bytesMatchList text offset k.bytesList
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeOp producer args).size
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8Indexed program idx text (offset + size) (.branch8 condition) yes
        else targets32Indexed program idx text (offset + size) (.branch condition) 6 yes
      let jmpOk := if enc.jmpShort then targets8Indexed program idx text (offset + size + jccLen) .jump8 no
        else targets32Indexed program idx text (offset + size + jccLen) .jump 5 no
      decodesFast text offset (.op producer args) size && jccOk && jmpOk
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeOp producer args).size
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8Indexed program idx text (offset + size) (.branch8 condition) yes
        else targets32Indexed program idx text (offset + size) (.branch condition) 6 yes
      decodesFast text offset (.op producer args) size && jccOk && fallsIndexed program idx (offset + size + jccLen) no

private def relocationsIndexedWith (program : Program) (idx : CompactIndex) : Array Encode.Relocation :=
  ((program.blocks.toList.zipIdx).flatMap fun (block, blockIndex) =>
    let start := idx.starts[blockIndex]?.getD 0
    let positions := (idx.blocks[blockIndex]?.getD default).positions
    block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
      match instruction with
      | .callRuntime intrinsic => some {
          offset := start + positions[instructionIndex]?.getD 0 + 1
          symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
      | _ => none).toArray

private def blockIndexedWith (program : Program) (plan : EncodingPlan) (idx : CompactIndex)
    (output : Encode.Output) (externals : ExternalTargets) (blockIndex : Nat) : Bool :=
  match program.blocks[blockIndex]? with
  | none => false
  | some block =>
      let enc := plan.at blockIndex
      let slot := idx.slots[blockIndex]?.getD 0
      let start := idx.starts[blockIndex]?.getD 0
      let indexedBlock := idx.blocks[blockIndex]?.getD default
      nopPadMatchesFast output.text slot enc.padBefore &&
        (!enc.jmpFall || !block.instructions.isEmpty) &&
        (List.range block.instructions.size).all (fun index =>
          match block.instructions[index]? with
          | none => false
          | some instruction => instructionIndexedWith program idx output.text externals
              (start + indexedBlock.positions[index]?.getD 0) instruction) &&
        terminatorIndexedWith program idx enc output.text (start + indexedBlock.bodyBytes) block.terminator

/-- `O(n)` compact stream validation using cached arrays and bounded BST decoding. -/
def checkWithIndexed (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) : Bool :=
  let idx := buildCompactIndex program plan
  decide (idx.textBytes < UInt64.size) &&
    output.text.size == idx.textBytes &&
    output.blockOffsets == idx.starts &&
    output.relocations == relocationsIndexedWith program idx &&
    (List.range program.blocks.size).all (blockIndexedWith program plan idx output externals)

private theorem decodesFast_eq (text : ByteArray) (offset : Nat) (operation : Decode.Operation) (length : Nat) :
    decodesFast text offset operation length = decodes text offset operation length := by
  simp only [decodesFast, decodes, Decode.decodeWindowAt_eq]

private theorem nopLengthsMatch_congr {d1 d2 : ByteArray → Nat → Decode.Operation → Nat → Bool}
    (h : ∀ t o op l, d1 t o op l = d2 t o op l) (text : ByteArray) (offset : Nat) (lens : List Nat) :
    nopLengthsMatch d1 text offset lens = nopLengthsMatch d2 text offset lens := by
  induction lens generalizing offset with
  | nil => rfl
  | cons len rest ih =>
    simp only [nopLengthsMatch, h, ih]

private theorem nopLengthsMatch_fast (text : ByteArray) (offset : Nat) (lens : List Nat) :
    nopLengthsMatch decodesFast text offset lens = nopLengthsMatch decodes text offset lens :=
  nopLengthsMatch_congr decodesFast_eq text offset lens

private theorem nopPadMatchesFast_eq :
    nopPadMatchesFast text offset pad = nopPadMatches text offset pad := by
  simp [nopPadMatchesFast, nopPadMatches, nopLengthsMatch_fast]

private theorem targets32Indexed_eq :
    targets32Indexed program (buildCompactIndex program plan) text offset operation length target =
      targets32 program plan text offset operation length target := by
  by_cases bound : target.toNat < program.blocks.size
  · simp [targets32Indexed, targets32, buildCompactIndex_start program plan bound, decodesFast_eq]
  · simp [targets32Indexed, targets32, bound]

private theorem targets8Indexed_eq :
    targets8Indexed program (buildCompactIndex program plan) text offset operation target =
      targets8 program plan text offset operation target := by
  by_cases bound : target.toNat < program.blocks.size
  · simp [targets8Indexed, targets8, buildCompactIndex_start program plan bound, decodesFast_eq]
  · simp [targets8Indexed, targets8, bound]

private theorem fallsIndexed_eq :
    fallsIndexed program (buildCompactIndex program plan) offset target =
      fallsWith program plan offset target := by
  by_cases bound : target.toNat < program.blocks.size
  · simp [fallsIndexed, fallsWith, buildCompactIndex_slot program plan bound]
  · simp [fallsIndexed, fallsWith, bound]

private theorem rowsMatch_fast (text : ByteArray) (offset : Nat) (parts : List (Op × List Arg)) :
    rowsMatch decodesFast text offset parts = rowsMatch decodes text offset parts :=
  rowsMatch_congr decodesFast_eq text offset parts

private theorem instructionIndexedWith_eq :
    instructionIndexedWith program (buildCompactIndex program plan) text externals offset instruction =
      instructionMatchesWith program plan text externals offset instruction := by
  cases instruction <;>
    simp [instructionIndexedWith, instructionMatchesWith, targets32Indexed_eq, decodesFast_eq, rowsMatch_fast] <;> rfl

private theorem terminatorIndexedWith_eq :
    terminatorIndexedWith program (buildCompactIndex program plan) enc text offset terminator =
      terminatorMatchesWith program plan enc text offset terminator := by
  cases terminator with
  | jump _ =>
      cases enc.jmpFall <;> cases enc.jmpShort <;>
        simp [terminatorIndexedWith, terminatorMatchesWith, fallsIndexed_eq, targets8Indexed_eq, targets32Indexed_eq]
  | tailCall _ =>
      cases enc.jmpShort <;> simp [terminatorIndexedWith, terminatorMatchesWith, targets8Indexed_eq, targets32Indexed_eq]
  | ret => simp [terminatorIndexedWith, terminatorMatchesWith, decodesFast_eq]
  | externBlob _ => rfl
  | branch _ _ _ _ _ reach =>
      cases reach <;> cases enc.jccShort <;> cases enc.jmpShort <;>
        simp [terminatorIndexedWith, terminatorMatchesWith, targets8Indexed_eq, targets32Indexed_eq,
          decodesFast_eq, fallsIndexed_eq]

private theorem filterMap_congr {items : List α} {left right : α → Option β}
    (same : ∀ item ∈ items, left item = right item) : items.filterMap left = items.filterMap right := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.filterMap_cons, same head (by simp)]
    rw [ih (fun item member => same item (by simp [member]))]

private theorem all_congr {items : List α} {left right : α → Bool}
    (same : ∀ item ∈ items, left item = right item) : items.all left = items.all right := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.all_cons, same head (by simp)]
    rw [ih (fun item member => same item (by simp [member]))]

private theorem compactBlock_position {program : Program} {plan : EncodingPlan} {block : Block}
    {blockIndex index : Nat} (found : program.blocks[blockIndex]? = some block)
    (bound : index ≤ block.instructions.size) :
    ((buildCompactIndex program plan).blocks[blockIndex]?.getD default).positions[index]? =
      some (instructionOffset block index) := by
  rw [buildCompactIndex_block found]
  exact indexBlockWith_position (plan.at blockIndex) block bound

private theorem relocationsIndexedWith_eq :
    relocationsIndexedWith program (buildCompactIndex program plan) = expectedRelocationsWith program plan := by
  unfold relocationsIndexedWith expectedRelocationsWith
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro pair member
  rcases pair with ⟨block, blockIndex⟩
  have found : program.blocks[blockIndex]? = some block := by
    simpa only [Array.getElem?_toList] using List.mk_mem_zipIdx_iff_getElem?.mp member
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  simp only [buildCompactIndex_start program plan bound, Option.getD_some]
  apply filterMap_congr
  intro item member
  rcases item with ⟨instruction, instructionIndex⟩
  have instructionAt : block.instructions[instructionIndex]? = some instruction := by
    simpa only [Array.getElem?_toList] using List.mk_mem_zipIdx_iff_getElem?.mp member
  have inner := (Array.getElem?_eq_some_iff.mp instructionAt).1
  have position := compactBlock_position (plan := plan) found (Nat.le_of_lt inner)
  cases instruction <;> simp [position]

set_option maxHeartbeats 400000 in
private theorem blockIndexedWith_eq :
    blockIndexedWith program plan (buildCompactIndex program plan) output externals blockIndex =
      blockMatchesWith program plan output externals blockIndex := by
  unfold blockIndexedWith blockMatchesWith
  cases found : program.blocks[blockIndex]? with
  | none => rfl
  | some block =>
    have bound := (Array.getElem?_eq_some_iff.mp found).1
    have body : ((buildCompactIndex program plan).blocks[blockIndex]?.getD default).bodyBytes =
        instructionOffset block block.instructions.size := by
      rw [buildCompactIndex_block found]
      exact indexBlockWith_body (plan.at blockIndex) block
    simp only [buildCompactIndex_slot program plan bound, buildCompactIndex_start program plan bound,
      Option.getD_some, body, nopPadMatchesFast_eq, terminatorIndexedWith_eq]
    congr 1
    congr 1
    apply all_congr
    intro index member
    have small : index < block.instructions.size := List.mem_range.mp member
    rw [compactBlock_position (plan := plan) found (Nat.le_of_lt small)]
    cases block.instructions[index]? <;> simp [instructionIndexedWith_eq]

theorem checkWithIndexed_eq (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) :
    checkWithIndexed program plan output externals = checkWith program plan output externals := by
  have blocks : blockIndexedWith program plan (buildCompactIndex program plan) output externals =
      blockMatchesWith program plan output externals :=
    funext fun _ => blockIndexedWith_eq
  simp only [checkWithIndexed, buildCompactIndex_text, buildCompactIndex_starts,
    relocationsIndexedWith_eq, blocks, checkWith]

theorem checkWithIndexed_sound {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (accepted : checkWithIndexed program plan output externals = true) :
    Valid program plan output externals :=
  checkWith_sound ((checkWithIndexed_eq program plan output externals).symm.trans accepted)

/-! ## `O(n log n)` kernel-reducible compact validator (`checkWithK`) -/

/-- `O(n log n)` compact stream validator using `Stream.OffsetTree` for
balanced binary tree lookup of block slot and entry offsets and `Decode.oneFast`
for balanced BST opcode decoding. -/
def checkWithK (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) : Bool :=
  let idx := buildCompactIndex program plan
  let slotTree := OffsetTree.ofList idx.slots.toList
  let startTree := OffsetTree.ofList idx.starts.toList
  let dec := decodesFast
  let t32 (offset : Nat) (op : Imm32 → Decode.Operation) (len : Nat) (target : BlockId) : Bool :=
    let targetOffset := (startTree.get? target.toNat).getD 0
    decide (target.toNat < program.blocks.size) &&
      Encode.fitsSigned32 ((targetOffset : Int) - (offset + len)) &&
      dec output.text offset (op (displacement (offset + len) targetOffset)) len
  let t8 (offset : Nat) (op : UInt8 → Decode.Operation) (target : BlockId) : Bool :=
    let targetOffset := (startTree.get? target.toNat).getD 0
    decide (target.toNat < program.blocks.size) &&
      Encode.fitsSigned8 ((targetOffset : Int) - (offset + 2)) &&
      dec output.text offset (op (displacement8 (offset + 2) targetOffset)) 2
  let fallK (offset : Nat) (target : BlockId) : Bool :=
    decide (target.toNat < program.blocks.size) && (slotTree.get? target.toNat).getD 0 == offset
  let instrK (offset : Nat) (instruction : Instr) : Bool :=
    match instruction with
    | .call target => t32 offset .call 5 target
    | .callRuntime intrinsic =>
        match externals intrinsic with
        | none => dec output.text offset (.call 0) 5
        | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
            dec output.text offset (.call (externalDisplacement (offset + 5) target)) 5
    | .fused producer pargs consumer cargs =>
        let size := (Encode.encodeOp producer pargs).size
        dec output.text offset (.op producer pargs) size &&
          dec output.text (offset + size) (.op consumer cargs) (Encode.encodeOp consumer cargs).size
    | .chain first rest => rowsMatch dec output.text offset (first :: rest)
    | _ => dec output.text offset (Encode.instructionOperation instruction) (instructionSize instruction)
  let termK (enc : BlockEnc) (offset : Nat) : Terminator → Bool
    | .jump target =>
        if enc.jmpFall then fallK offset target
        else if enc.jmpShort then t8 offset .jump8 target
        else t32 offset .jump 5 target
    | .tailCall target =>
        if enc.jmpShort then t8 offset .jump8 target else t32 offset .jump 5 target
    | .ret => dec output.text offset .ret 1
    | .externBlob k => bytesMatchList output.text offset k.bytesList
    | .branch producer args condition yes no .rel32 =>
        let size := (Encode.encodeOp producer args).size
        let jccLen := if enc.jccShort then 2 else 6
        let jccOk := if enc.jccShort then t8 (offset + size) (.branch8 condition) yes
          else t32 (offset + size) (.branch condition) 6 yes
        let jmpOk := if enc.jmpShort then t8 (offset + size + jccLen) .jump8 no
          else t32 (offset + size + jccLen) .jump 5 no
        dec output.text offset (.op producer args) size && jccOk && jmpOk
    | .branch producer args condition yes no .fall =>
        let size := (Encode.encodeOp producer args).size
        let jccLen := if enc.jccShort then 2 else 6
        let jccOk := if enc.jccShort then t8 (offset + size) (.branch8 condition) yes
          else t32 (offset + size) (.branch condition) 6 yes
        dec output.text offset (.op producer args) size && jccOk && fallK (offset + size + jccLen) no
  let blockK (blockIndex : Nat) : Bool :=
    match program.blocks[blockIndex]? with
    | none => false
    | some block =>
        let enc := plan.at blockIndex
        let slot := (slotTree.get? blockIndex).getD 0
        let start := (startTree.get? blockIndex).getD 0
        let indexedBlock := idx.blocks[blockIndex]?.getD default
        nopPadMatchesFast output.text slot enc.padBefore &&
          (!enc.jmpFall || !block.instructions.isEmpty) &&
          (List.range block.instructions.size).all (fun index =>
            match block.instructions[index]? with
            | none => false
            | some instruction => instrK (start + indexedBlock.positions[index]?.getD 0) instruction) &&
          termK enc (start + indexedBlock.bodyBytes) block.terminator
  decide (idx.textBytes < UInt64.size) &&
    output.text.size == idx.textBytes &&
    output.blockOffsets == idx.starts &&
    output.relocations == relocationsIndexedWith program idx &&
    (List.range program.blocks.size).all blockK

theorem checkWithK_eq (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) :
    checkWithK program plan output externals = checkWith program plan output externals := by
  rw [← checkWithIndexed_eq program plan output externals]
  unfold checkWithK checkWithIndexed
  dsimp only
  have hslotTree : ∀ i, (OffsetTree.ofList (buildCompactIndex program plan).slots.toList).get? i =
      (buildCompactIndex program plan).slots[i]? := fun i => by
    rw [OffsetTree.get?_ofList, Array.getElem?_toList]
  have hstartTree : ∀ i, (OffsetTree.ofList (buildCompactIndex program plan).starts.toList).get? i =
      (buildCompactIndex program plan).starts[i]? := fun i => by
    rw [OffsetTree.get?_ofList, Array.getElem?_toList]
  simp only [hslotTree, hstartTree]
  rfl

/-- Encode and certify a program under `plan`, returning a checked stream
certificate or failing closed. -/
def encodeWith (checked : Checked) (plan : EncodingPlan) :
    Except Stream.Error (Certified checked plan) := do
  let output ← (EncodeCompact.encodeWith checked plan).mapError Stream.Error.encoder
  if accepted : checkWithIndexed checked.program plan output = true then
    return ⟨output, checkWithIndexed_sound accepted⟩
  else throw .invalidStream

end IxCC.X86.StreamCompact
