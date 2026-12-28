import IxCC.X86.StreamLayout

/-! Fail-closed validation of complete emitted text. This checks decoded
operations, canonical positions, all internal targets, and the exact external
relocation inventory. Certificates contain these concrete facts, never a
caller-supplied execution or simulation function. -/

namespace IxCC.X86.Stream

/-- External code positions relative to the text base; negative positions
allow a linker to place a procedure before the current text segment. -/
abbrev ExternalTargets := Intrinsic → Option Int
def unresolved : ExternalTargets := fun _ => none

def displacement (next target : Nat) : Imm32 := (Int32.ofInt ((target : Int) - next)).toUInt32
def externalDisplacement (next : Nat) (target : Int) : Imm32 := (Int32.ofInt (target - next)).toUInt32

def decodes (text : ByteArray) (offset : Nat) (operation : Decode.Operation) (length : Nat) : Bool :=
  Decode.decodeAt text offset == some ⟨operation, length⟩

def targets (program : Program) (text : ByteArray) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned32 ((blockOffset program target.toNat : Int) - (offset + length)) &&
    decodes text offset (operation (displacement (offset + length) (blockOffset program target.toNat))) length

/-- A fall-through edge: the target is a block that starts where the
branch's bytes end. -/
def falls (program : Program) (offset : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) && blockOffset program target.toNat == offset

/-- The rows of a chain decode one after another from `offset`, each by `dec`. -/
def rowsMatch (dec : ByteArray → Nat → Decode.Operation → Nat → Bool) (text : ByteArray) :
    Nat → List (Op × List Arg) → Bool
  | _, [] => true
  | offset, part :: rest =>
      dec text offset (.op part.1 part.2) (Encode.encodeOp part.1 part.2).size &&
        rowsMatch dec text (offset + (Encode.encodeOp part.1 part.2).size) rest

theorem rowsMatch_congr {d1 d2 : ByteArray → Nat → Decode.Operation → Nat → Bool}
    (h : ∀ t o op l, d1 t o op l = d2 t o op l) (text : ByteArray) :
    ∀ (offset : Nat) (parts : List (Op × List Arg)), rowsMatch d1 text offset parts = rowsMatch d2 text offset parts
  | _, [] => rfl
  | offset, part :: rest => by
      simp only [rowsMatch, h, rowsMatch_congr h text (offset + (Encode.encodeOp part.1 part.2).size) rest]

def instructionMatches (program : Program) (text : ByteArray) (externals : ExternalTargets)
    (offset : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => targets program text offset .call 5 target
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

/-- Exact byte-slice match at `offset` in `text`. -/
def bytesMatchList (text : ByteArray) : Nat → List UInt8 → Bool
  | _, [] => true
  | offset, b :: bs =>
      match text.data[offset]? with
      | some a => a == b && bytesMatchList text (offset + 1) bs
      | none => false

theorem bytesMatchList_iff (text : ByteArray) :
    ∀ (offset : Nat) (bs : List UInt8),
      bytesMatchList text offset bs = true ↔
        ∀ i (hi : i < bs.length), text.data[offset + i]? = some bs[i]
  | offset, [] => by
      simp [bytesMatchList]
  | offset, b :: bs => by
      simp only [bytesMatchList]
      constructor
      · intro h i hi
        cases h0 : text.data[offset]? with
        | none => rw [h0] at h; cases h
        | some a =>
            rw [h0] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            cases i with
            | zero => simpa [h.1] using h0
            | succ j =>
                have hj : j < bs.length := by simpa using hi
                have hrec := (bytesMatchList_iff text (offset + 1) bs).mp h.2 j hj
                simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrec
      · intro h
        have h0 := h 0 (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rw [h0]
        simp only [beq_self_eq_true, Bool.true_and]
        exact (bytesMatchList_iff text (offset + 1) bs).mpr fun j hj => by
          have hj' := h (j + 1) (Nat.succ_lt_succ hj)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj'

theorem bytesMatchList_drop {text : ByteArray} {offset : Nat} {bs : List UInt8}
    (hm : bytesMatchList text offset bs = true) :
    text.data.toList.drop offset = bs ++ text.data.toList.drop (offset + bs.length) := by
  have hget := (bytesMatchList_iff text offset bs).mp hm
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  by_cases hi : i < bs.length
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Array.getElem?_toList]
    exact hget i hi
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_drop,
      show offset + bs.length + (i - bs.length) = offset + i by omega]

def terminatorMatches (program : Program) (text : ByteArray) (offset : Nat) : Terminator → Bool
  | .jump target | .tailCall target => targets program text offset .jump 5 target
  | .ret => decodes text offset .ret 1
  | .externBlob k => bytesMatchList text offset k.bytesList
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeOp producer args).size
      decodes text offset (.op producer args) size &&
        targets program text (offset + size) (.branch condition) 6 yes &&
        targets program text (offset + size + 6) .jump 5 no
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeOp producer args).size
      decodes text offset (.op producer args) size &&
        targets program text (offset + size) (.branch condition) 6 yes &&
        falls program (offset + size + 6) no

def expectedRelocations (program : Program) : Array Encode.Relocation :=
  ((program.blocks.toList.zipIdx).flatMap fun (block, blockIndex) =>
    block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
      match instruction with
      | .callRuntime intrinsic => some {
          offset := blockOffset program blockIndex + instructionOffset block instructionIndex + 1
          symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
      | _ => none).toArray

def blockMatches (program : Program) (output : Encode.Output) (externals : ExternalTargets)
    (blockIndex : Nat) : Bool :=
  match program.blocks[blockIndex]? with
  | none => false
  | some block =>
      (List.range block.instructions.size).all (fun index =>
        match block.instructions[index]? with
        | none => false
        | some instruction => instructionMatches program output.text externals
            (blockOffset program blockIndex + instructionOffset block index) instruction) &&
      terminatorMatches program output.text
        (blockOffset program blockIndex + instructionOffset block block.instructions.size) block.terminator

def check (program : Program) (output : Encode.Output) (externals : ExternalTargets := unresolved) : Bool :=
  decide (textSize program < UInt64.size) && output.text.size == textSize program &&
    output.blockOffsets == blockOffsets program && output.relocations == expectedRelocations program &&
    (List.range program.blocks.size).all (blockMatches program output externals)

structure Valid (program : Program) (output : Encode.Output) (externals : ExternalTargets := unresolved) : Prop where
  textBound : textSize program < UInt64.size
  textLength : output.text.size = textSize program
  offsets : output.blockOffsets = blockOffsets program
  relocations : output.relocations = expectedRelocations program
  instruction : ∀ blockIndex block, program.blocks[blockIndex]? = some block →
    ∀ index instruction, block.instructions[index]? = some instruction →
      instructionMatches program output.text externals
        (blockOffset program blockIndex + instructionOffset block index) instruction = true
  terminator : ∀ blockIndex block, program.blocks[blockIndex]? = some block →
    terminatorMatches program output.text
      (blockOffset program blockIndex + instructionOffset block block.instructions.size) block.terminator = true

theorem check_sound {program : Program} {output : Encode.Output} {externals : ExternalTargets}
    (accepted : check program output externals = true) : Valid program output externals := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at accepted
  obtain ⟨bound, length, offsets, relocations, blocks⟩ := accepted
  refine ⟨bound, length, offsets, relocations, ?_, ?_⟩
  · intro blockIndex block found index instruction foundInstruction
    have blockBound : blockIndex < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
    have row := List.all_eq_true.mp blocks blockIndex (List.mem_range.mpr blockBound)
    simp only [blockMatches, found, Bool.and_eq_true] at row
    have indexBound : index < block.instructions.size := (Array.getElem?_eq_some_iff.mp foundInstruction).1
    have cell := List.all_eq_true.mp row.1 index (List.mem_range.mpr indexBound)
    simpa [foundInstruction] using cell
  · intro blockIndex block found
    have blockBound : blockIndex < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
    have row := List.all_eq_true.mp blocks blockIndex (List.mem_range.mpr blockBound)
    simp only [blockMatches, found, Bool.and_eq_true] at row
    exact row.2

structure Certified (checked : Checked) where
  output : Encode.Output
  valid : Valid checked.program output

inductive Error where
  | encoder (error : Encode.Error)
  | invalidStream
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

theorem Valid.decode_linear {program : Program} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid program output externals) {blockIndex index : Nat} {block : Block} {instruction : Instr}
    (found : program.blocks[blockIndex]? = some block) (foundInstruction : block.instructions[index]? = some instruction)
    (linear : Encode.linearInstruction instruction = true) :
    Decode.decodeAt output.text (blockOffset program blockIndex + instructionOffset block index) =
      some ⟨Encode.instructionOperation instruction, instructionSize instruction⟩ := by
  have accepted := valid.instruction blockIndex block found index instruction foundInstruction
  cases instruction <;> simp_all [instructionMatches, Encode.linearInstruction, decodes, beq_iff_eq]

end IxCC.X86.Stream
