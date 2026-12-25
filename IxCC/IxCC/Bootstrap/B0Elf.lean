import IxCC.Bootstrap.ByteCarrier
import IxCC.X86.Encode
import IxCC.X86.Exe.Write
import IxCC.X86.Exe.Read

/-!
# Rung-0 Peano-Free Static ELF64 Emitter (`B₀`)

`B0Elf` is a 100% `Nat`-free, `BitVec`-free, `List.set`-free, two-pass
`MicroAsm → Static ELF64` assembler and linker over `ByteCarrier` (`Nib`,
`SByte`, `Word32`, `DList`, `Trie8`).

* **Pass 1 (`measurePass`):** Computes each label's exact `.text` byte offset
  (`Word32`) via `instrLen : MicroInstr → Nib` (never double-encoding bytes!)
  and stores `(lbl : SByte, off : Word32)` in an exact depth-8 binary radix
  trie (`Trie8`).
* **Pass 2 (`emitPass`):** Walks the `MicroAsm` list once, resolves every
  `jmp`/`jcc`/`call` displacement inline via `Word32.sub targetPc nextPc`
  (8 ι-steps lookup + 24 ι-steps subtract, zero `List.set` quadratic patching),
  and emits bytes through `DList` ($O(1)$ per append).
* **Static ELF64 Framing (`emitStaticElf` / `emitStaticElfChecked`):**
  Emits a 64-byte `ET_EXEC` `EM_X86_64` header + 3 program headers (`232 B`
  total, `e_entry = 0x4000E8`):
  1. `PT_LOAD` (`PF_R|PF_X = 5`) at `0x400000` (`filesz = memsz = 232 + textSize`)
  2. `PT_LOAD` (`PF_R|PF_W = 6`) at `0x600000` (`filesz = 0`, `memsz = 4 MiB` zeroed BSS)
  3. `PT_GNU_STACK` (`PF_R|PF_W = 6`, non-executable stack).
  Strictly `PT_INTERP = 0`, `PT_DYNAMIC = 0`, zero libc, W^X compliant.

All computational definitions in `B0Elf` depend **exclusively** on
`IxCC.Bootstrap.ByteCarrier` (zero `IxCC.X86.*` constants in the Rung-0 `rfl`
reduction closure, strictly `∅` axioms). The bridge theorems at the bottom
prove byte-exact agreement with `IxCC.X86.Encode.encodeList`,
`IxCC.X86.Exe.headerBytesFor`, `IxCC.X86.Exe.programHeaderBytes`, and
`IxCC.X86.Exe.Read.parse`.
-/

namespace IxCC.Bootstrap.B0Elf

open IxCC.Bootstrap

/-! ## `MicroAsm` Target Syntax (100% Proof-Free Inductives) -/

/-- The sixteen 64-bit general-purpose x86-64 registers. -/
inductive Reg4 where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, Inhabited

/-- SIB index register (excludes `rsp`, matching x86-64 hardware & `IxCC.X86.IndexReg`). -/
inductive IdxReg where
  | rax | rcx | rdx | rbx | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, Inhabited

/-- Two-operand 64-bit ALU & compare mnemonics. -/
inductive AluKind where
  | add | or | and | sub | xor | cmp
  deriving DecidableEq, Repr, Inhabited

/-- 64-bit shift / rotate mnemonics. -/
inductive ShiftKind where
  | shl | shr | sar | ror
  deriving DecidableEq, Repr, Inhabited

/-- Conditional branch predicates (`0F 80+cc`). -/
inductive Cond4 where
  | e | ne | b | be | a | ae | l | le | g | ge
  deriving DecidableEq, Repr, Inhabited

/-- Closed `MicroAsm` instruction vocabulary for Rung-0 emission (`B₀`). -/
inductive MicroInstr where
  | label (id : SByte)
  | jmp (target : SByte)
  | jcc (cc : Cond4) (target : SByte)
  | call (target : SByte)
  | ret
  | movRR (dst src : Reg4)
  | movImm32 (dst : Reg4) (imm : Word32)
  | movImm64 (dst : Reg4) (imm : Word64)
  | push (r : Reg4)
  | pop (r : Reg4)
  | load64 (dst base : Reg4) (disp : SByte)
  | store64 (base src : Reg4) (disp : SByte)
  | load32 (dst base : Reg4) (disp : SByte)
  | store32 (base src : Reg4) (disp : SByte)
  | load16u (dst base : Reg4) (disp : SByte)
  | load8u (dst base : Reg4) (disp : SByte)
  | store8 (base src : Reg4) (disp : SByte)
  | load32Idx4 (dst base : Reg4) (idx : IdxReg)
  | store32Idx4 (base : Reg4) (idx : IdxReg) (src : Reg4)
  | load8Idx1 (dst base : Reg4) (idx : IdxReg)
  | store8Idx1 (base : Reg4) (idx : IdxReg) (src : Reg4)
  | aluRR (op : AluKind) (dst src : Reg4)
  | aluImm8 (op : AluKind) (dst : Reg4) (imm : SByte)
  | aluImm32 (op : AluKind) (dst : Reg4) (imm : Word32)
  | testRR (a b : Reg4)
  | imulRR (dst src : Reg4)
  | shiftImm8 (op : ShiftKind) (dst : Reg4) (imm : SByte)
  | shiftCl (op : ShiftKind) (dst : Reg4)
  | negR (dst : Reg4)
  | syscall
  | ud2
  deriving DecidableEq, Repr, Inhabited

abbrev MicroProgram := List MicroInstr

/-! ## Explicit Zero-Wildcard Register & Opcode Tables -/

namespace Reg4

def hi : Reg4 → Bit
  | .rax => .o | .rcx => .o | .rdx => .o | .rbx => .o
  | .rsp => .o | .rbp => .o | .rsi => .o | .rdi => .o
  | .r8  => .i | .r9  => .i | .r10 => .i | .r11 => .i
  | .r12 => .i | .r13 => .i | .r14 => .i | .r15 => .i

def lo : Reg4 → Oct
  | .rax => .o0 | .rcx => .o1 | .rdx => .o2 | .rbx => .o3
  | .rsp => .o4 | .rbp => .o5 | .rsi => .o6 | .rdi => .o7
  | .r8  => .o0 | .r9  => .o1 | .r10 => .o2 | .r11 => .o3
  | .r12 => .o4 | .r13 => .o5 | .r14 => .o6 | .r15 => .o7

def isRspR12 : Reg4 → Bool
  | .rax => false | .rcx => false | .rdx => false | .rbx => false
  | .rsp => true  | .rbp => false | .rsi => false | .rdi => false
  | .r8  => false | .r9  => false | .r10 => false | .r11 => false
  | .r12 => true  | .r13 => false | .r14 => false | .r15 => false

def isRbpR13 : Reg4 → Bool
  | .rax => false | .rcx => false | .rdx => false | .rbx => false
  | .rsp => false | .rbp => true  | .rsi => false | .rdi => false
  | .r8  => false | .r9  => false | .r10 => false | .r11 => false
  | .r12 => false | .r13 => true  | .r14 => false | .r15 => false

/-- True for `rsp`, `rbp`, `rsi`, `rdi` (byte-register REX force to select SPL..DIL). -/
def isHighByte : Reg4 → Bool
  | .rax => false | .rcx => false | .rdx => false | .rbx => false
  | .rsp => true  | .rbp => true  | .rsi => true  | .rdi => true
  | .r8  => false | .r9  => false | .r10 => false | .r11 => false
  | .r12 => false | .r13 => false | .r14 => false | .r15 => false

end Reg4

namespace IdxReg

def hi : IdxReg → Bit
  | .rax => .o | .rcx => .o | .rdx => .o | .rbx => .o
  | .rbp => .o | .rsi => .o | .rdi => .o
  | .r8  => .i | .r9  => .i | .r10 => .i | .r11 => .i
  | .r12 => .i | .r13 => .i | .r14 => .i | .r15 => .i

def lo : IdxReg → Oct
  | .rax => .o0 | .rcx => .o1 | .rdx => .o2 | .rbx => .o3
  | .rbp => .o5 | .rsi => .o6 | .rdi => .o7
  | .r8  => .o0 | .r9  => .o1 | .r10 => .o2 | .r11 => .o3
  | .r12 => .o4 | .r13 => .o5 | .r14 => .o6 | .r15 => .o7

end IdxReg

namespace AluKind

def opMR : AluKind → SByte
  | .add => ⟨.x0, .x1⟩
  | .or  => ⟨.x0, .x9⟩
  | .and => ⟨.x2, .x1⟩
  | .sub => ⟨.x2, .x9⟩
  | .xor => ⟨.x3, .x1⟩
  | .cmp => ⟨.x3, .x9⟩

def digit : AluKind → Oct
  | .add => .o0
  | .or  => .o1
  | .and => .o4
  | .sub => .o5
  | .xor => .o6
  | .cmp => .o7

end AluKind

namespace ShiftKind

def digit : ShiftKind → Oct
  | .ror => .o1
  | .shl => .o4
  | .shr => .o5
  | .sar => .o7

end ShiftKind

namespace Cond4

def jccOp2 : Cond4 → SByte
  | .e  => ⟨.x8, .x4⟩
  | .ne => ⟨.x8, .x5⟩
  | .b  => ⟨.x8, .x2⟩
  | .be => ⟨.x8, .x6⟩
  | .a  => ⟨.x8, .x7⟩
  | .ae => ⟨.x8, .x3⟩
  | .l  => ⟨.x8, .xC⟩
  | .le => ⟨.x8, .xE⟩
  | .g  => ⟨.x8, .xF⟩
  | .ge => ⟨.x8, .xD⟩

end Cond4

/-! ## Exact Per-Instruction Byte Lengths & Encoding (Zero `Nat`, Zero `List.set`) -/

private def needRex2 (r b : Bit) : Bool :=
  match r, b with
  | .o, .o => false
  | .o, .i => true
  | .i, .o => true
  | .i, .i => true

private def needRex3 (r x b : Bit) : Bool :=
  match r, x, b with
  | .o, .o, .o => false
  | .o, .o, .i => true
  | .o, .i, .o => true
  | .o, .i, .i => true
  | .i, .o, .o => true
  | .i, .o, .i => true
  | .i, .i, .o => true
  | .i, .i, .i => true

private def needRexByte (r b : Bit) (force : Bool) : Bool :=
  match force with
  | true => true
  | false => needRex2 r b

/-- Whether `[base + disp]` uses `mode = 0` (no disp8 byte). -/
private def memIsMode0 (base : Reg4) (disp : SByte) : Bool :=
  match disp.isZero, base.isRbpR13 with
  | true, false => true
  | true, true => false
  | false, false => false
  | false, true => false

private def memTailLen (base : Reg4) (disp : SByte) : Nib :=
  match memIsMode0 base disp, base.isRspR12 with
  | true, false => .x1   -- ModRM
  | true, true => .x2    -- ModRM + SIB
  | false, false => .x2  -- ModRM + disp8
  | false, true => .x3   -- ModRM + SIB + disp8

private def idxTailLen (base : Reg4) : Nib :=
  match base.isRbpR13 with
  | false => .x2 -- ModRM + SIB
  | true => .x3  -- ModRM + SIB + disp8(0)

private def addBoolNib (b : Bool) (n : Nib) : Nib :=
  match b with
  | false => n
  | true => (n.incCarry).1

private def addBaseNib (base : Nib) (extra : Nib) : Nib :=
  (Nib.addCarry base extra .o).1

/-- Exact byte length (`0..10`) of one `MicroInstr`, computed structurally in 1–3 ι-steps. -/
def instrLen : MicroInstr → Nib
  | .label _ => .x0
  | .jmp _ => .x5
  | .jcc _ _ => .x6
  | .call _ => .x5
  | .ret => .x1
  | .movRR _ _ => .x3
  | .movImm32 dst _ =>
    match dst.hi with
    | .o => .x5
    | .i => .x6
  | .movImm64 _ _ => .xA
  | .push r =>
    match r.hi with
    | .o => .x1
    | .i => .x2
  | .pop r =>
    match r.hi with
    | .o => .x1
    | .i => .x2
  | .load64 _ base disp => addBaseNib .x2 (memTailLen base disp)
  | .store64 base _ disp => addBaseNib .x2 (memTailLen base disp)
  | .load32 dst base disp =>
    addBoolNib (needRex2 dst.hi base.hi) (addBaseNib .x1 (memTailLen base disp))
  | .store32 base src disp =>
    addBoolNib (needRex2 src.hi base.hi) (addBaseNib .x1 (memTailLen base disp))
  | .load16u dst base disp =>
    addBoolNib (needRex2 dst.hi base.hi) (addBaseNib .x2 (memTailLen base disp))
  | .load8u dst base disp =>
    addBoolNib (needRex2 dst.hi base.hi) (addBaseNib .x2 (memTailLen base disp))
  | .store8 base src disp =>
    addBoolNib (needRexByte src.hi base.hi src.isHighByte) (addBaseNib .x1 (memTailLen base disp))
  | .load32Idx4 dst base idx =>
    addBoolNib (needRex3 dst.hi idx.hi base.hi) (addBaseNib .x1 (idxTailLen base))
  | .store32Idx4 base idx src =>
    addBoolNib (needRex3 src.hi idx.hi base.hi) (addBaseNib .x1 (idxTailLen base))
  | .load8Idx1 dst base idx =>
    addBoolNib (needRex3 dst.hi idx.hi base.hi) (addBaseNib .x2 (idxTailLen base))
  | .store8Idx1 base idx src =>
    addBoolNib (needRex3 src.hi idx.hi base.hi || src.isHighByte) (addBaseNib .x1 (idxTailLen base))
  | .aluRR _ _ _ => .x3
  | .aluImm8 _ _ _ => .x4
  | .aluImm32 _ _ _ => .x7
  | .testRR _ _ => .x3
  | .imulRR _ _ => .x4
  | .shiftImm8 _ _ _ => .x4
  | .shiftCl _ _ => .x3
  | .negR _ => .x3
  | .syscall => .x2
  | .ud2 => .x2

private def emitMemTail (reg : Oct) (base : Reg4) (disp : SByte) : DList :=
  match memIsMode0 base disp, base.isRspR12 with
  | true, false => DList.push (SByte.modRM .p0 reg base.lo)
  | true, true => DList.push2 (SByte.modRM .p0 reg .o4) ⟨.x2, .x4⟩
  | false, false => DList.push2 (SByte.modRM .p1 reg base.lo) disp
  | false, true => DList.push3 (SByte.modRM .p1 reg .o4) ⟨.x2, .x4⟩ disp

private def emitIdxTail (reg : Oct) (base : Reg4) (idx : IdxReg) (scale : Pair2) : DList :=
  match base.isRbpR13 with
  | false => DList.push2 (SByte.modRM .p0 reg .o4) (SByte.modRM scale idx.lo base.lo)
  | true => DList.push3 (SByte.modRM .p1 reg .o4) (SByte.modRM scale idx.lo base.lo) SByte.zero

private def emitOptRex (need : Bool) (r x b : Bit) (rest : DList) : DList :=
  match need with
  | false => rest
  | true => DList.append (DList.push (SByte.rex .o r x b)) rest

/-- Encode one `MicroInstr` at `.text` byte offset `pc` using precomputed `labels` trie.
Returns `(nextPc, emittedBytes)` or `none` if a branch/call target label is undefined. -/
def encodeInstrChecked (labels : Trie Word32) (pc : Word32) (ins : MicroInstr) :
    Option (Word32 × DList) :=
  match ins with
  | .label _ => some (pc, DList.empty)
  | .jmp target =>
    let nextPc := Word32.addNib pc .x5
    match Trie8.lookup labels target with
    | none => none
    | some tgtPc =>
      let rel := Word32.sub tgtPc nextPc
      some (nextPc, DList.append (DList.push ⟨.xE, .x9⟩) (DList.pushW32 rel))
  | .jcc cc target =>
    let nextPc := Word32.addNib pc .x6
    match Trie8.lookup labels target with
    | none => none
    | some tgtPc =>
      let rel := Word32.sub tgtPc nextPc
      some (nextPc, DList.append (DList.push2 ⟨.x0, .xF⟩ cc.jccOp2) (DList.pushW32 rel))
  | .call target =>
    let nextPc := Word32.addNib pc .x5
    match Trie8.lookup labels target with
    | none => none
    | some tgtPc =>
      let rel := Word32.sub tgtPc nextPc
      some (nextPc, DList.append (DList.push ⟨.xE, .x8⟩) (DList.pushW32 rel))
  | .ret =>
    some (Word32.addNib pc .x1, DList.push ⟨.xC, .x3⟩)
  | .movRR dst src =>
    some (Word32.addNib pc .x3,
      DList.push3 (SByte.rex .i src.hi .o dst.hi) ⟨.x8, .x9⟩ (SByte.modRM .p3 src.lo dst.lo))
  | .movImm32 dst imm =>
    let body := DList.append (DList.push (SByte.ofHiOctHi8 .xB dst.lo)) (DList.pushW32 imm)
    match dst.hi with
    | .o => some (Word32.addNib pc .x5, body)
    | .i => some (Word32.addNib pc .x6, DList.append (DList.push (SByte.rex .o .o .o .i)) body)
  | .movImm64 dst imm =>
    some (Word32.addNib pc .xA,
      DList.append (DList.push2 (SByte.rex .i .o .o dst.hi) (SByte.ofHiOctHi8 .xB dst.lo))
        (DList.pushW64 imm))
  | .push r =>
    let op := SByte.ofHiOctLo .x5 r.lo
    match r.hi with
    | .o => some (Word32.addNib pc .x1, DList.push op)
    | .i => some (Word32.addNib pc .x2, DList.push2 (SByte.rex .o .o .o .i) op)
  | .pop r =>
    let op := SByte.ofHiOctHi8 .x5 r.lo
    match r.hi with
    | .o => some (Word32.addNib pc .x1, DList.push op)
    | .i => some (Word32.addNib pc .x2, DList.push2 (SByte.rex .o .o .o .i) op)
  | .load64 dst base disp =>
    some (Word32.addNib pc (addBaseNib .x2 (memTailLen base disp)),
      DList.append (DList.push2 (SByte.rex .i dst.hi .o base.hi) ⟨.x8, .xB⟩)
        (emitMemTail dst.lo base disp))
  | .store64 base src disp =>
    some (Word32.addNib pc (addBaseNib .x2 (memTailLen base disp)),
      DList.append (DList.push2 (SByte.rex .i src.hi .o base.hi) ⟨.x8, .x9⟩)
        (emitMemTail src.lo base disp))
  | .load32 dst base disp =>
    let need := needRex2 dst.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x1 (memTailLen base disp))),
      emitOptRex need dst.hi .o base.hi
        (DList.append (DList.push ⟨.x8, .xB⟩) (emitMemTail dst.lo base disp)))
  | .store32 base src disp =>
    let need := needRex2 src.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x1 (memTailLen base disp))),
      emitOptRex need src.hi .o base.hi
        (DList.append (DList.push ⟨.x8, .x9⟩) (emitMemTail src.lo base disp)))
  | .load16u dst base disp =>
    let need := needRex2 dst.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x2 (memTailLen base disp))),
      emitOptRex need dst.hi .o base.hi
        (DList.append (DList.push2 ⟨.x0, .xF⟩ ⟨.xB, .x7⟩) (emitMemTail dst.lo base disp)))
  | .load8u dst base disp =>
    let need := needRex2 dst.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x2 (memTailLen base disp))),
      emitOptRex need dst.hi .o base.hi
        (DList.append (DList.push2 ⟨.x0, .xF⟩ ⟨.xB, .x6⟩) (emitMemTail dst.lo base disp)))
  | .store8 base src disp =>
    let need := needRexByte src.hi base.hi src.isHighByte
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x1 (memTailLen base disp))),
      emitOptRex need src.hi .o base.hi
        (DList.append (DList.push ⟨.x8, .x8⟩) (emitMemTail src.lo base disp)))
  | .load32Idx4 dst base idx =>
    let need := needRex3 dst.hi idx.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x1 (idxTailLen base))),
      emitOptRex need dst.hi idx.hi base.hi
        (DList.append (DList.push ⟨.x8, .xB⟩) (emitIdxTail dst.lo base idx .p2)))
  | .store32Idx4 base idx src =>
    let need := needRex3 src.hi idx.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x1 (idxTailLen base))),
      emitOptRex need src.hi idx.hi base.hi
        (DList.append (DList.push ⟨.x8, .x9⟩) (emitIdxTail src.lo base idx .p2)))
  | .load8Idx1 dst base idx =>
    let need := needRex3 dst.hi idx.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x2 (idxTailLen base))),
      emitOptRex need dst.hi idx.hi base.hi
        (DList.append (DList.push2 ⟨.x0, .xF⟩ ⟨.xB, .x6⟩) (emitIdxTail dst.lo base idx .p0)))
  | .store8Idx1 base idx src =>
    let need :=
      match src.isHighByte with
      | true => true
      | false => needRex3 src.hi idx.hi base.hi
    some (Word32.addNib pc (addBoolNib need (addBaseNib .x1 (idxTailLen base))),
      emitOptRex need src.hi idx.hi base.hi
        (DList.append (DList.push ⟨.x8, .x8⟩) (emitIdxTail src.lo base idx .p0)))
  | .aluRR op dst src =>
    some (Word32.addNib pc .x3,
      DList.push3 (SByte.rex .i src.hi .o dst.hi) op.opMR (SByte.modRM .p3 src.lo dst.lo))
  | .aluImm8 op dst imm =>
    some (Word32.addNib pc .x4,
      DList.push4 (SByte.rex .i .o .o dst.hi) ⟨.x8, .x3⟩ (SByte.modRM .p3 op.digit dst.lo) imm)
  | .aluImm32 op dst imm =>
    some (Word32.addNib pc .x7,
      DList.append
        (DList.push3 (SByte.rex .i .o .o dst.hi) ⟨.x8, .x1⟩ (SByte.modRM .p3 op.digit dst.lo))
        (DList.pushW32 imm))
  | .testRR a b =>
    some (Word32.addNib pc .x3,
      DList.push3 (SByte.rex .i b.hi .o a.hi) ⟨.x8, .x5⟩ (SByte.modRM .p3 b.lo a.lo))
  | .imulRR dst src =>
    some (Word32.addNib pc .x4,
      DList.push4 (SByte.rex .i dst.hi .o src.hi) ⟨.x0, .xF⟩ ⟨.xA, .xF⟩
        (SByte.modRM .p3 dst.lo src.lo))
  | .shiftImm8 op dst imm =>
    some (Word32.addNib pc .x4,
      DList.push4 (SByte.rex .i .o .o dst.hi) ⟨.xC, .x1⟩ (SByte.modRM .p3 op.digit dst.lo) imm)
  | .shiftCl op dst =>
    some (Word32.addNib pc .x3,
      DList.push3 (SByte.rex .i .o .o dst.hi) ⟨.xD, .x3⟩ (SByte.modRM .p3 op.digit dst.lo))
  | .negR dst =>
    some (Word32.addNib pc .x3,
      DList.push3 (SByte.rex .i .o .o dst.hi) ⟨.xF, .x7⟩ (SByte.modRM .p3 .o3 dst.lo))
  | .syscall =>
    some (Word32.addNib pc .x2, DList.push2 ⟨.x0, .xF⟩ ⟨.x0, .x5⟩)
  | .ud2 =>
    some (Word32.addNib pc .x2, DList.push2 ⟨.x0, .xF⟩ ⟨.x0, .xB⟩)

/-! ## Two-Pass Fixup-Free Assembler & Static ELF64 Emitter -/

/-- Explicit zero-wildcard label extractor (guarantees `∅` axioms in `measurePass`). -/
def MicroInstr.labelId? : MicroInstr → Option SByte
  | .label id => some id
  | .jmp _ => none | .jcc _ _ => none | .call _ => none | .ret => none
  | .movRR _ _ => none | .movImm32 _ _ => none | .movImm64 _ _ => none
  | .push _ => none | .pop _ => none
  | .load64 _ _ _ => none | .store64 _ _ _ => none
  | .load32 _ _ _ => none | .store32 _ _ _ => none
  | .load16u _ _ _ => none | .load8u _ _ _ => none | .store8 _ _ _ => none
  | .load32Idx4 _ _ _ => none | .store32Idx4 _ _ _ => none
  | .load8Idx1 _ _ _ => none | .store8Idx1 _ _ _ => none
  | .aluRR _ _ _ => none | .aluImm8 _ _ _ => none | .aluImm32 _ _ _ => none
  | .testRR _ _ => none | .imulRR _ _ => none
  | .shiftImm8 _ _ _ => none | .shiftCl _ _ => none | .negR _ => none
  | .syscall => none | .ud2 => none

/-- Balanced tree of small instruction blocks (`O(log N)` recursion depth for
default `maxRecDepth = 512` pure kernel `Eq.refl` across Lean 4 and `IxCK`). -/
inductive MicroProg : Type where
  | nil : MicroProg
  | block (insns : List MicroInstr) : MicroProg
  | seq (a b : MicroProg) : MicroProg
  deriving Repr

/-- Pass 1 (flat block): compute cumulative `.text` byte size and populate `Trie8` label offsets
strictly via `Trie8.insertCPS` (zero lazy trie thunk accumulation). -/
def measurePass (prog : MicroProgram) (pc : Word32) (labels : Trie Word32) :
    Word32 × Trie Word32 :=
  match prog with
  | [] => (pc, labels)
  | ins :: rest =>
    match ins.labelId? with
    | some id =>
      Word32.force pc fun pc' =>
        Trie8.insertCPS labels id pc' fun labels' =>
          measurePass rest pc' labels'
    | none => measurePass rest (Word32.addNib pc (instrLen ins)) labels

/-- Pass 1 (balanced tree): zero `let`-projection duplication, forces `pc` once per `.block` boundary. -/
def measureProg (prog : MicroProg) (pc : Word32) (labels : Trie Word32) :
    Word32 × Trie Word32 :=
  match prog with
  | .nil => (pc, labels)
  | .block insns =>
    match measurePass insns pc labels with
    | (pc1, labels1) => Word32.force pc1 fun pc1' => (pc1', labels1)
  | .seq a b =>
    match measureProg a pc labels with
    | (pc1, labels1) => measureProg b pc1 labels1

/-- Pass 2 (flat block): emit `.text` bytes directly into `DList` and thread final `pc`. -/
def emitBlockChecked (labels : Trie Word32) (pc : Word32) (prog : MicroProgram) :
    Option (Word32 × DList) :=
  match prog with
  | [] => some (pc, DList.empty)
  | ins :: rest =>
    match encodeInstrChecked labels pc ins with
    | none => none
    | some (nextPc, bytes) =>
      match emitBlockChecked labels nextPc rest with
      | none => none
      | some (endPc, restBytes) => some (endPc, DList.append bytes restBytes)

/-- Pass 2 (flat list compatibility wrapper). -/
def emitPassChecked (labels : Trie Word32) (pc : Word32) (prog : MicroProgram) :
    Option DList :=
  match emitBlockChecked labels pc prog with
  | none => none
  | some (_, dl) => some dl

private def emitLeaf (labels : Trie Word32) (pc : Word32) (insns : List MicroInstr) :
    Option (Word32 × ByteTree) :=
  match emitBlockChecked labels pc insns with
  | none => none
  | some (endPc, dl) =>
    Word32.force endPc fun endPc' => some (endPc', .leaf dl.toByteList)

/-- Emit a `MicroProgram` block as a `ByteTree` with at most 4 instructions (`≤ 40 B`) per leaf.
Structurally recursive on `List MicroInstr`, zero wildcards, zero `Nat`, strictly `∅` axioms. -/
def emitBlockTree (labels : Trie Word32) (pc : Word32) :
    List MicroInstr → Option (Word32 × ByteTree)
  | [] => some (pc, .empty)
  | [i0] => emitLeaf labels pc [i0]
  | [i0, i1] => emitLeaf labels pc [i0, i1]
  | [i0, i1, i2] => emitLeaf labels pc [i0, i1, i2]
  | i0 :: i1 :: i2 :: i3 :: rest =>
    match emitBlockChecked labels pc [i0, i1, i2, i3] with
    | none => none
    | some (pc1, dl) =>
      Word32.force pc1 fun pc1' =>
        match emitBlockTree labels pc1' rest with
        | none => none
        | some (pc2, tr) => some (pc2, .node (.leaf dl.toByteList) tr)

/-- Pass 2 (balanced tree): emit `.text` bytes directly into a balanced `ByteTree`. -/
def emitProgChecked (labels : Trie Word32) (pc : Word32) (prog : MicroProg) :
    Option (Word32 × ByteTree) :=
  match prog with
  | .nil => some (pc, .empty)
  | .block insns => emitBlockTree labels pc insns
  | .seq a b =>
    match emitProgChecked labels pc a with
    | none => none
    | some (pc1, ta) =>
      match emitProgChecked labels pc1 b with
      | none => none
      | some (pc2, tb) => some (pc2, .node ta tb)

/-- Static ELF64 constants (64 B ehdr + 3 × 56 B phdrs = 232 B = `0xE8`). -/
def hdrBytesW32 : Word32 := ⟨⟨.xE, .x8⟩, SByte.zero, SByte.zero, SByte.zero⟩
def fileBaseW32 : Word32 := ⟨SByte.zero, SByte.zero, ⟨.x4, .x0⟩, SByte.zero⟩
def entryAddrW32 : Word32 := ⟨⟨.xE, .x8⟩, SByte.zero, ⟨.x4, .x0⟩, SByte.zero⟩
def bssBaseW32 : Word32 := ⟨SByte.zero, SByte.zero, ⟨.x6, .x0⟩, SByte.zero⟩
def bssSizeW32 : Word32 := ⟨SByte.zero, SByte.zero, ⟨.x4, .x0⟩, SByte.zero⟩  -- 4 MiB RW BSS
def pageAlignW32 : Word32 := ⟨SByte.zero, ⟨.x1, .x0⟩, SByte.zero, SByte.zero⟩

/-- 64-byte static Linux x86-64 `ET_EXEC` ELF64 header (`e_entry = 0x4000E8`, `e_phnum = 3`). -/
def elfHeader : DList :=
  let s00 := SByte.zero
  let s01 : SByte := ⟨.x0, .x1⟩
  let s02 : SByte := ⟨.x0, .x2⟩
  let s03 : SByte := ⟨.x0, .x3⟩
  let s38 : SByte := ⟨.x3, .x8⟩ -- 56 (phentsize)
  let s3E : SByte := ⟨.x3, .xE⟩ -- 62 (EM_X86_64)
  let s40 : SByte := ⟨.x4, .x0⟩ -- 64 (ehsize / phoff / shentsize)
  DList.append (DList.push4 ⟨.x7, .xF⟩ ⟨.x4, .x5⟩ ⟨.x4, .xC⟩ ⟨.x4, .x6⟩) <| -- \x7fELF
  DList.append (DList.push4 s02 s01 s01 s00) <|                               -- 64-bit, LE, v1, SysV
  DList.append (DList.push4 s00 s00 s00 s00) <|
  DList.append (DList.push4 s00 s00 s00 s00) <|                               -- e_ident pad (16 B)
  DList.append (DList.pushW16 (Word16.ofSByte s02)) <|                        -- e_type = ET_EXEC (2)
  DList.append (DList.pushW16 (Word16.ofSByte s3E)) <|                        -- e_machine = EM_X86_64 (62)
  DList.append (DList.pushW32 (Word32.ofSByte s01)) <|                        -- e_version = 1
  DList.append (DList.pushW64 (Word64.ofWord32 entryAddrW32)) <|              -- e_entry = 0x4000E8
  DList.append (DList.pushW64 (Word64.ofSByte s40)) <|                        -- e_phoff = 64
  DList.append (DList.pushW64 Word64.zero) <|                                 -- e_shoff = 0
  DList.append (DList.pushW32 Word32.zero) <|                                 -- e_flags = 0
  DList.append (DList.pushW16 (Word16.ofSByte s40)) <|                        -- e_ehsize = 64
  DList.append (DList.pushW16 (Word16.ofSByte s38)) <|                        -- e_phentsize = 56
  DList.append (DList.pushW16 (Word16.ofSByte s03)) <|                        -- e_phnum = 3
  DList.append (DList.pushW16 (Word16.ofSByte s40)) <|                        -- e_shentsize = 64
  DList.append (DList.pushW16 Word16.zero) <|                                 -- e_shnum = 0
  DList.pushW16 Word16.zero                                                   -- e_shstrndx = 0

/-- One 56-byte ELF64 program header. -/
def programHeader (pType pFlags : Word32) (pOffset pAddr pFileSz pMemSz pAlign : Word64) : DList :=
  DList.append (DList.pushW32 pType) <|
  DList.append (DList.pushW32 pFlags) <|
  DList.append (DList.pushW64 pOffset) <|
  DList.append (DList.pushW64 pAddr) <|
  DList.append (DList.pushW64 pAddr) <|
  DList.append (DList.pushW64 pFileSz) <|
  DList.append (DList.pushW64 pMemSz) <|
  DList.pushW64 pAlign

/-- The 3 static program headers (168 B): `PT_LOAD` RX (`0x400000`), `PT_LOAD` RW BSS (`0x600000`),
and non-executable `PT_GNU_STACK` (`0x6474e551`). -/
def programHeaders (fileSz : Word32) : DList :=
  let ptLoad : Word32 := Word32.ofSByte ⟨.x0, .x1⟩
  let pfRX : Word32 := Word32.ofSByte ⟨.x0, .x5⟩
  let pfRW : Word32 := Word32.ofSByte ⟨.x0, .x6⟩
  let ptGnuStack : Word32 := ⟨⟨.x5, .x1⟩, ⟨.xE, .x5⟩, ⟨.x7, .x4⟩, ⟨.x6, .x4⟩⟩
  let fileSz64 := Word64.ofWord32 fileSz
  let pageAlign64 := Word64.ofWord32 pageAlignW32
  let align16 := Word64.ofSByte ⟨.x1, .x0⟩
  DList.append
    (programHeader ptLoad pfRX Word64.zero (Word64.ofWord32 fileBaseW32) fileSz64 fileSz64 pageAlign64) <|
  DList.append
    (programHeader ptLoad pfRW Word64.zero (Word64.ofWord32 bssBaseW32) Word64.zero
      (Word64.ofWord32 bssSizeW32) pageAlign64) <|
    (programHeader ptGnuStack pfRW Word64.zero Word64.zero Word64.zero Word64.zero align16)

/-- 64-byte static Linux x86-64 ELF64 header split into 2 × 32 B `ByteTree` leaves. -/
def elfHeaderTree : ByteTree :=
  let s00 := SByte.zero
  let s01 : SByte := ⟨.x0, .x1⟩
  let s02 : SByte := ⟨.x0, .x2⟩
  let s03 : SByte := ⟨.x0, .x3⟩
  let s38 : SByte := ⟨.x3, .x8⟩
  let s3E : SByte := ⟨.x3, .xE⟩
  let s40 : SByte := ⟨.x4, .x0⟩
  let lo : DList :=
    DList.append (DList.push4 ⟨.x7, .xF⟩ ⟨.x4, .x5⟩ ⟨.x4, .xC⟩ ⟨.x4, .x6⟩) <|
    DList.append (DList.push4 s02 s01 s01 s00) <|
    DList.append (DList.push4 s00 s00 s00 s00) <|
    DList.append (DList.push4 s00 s00 s00 s00) <|
    DList.append (DList.pushW16 (Word16.ofSByte s02)) <|
    DList.append (DList.pushW16 (Word16.ofSByte s3E)) <|
    DList.append (DList.pushW32 (Word32.ofSByte s01)) <|
    DList.pushW64 (Word64.ofWord32 entryAddrW32)
  let hi : DList :=
    DList.append (DList.pushW64 (Word64.ofSByte s40)) <|
    DList.append (DList.pushW64 Word64.zero) <|
    DList.append (DList.pushW32 Word32.zero) <|
    DList.append (DList.pushW16 (Word16.ofSByte s40)) <|
    DList.append (DList.pushW16 (Word16.ofSByte s38)) <|
    DList.append (DList.pushW16 (Word16.ofSByte s03)) <|
    DList.append (DList.pushW16 (Word16.ofSByte s40)) <|
    DList.append (DList.pushW16 Word16.zero) <|
    DList.pushW16 Word16.zero
  .node (.leaf lo.toByteList) (.leaf hi.toByteList)

/-- One 56-byte ELF64 program header split into 2 × 28 B `ByteTree` leaves. -/
def programHeaderTree (pType pFlags : Word32) (pOffset pAddr pFileSz pMemSz pAlign : Word64) : ByteTree :=
  let lo : DList :=
    DList.append (DList.pushW32 pType) <|
    DList.append (DList.pushW32 pFlags) <|
    DList.append (DList.pushW64 pOffset) <|
    DList.pushW64 pAddr
  let hi : DList :=
    DList.append (DList.pushW64 pAddr) <|
    DList.append (DList.pushW64 pFileSz) <|
    DList.append (DList.pushW64 pMemSz) <|
    DList.pushW64 pAlign
  .node (.leaf lo.toByteList) (.leaf hi.toByteList)

/-- The 3 static program headers (168 B) as 6 × (24/32 B) `ByteTree` leaves. -/
def programHeadersTree (fileSz : Word32) : ByteTree :=
  let ptLoad : Word32 := Word32.ofSByte ⟨.x0, .x1⟩
  let pfRX : Word32 := Word32.ofSByte ⟨.x0, .x5⟩
  let pfRW : Word32 := Word32.ofSByte ⟨.x0, .x6⟩
  let ptGnuStack : Word32 := ⟨⟨.x5, .x1⟩, ⟨.xE, .x5⟩, ⟨.x7, .x4⟩, ⟨.x6, .x4⟩⟩
  let fileSz64 := Word64.ofWord32 fileSz
  let pageAlign64 := Word64.ofWord32 pageAlignW32
  let align16 := Word64.ofSByte ⟨.x1, .x0⟩
  let ph0 := programHeaderTree ptLoad pfRX Word64.zero (Word64.ofWord32 fileBaseW32) fileSz64 fileSz64 pageAlign64
  let ph1 := programHeaderTree ptLoad pfRW Word64.zero (Word64.ofWord32 bssBaseW32) Word64.zero
    (Word64.ofWord32 bssSizeW32) pageAlign64
  let ph2 := programHeaderTree ptGnuStack pfRW Word64.zero Word64.zero Word64.zero Word64.zero align16
  .node ph0 (.node ph1 ph2)

/-- Fail-closed Rung-0 emitter `B₀`: returns `some elfTree` iff every branch/call target
label in `prog` is defined; returns `none` on any missing label.
Zero `Nat`, zero wildcards, zero `let`-projection duplication, `O(1)` thunk depth, strictly `∅` axioms! -/
def emitStaticElfChecked (prog : MicroProg) : Option ByteTree :=
  match measureProg prog Word32.zero Trie8.empty with
  | (textSz, labels) =>
    Word32.force (Word32.add hdrBytesW32 textSz) fun fileSz =>
      match emitProgChecked labels Word32.zero prog with
      | none => none
      | some (_, textBytes) =>
        some (.node (.node elfHeaderTree (programHeadersTree fileSz)) textBytes)

/-- Total Rung-0 emitter `B₀` (`ByteTree` carrier directly for `theorem a1_elf_eq : ... = ... := rfl`). -/
def emitStaticElf (prog : MicroProg) : ByteTree :=
  match emitStaticElfChecked prog with
  | none => ByteTree.empty
  | some bs => bs

/-! ## Formal Byte-Exact Bridge Proofs Against `IxCC.X86.Encode` & `IxCC.X86.Exe`

Nothing in this section is referenced by `emitStaticElf`, `emitStaticElfChecked`,
or `A1Compiler.a1_elf_eq`, preserving `∅` axioms and tiny `IxCK` closures for Rung 0.
-/

section Bridge

open IxCC.X86

def Reg4.toGPR : Reg4 → GPR
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8  => .r8  | .r9  => .r9  | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

def IdxReg.toIndexReg : IdxReg → IndexReg
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8  => .r8  | .r9  => .r9  | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

def AluKind.toMnemonic : AluKind → Mnemonic
  | .add => .add | .or => .or | .and => .and
  | .sub => .sub | .xor => .xor | .cmp => .cmp

def ShiftKind.toMnemonic : ShiftKind → Mnemonic
  | .shl => .shl | .shr => .shr | .sar => .sar | .ror => .ror

def Cond4.toCondition : Cond4 → Condition
  | .e => .eq | .ne => .ne
  | .b => .unsignedLt | .be => .unsignedLe
  | .a => .unsignedGt | .ae => .unsignedGe
  | .l => .signedLt | .le => .signedLe
  | .g => .signedGt | .ge => .signedGe

/-- Sign-extend an 8-bit `SByte` displacement into an `IxCC.X86.Imm32` (`UInt32`). -/
def sbyteToDisp32 (d : SByte) : Imm32 :=
  (IxCC.X86.signExtend8 d.toUInt8).toUInt32

/-- Translate any non-label, non-syscall/ud2 `MicroInstr` to its exact `IxCC.X86.Op × List Arg` row
(with resolved `rel32` immediate for control transfers). -/
def toIxccRow (labels : Trie Word32) (pc : Word32) : MicroInstr → Option (Op × List Arg)
  | .label _ | .syscall | .ud2 => none
  | .jmp target =>
    match Trie8.lookup labels target with
    | none => none
    | some tgtPc =>
      let rel := Word32.sub tgtPc (Word32.addNib pc .x5)
      some (Op.jmpRel32, [.imm (UInt64.ofNat rel.toNat)])
  | .jcc cc target =>
    match Trie8.lookup labels target with
    | none => none
    | some tgtPc =>
      let rel := Word32.sub tgtPc (Word32.addNib pc .x6)
      some (Op.jccRel32 cc.toCondition, [.imm (UInt64.ofNat rel.toNat)])
  | .call target =>
    match Trie8.lookup labels target with
    | none => none
    | some tgtPc =>
      let rel := Word32.sub tgtPc (Word32.addNib pc .x5)
      some (Op.callRel32, [.imm (UInt64.ofNat rel.toNat)])
  | .ret => some (Op.retZO, [])
  | .movRR dst src =>
    some ({ mn := .mov, w := .w64, form := .MR }, [.reg dst.toGPR, .reg src.toGPR])
  | .movImm32 dst imm =>
    some ({ mn := .mov, w := .w32, form := .OI }, [.reg dst.toGPR, .imm (UInt64.ofNat imm.toNat)])
  | .movImm64 dst imm =>
    some ({ mn := .mov, w := .w64, form := .OI }, [.reg dst.toGPR, .imm (UInt64.ofNat imm.toNat)])
  | .push r =>
    some ({ mn := .push, w := .w64, form := .O }, [.reg r.toGPR])
  | .pop r =>
    some ({ mn := .pop, w := .w64, form := .O }, [.reg r.toGPR])
  | .load64 dst base disp =>
    some ({ mn := .mov, w := .w64, form := .RM },
      [.reg dst.toGPR, .mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }])
  | .store64 base src disp =>
    some ({ mn := .mov, w := .w64, form := .MR },
      [.mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }, .reg src.toGPR])
  | .load32 dst base disp =>
    some ({ mn := .mov, w := .w32, form := .RM },
      [.reg dst.toGPR, .mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }])
  | .store32 base src disp =>
    some ({ mn := .mov, w := .w32, form := .MR },
      [.mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }, .reg src.toGPR])
  | .load16u dst base disp =>
    some ({ mn := .movzx, w := .w32, form := .RM, src := .w16 },
      [.reg dst.toGPR, .mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }])
  | .load8u dst base disp =>
    some ({ mn := .movzx, w := .w32, form := .RM, src := .w8 },
      [.reg dst.toGPR, .mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }])
  | .store8 base src disp =>
    some ({ mn := .mov, w := .w8, form := .MR },
      [.mem { base := some base.toGPR, displacement := sbyteToDisp32 disp }, .reg src.toGPR])
  | .load32Idx4 dst base idx =>
    some ({ mn := .mov, w := .w32, form := .RM },
      [.reg dst.toGPR, .mem { base := some base.toGPR, index := some idx.toIndexReg, scale := .four }])
  | .store32Idx4 base idx src =>
    some ({ mn := .mov, w := .w32, form := .MR },
      [.mem { base := some base.toGPR, index := some idx.toIndexReg, scale := .four }, .reg src.toGPR])
  | .load8Idx1 dst base idx =>
    some ({ mn := .movzx, w := .w32, form := .RM, src := .w8 },
      [.reg dst.toGPR, .mem { base := some base.toGPR, index := some idx.toIndexReg, scale := .one }])
  | .store8Idx1 base idx src =>
    some ({ mn := .mov, w := .w8, form := .MR },
      [.mem { base := some base.toGPR, index := some idx.toIndexReg, scale := .one }, .reg src.toGPR])
  | .aluRR op dst src =>
    some ({ mn := op.toMnemonic, w := .w64, form := .MR }, [.reg dst.toGPR, .reg src.toGPR])
  | .aluImm8 op dst imm =>
    some ({ mn := op.toMnemonic, w := .w64, form := .MI8 },
      [.reg dst.toGPR, .imm (UInt64.ofNat imm.toNat)])
  | .aluImm32 op dst imm =>
    some ({ mn := op.toMnemonic, w := .w64, form := .MI },
      [.reg dst.toGPR, .imm (UInt64.ofNat imm.toNat)])
  | .testRR a b =>
    some ({ mn := .test, w := .w64, form := .MR }, [.reg a.toGPR, .reg b.toGPR])
  | .imulRR dst src =>
    some ({ mn := .imul, w := .w64, form := .RM }, [.reg dst.toGPR, .reg src.toGPR])
  | .shiftImm8 op dst imm =>
    some ({ mn := op.toMnemonic, w := .w64, form := .MI8 },
      [.reg dst.toGPR, .imm (UInt64.ofNat imm.toNat)])
  | .shiftCl op dst =>
    some ({ mn := op.toMnemonic, w := .w64, form := .MC }, [.reg dst.toGPR])
  | .negR dst =>
    some ({ mn := .neg, w := .w64, form := .M }, [.reg dst.toGPR])

/-- A difference list is well-behaved when it acts by prepending a fixed prefix. -/
def DList.IsAppend (f : DList) : Prop :=
  ∀ tl : ByteList, f tl = (f .nil).append tl

theorem DList.isAppend_empty : DList.IsAppend DList.empty := fun _ => rfl
theorem DList.isAppend_push (b : SByte) : DList.IsAppend (DList.push b) := fun _ => rfl
theorem DList.isAppend_push2 (b0 b1 : SByte) : DList.IsAppend (DList.push2 b0 b1) := fun _ => rfl
theorem DList.isAppend_push3 (b0 b1 b2 : SByte) : DList.IsAppend (DList.push3 b0 b1 b2) := fun _ => rfl
theorem DList.isAppend_push4 (b0 b1 b2 b3 : SByte) :
    DList.IsAppend (DList.push4 b0 b1 b2 b3) := fun _ => rfl
theorem DList.isAppend_pushW16 (w : Word16) : DList.IsAppend (DList.pushW16 w) := fun _ => rfl
theorem DList.isAppend_pushW32 (w : Word32) : DList.IsAppend (DList.pushW32 w) := fun _ => rfl
theorem DList.isAppend_pushW64 (w : Word64) : DList.IsAppend (DList.pushW64 w) := fun _ => rfl

theorem ByteList.append_assoc (a b c : ByteList) :
    (a.append b).append c = a.append (b.append c) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ByteList.append, ih]

theorem ByteList.append_nil (a : ByteList) : a.append .nil = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ByteList.append, ih]

theorem ByteList.length_append (a b : ByteList) :
    (a.append b).length = a.length + b.length := by
  induction a with
  | nil => simp [ByteList.append, ByteList.length]
  | cons x xs ih => simp [ByteList.append, ByteList.length, ih]; omega

theorem DList.isAppend_append {a b : DList} (ha : DList.IsAppend a) (hb : DList.IsAppend b) :
    DList.IsAppend (DList.append a b) := by
  intro tl
  change a (b tl) = (a (b .nil)).append tl
  rw [ha (b tl), hb tl, ha (b .nil), ByteList.append_assoc]

theorem DList.toByteList_append {a b : DList} (ha : DList.IsAppend a) :
    (DList.append a b).toByteList = a.toByteList.append b.toByteList := by
  exact ha (b .nil)

theorem DList.toListUInt8_append {a b : DList} (ha : DList.IsAppend a) :
    (DList.append a b).toByteList.toListUInt8 =
      a.toByteList.toListUInt8 ++ b.toByteList.toListUInt8 := by
  rw [DList.toByteList_append ha, ByteList.toListUInt8_append]

private theorem isAppend_emitMemTail (reg : Oct) (base : Reg4) (disp : SByte) :
    DList.IsAppend (emitMemTail reg base disp) := by
  unfold emitMemTail
  cases memIsMode0 base disp <;> cases base.isRspR12
  · exact DList.isAppend_push2 _ _
  · exact DList.isAppend_push3 _ _ _
  · exact DList.isAppend_push _
  · exact DList.isAppend_push2 _ _

private theorem isAppend_emitIdxTail (reg : Oct) (base : Reg4) (idx : IdxReg) (scale : Pair2) :
    DList.IsAppend (emitIdxTail reg base idx scale) := by
  unfold emitIdxTail
  cases base.isRbpR13
  · exact DList.isAppend_push2 _ _
  · exact DList.isAppend_push3 _ _ _

private theorem isAppend_emitOptRex (need : Bool) (r x b : Bit) {rest : DList}
    (hr : DList.IsAppend rest) : DList.IsAppend (emitOptRex need r x b rest) := by
  unfold emitOptRex
  cases need
  · exact hr
  · exact DList.isAppend_append (DList.isAppend_push _) hr

theorem isAppend_encodeInstrChecked {labels : Trie Word32} {pc nextPc : Word32}
    {ins : MicroInstr} {dl : DList}
    (h : encodeInstrChecked labels pc ins = some (nextPc, dl)) :
    DList.IsAppend dl := by
  cases ins <;> simp only [encodeInstrChecked] at h
  all_goals try (injection h with hpair; injection hpair with _ hdl; subst hdl)
  all_goals try exact DList.isAppend_empty
  all_goals try exact DList.isAppend_push _
  all_goals try exact DList.isAppend_push2 _ _
  all_goals try exact DList.isAppend_push3 _ _ _
  all_goals try exact DList.isAppend_push4 _ _ _ _
  all_goals try exact DList.isAppend_append (DList.isAppend_push2 _ _) (DList.isAppend_pushW64 _)
  all_goals try exact DList.isAppend_append (DList.isAppend_push3 _ _ _) (DList.isAppend_pushW32 _)
  all_goals try exact DList.isAppend_append (DList.isAppend_push2 _ _) (isAppend_emitMemTail _ _ _)
  all_goals try exact isAppend_emitOptRex _ _ _ _ (DList.isAppend_append (DList.isAppend_push _) (isAppend_emitMemTail _ _ _))
  all_goals try exact isAppend_emitOptRex _ _ _ _ (DList.isAppend_append (DList.isAppend_push2 _ _) (isAppend_emitMemTail _ _ _))
  all_goals try exact isAppend_emitOptRex _ _ _ _ (DList.isAppend_append (DList.isAppend_push _) (isAppend_emitIdxTail _ _ _ _))
  all_goals try exact isAppend_emitOptRex _ _ _ _ (DList.isAppend_append (DList.isAppend_push2 _ _) (isAppend_emitIdxTail _ _ _ _))
  · rename_i tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at h
    rcases h with ⟨_, rfl⟩
    exact DList.isAppend_append (DList.isAppend_push _) (DList.isAppend_pushW32 _)
  · rename_i cc tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at h
    rcases h with ⟨_, rfl⟩
    exact DList.isAppend_append (DList.isAppend_push2 _ _) (DList.isAppend_pushW32 _)
  · rename_i tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at h
    rcases h with ⟨_, rfl⟩
    exact DList.isAppend_append (DList.isAppend_push _) (DList.isAppend_pushW32 _)
  · rename_i dst imm
    cases hhi : dst.hi <;> simp [hhi] at h <;> rcases h with ⟨_, rfl⟩
    · exact DList.isAppend_append (DList.isAppend_push _) (DList.isAppend_pushW32 _)
    · exact DList.isAppend_append (DList.isAppend_push _)
        (DList.isAppend_append (DList.isAppend_push _) (DList.isAppend_pushW32 _))
  · rename_i r
    cases hhi : r.hi <;> simp [hhi] at h <;> rcases h with ⟨_, rfl⟩
    · exact DList.isAppend_push _
    · exact DList.isAppend_push2 _ _
  · rename_i r
    cases hhi : r.hi <;> simp [hhi] at h <;> rcases h with ⟨_, rfl⟩
    · exact DList.isAppend_push _
    · exact DList.isAppend_push2 _ _

theorem isAppend_emitBlockChecked {labels : Trie Word32} {pc endPc : Word32}
    {prog : MicroProgram} {dl : DList}
    (h : emitBlockChecked labels pc prog = some (endPc, dl)) :
    DList.IsAppend dl := by
  induction prog generalizing pc endPc dl with
  | nil =>
    simp only [emitBlockChecked] at h
    injection h with hp; injection hp with _ hdl; subst hdl
    exact DList.isAppend_empty
  | cons ins rest ih =>
    simp only [emitBlockChecked] at h
    cases he : encodeInstrChecked labels pc ins with
    | none => simp [he] at h
    | some p =>
      rcases p with ⟨nextPc, bytes⟩
      simp only [he] at h
      cases hr : emitBlockChecked labels nextPc rest with
      | none => simp [hr] at h
      | some q =>
        rcases q with ⟨endPc', restBytes⟩
        simp only [hr] at h
        injection h with hp; injection hp with _ hdl; subst hdl
        exact DList.isAppend_append (isAppend_encodeInstrChecked he) (ih hr)

theorem isAppend_emitPassChecked {labels : Trie Word32} {pc : Word32}
    {prog : MicroProgram} {dl : DList}
    (h : emitPassChecked labels pc prog = some dl) :
    DList.IsAppend dl := by
  unfold emitPassChecked at h
  cases hb : emitBlockChecked labels pc prog with
  | none => simp [hb] at h
  | some p =>
    rcases p with ⟨endPc, dl'⟩
    simp only [hb, Option.some.injEq] at h
    subst h
    exact isAppend_emitBlockChecked hb

/-! ### Exact Byte Length Preservation (`encodeInstrChecked` matches `instrLen`) -/

private theorem memTailLen_eq (reg : Oct) (base : Reg4) (disp : SByte) :
    (emitMemTail reg base disp).toByteList.length = (memTailLen base disp).toNat := by
  unfold emitMemTail memTailLen
  cases memIsMode0 base disp <;> cases base.isRspR12 <;> rfl

private theorem idxTailLen_eq (reg : Oct) (base : Reg4) (idx : IdxReg) (scale : Pair2) :
    (emitIdxTail reg base idx scale).toByteList.length = (idxTailLen base).toNat := by
  unfold emitIdxTail idxTailLen
  cases base.isRbpR13 <;> rfl

private theorem addBaseNib_toNat_small (a b : Nib) (h : a.toNat + b.toNat < 16) :
    (addBaseNib a b).toNat = a.toNat + b.toNat := by
  unfold addBaseNib
  have ha := Nib.addCarry_toNat a b .o
  have hc := (Nib.addCarry a b .o).2.toNat_lt
  have h1 := (Nib.addCarry a b .o).1.toNat_lt
  dsimp only [Bit.toNat] at ha
  omega

private theorem addBoolNib_toNat_small (flag : Bool) (n : Nib) (h : n.toNat < 15) :
    (addBoolNib flag n).toNat = (if flag then 1 else 0) + n.toNat := by
  cases flag with
  | false => simp [addBoolNib]
  | true =>
    unfold addBoolNib
    have hi := Nib.incCarry_toNat n
    have h1 := n.incCarry.1.toNat_lt
    have h2 := n.incCarry.2.toNat_lt
    simp only [↓reduceIte]
    omega

theorem encodeInstrChecked_length {labels : Trie Word32} {pc nextPc : Word32}
    {ins : MicroInstr} {dl : DList}
    (h : encodeInstrChecked labels pc ins = some (nextPc, dl)) :
    nextPc = Word32.addNib pc (instrLen ins) ∧
    dl.toByteList.length = (instrLen ins).toNat := by
  have hmemLe : ∀ base disp, (memTailLen base disp).toNat ≤ 3 := by
    intro base disp; unfold memTailLen; cases memIsMode0 base disp <;> cases base.isRspR12 <;> decide
  have hidxLe : ∀ base, (idxTailLen base).toNat ≤ 3 := by
    intro base; unfold idxTailLen; cases base.isRbpR13 <;> decide
  have hx1 : Nib.x1.toNat = 1 := rfl
  have hx2 : Nib.x2.toNat = 2 := rfl
  have hOptLen : ∀ (need : Bool) (r x b : Bit) (rest : DList),
      (emitOptRex need r x b rest).toByteList.length =
        (if need then 1 else 0) + rest.toByteList.length := by
    intro need r x b rest
    cases need with
    | false => simp [emitOptRex]
    | true =>
      unfold emitOptRex
      rw [DList.toByteList_append (DList.isAppend_push _), ByteList.length_append]
      rfl
  have hPush1Len : ∀ (b : SByte) (rest : DList),
      ((DList.push b).append rest).toByteList.length = 1 + rest.toByteList.length := by
    intro b rest
    rw [DList.toByteList_append (DList.isAppend_push _), ByteList.length_append]; rfl
  have hPush2Len : ∀ (b0 b1 : SByte) (rest : DList),
      ((DList.push2 b0 b1).append rest).toByteList.length = 2 + rest.toByteList.length := by
    intro b0 b1 rest
    rw [DList.toByteList_append (DList.isAppend_push2 _ _), ByteList.length_append]; rfl
  cases ins <;> simp only [encodeInstrChecked, instrLen] at h ⊢
  · -- label
    injection h with hp; injection hp with hpc hdl; subst hpc; subst hdl
    exact ⟨by rcases pc with ⟨⟨bh, bl⟩, b1, b2, b3⟩; cases bl <;> rfl, rfl⟩
  · rename_i tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rename_i cc tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rename_i tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · -- ret
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · -- movRR
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rename_i dst imm
    cases hhi : dst.hi <;> simp [hhi] at h <;> rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · -- movImm64
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rename_i r
    cases hhi : r.hi <;> simp [hhi] at h <;> rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · rename_i r
    cases hhi : r.hi <;> simp [hhi] at h <;> rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · -- load64
    rename_i dst base disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    rw [DList.toByteList_append (DList.isAppend_push2 _ _), ByteList.length_append,
        memTailLen_eq, addBaseNib_toNat_small .x2 (memTailLen base disp) (by omega), hx2]
    rfl
  · -- store64
    rename_i base src disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    rw [DList.toByteList_append (DList.isAppend_push2 _ _), ByteList.length_append,
        memTailLen_eq, addBaseNib_toNat_small .x2 (memTailLen base disp) (by omega), hx2]
    rfl
  · -- load32
    rename_i dst base disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    have h1 := addBaseNib_toNat_small .x1 (memTailLen base disp) (by omega)
    have h2 := addBoolNib_toNat_small (needRex2 dst.hi base.hi) (addBaseNib .x1 (memTailLen base disp)) (by omega)
    rw [hOptLen, hPush1Len, memTailLen_eq, h2, h1, hx1]
  · -- store32
    rename_i base src disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    have h1 := addBaseNib_toNat_small .x1 (memTailLen base disp) (by omega)
    have h2 := addBoolNib_toNat_small (needRex2 src.hi base.hi) (addBaseNib .x1 (memTailLen base disp)) (by omega)
    rw [hOptLen, hPush1Len, memTailLen_eq, h2, h1, hx1]
  · -- load16u
    rename_i dst base disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    have h1 := addBaseNib_toNat_small .x2 (memTailLen base disp) (by omega)
    have h2 := addBoolNib_toNat_small (needRex2 dst.hi base.hi) (addBaseNib .x2 (memTailLen base disp)) (by omega)
    rw [hOptLen, hPush2Len, memTailLen_eq, h2, h1, hx2]
  · -- load8u
    rename_i dst base disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    have h1 := addBaseNib_toNat_small .x2 (memTailLen base disp) (by omega)
    have h2 := addBoolNib_toNat_small (needRex2 dst.hi base.hi) (addBaseNib .x2 (memTailLen base disp)) (by omega)
    rw [hOptLen, hPush2Len, memTailLen_eq, h2, h1, hx2]
  · -- store8
    rename_i base src disp
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hml := hmemLe base disp
    have h1 := addBaseNib_toNat_small .x1 (memTailLen base disp) (by omega)
    have h2 := addBoolNib_toNat_small (needRexByte src.hi base.hi src.isHighByte) (addBaseNib .x1 (memTailLen base disp)) (by omega)
    rw [hOptLen, hPush1Len, memTailLen_eq, h2, h1, hx1]
  · -- load32Idx4
    rename_i dst base idx
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hil := hidxLe base
    have h1 := addBaseNib_toNat_small .x1 (idxTailLen base) (by omega)
    have h2 := addBoolNib_toNat_small (needRex3 dst.hi idx.hi base.hi) (addBaseNib .x1 (idxTailLen base)) (by omega)
    rw [hOptLen, hPush1Len, idxTailLen_eq, h2, h1, hx1]
  · -- store32Idx4
    rename_i base idx src
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hil := hidxLe base
    have h1 := addBaseNib_toNat_small .x1 (idxTailLen base) (by omega)
    have h2 := addBoolNib_toNat_small (needRex3 src.hi idx.hi base.hi) (addBaseNib .x1 (idxTailLen base)) (by omega)
    rw [hOptLen, hPush1Len, idxTailLen_eq, h2, h1, hx1]
  · -- load8Idx1
    rename_i dst base idx
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hil := hidxLe base
    have h1 := addBaseNib_toNat_small .x2 (idxTailLen base) (by omega)
    have h2 := addBoolNib_toNat_small (needRex3 dst.hi idx.hi base.hi) (addBaseNib .x2 (idxTailLen base)) (by omega)
    rw [hOptLen, hPush2Len, idxTailLen_eq, h2, h1, hx2]
  · -- store8Idx1
    rename_i base idx src
    rcases h with ⟨rfl, rfl⟩
    have hflag : (match src.isHighByte with | true => true | false => needRex3 src.hi idx.hi base.hi) =
        (needRex3 src.hi idx.hi base.hi || src.isHighByte) := by
      cases src.isHighByte <;> cases needRex3 src.hi idx.hi base.hi <;> rfl
    refine ⟨by rw [hflag], ?_⟩
    have hil := hidxLe base
    have h1 := addBaseNib_toNat_small .x1 (idxTailLen base) (by omega)
    have h2 := addBoolNib_toNat_small (needRex3 src.hi idx.hi base.hi || src.isHighByte) (addBaseNib .x1 (idxTailLen base)) (by omega)
    rw [hOptLen, hPush1Len, idxTailLen_eq, h2, h1, hx1, hflag]
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-! ### Little-Endian Serialization Agreement (`Word16`/`Word32`/`Word64` ↔ `IxCC.X86.Encode.leNat`) -/

private theorem ui8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp

theorem leNat_1_sbyte (b : SByte) :
    Encode.leNat 1 b.toNat = [b.toUInt8] := rfl

theorem leNat_2_word16 (w : Word16) :
    Encode.leNat 2 w.toNat = [w.b0.toUInt8, w.b1.toUInt8] := by
  have h0 := w.b0.toNat_lt
  have h1 := w.b1.toNat_lt
  simp only [Encode.leNat, Word16.toNat, SByte.toUInt8]
  congr 1
  · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.b0.toNat]; congr 1; omega
  · congr 1; congr 1; omega

theorem leNat_4_word32 (w : Word32) :
    Encode.leNat 4 w.toNat = [w.b0.toUInt8, w.b1.toUInt8, w.b2.toUInt8, w.b3.toUInt8] := by
  have h0 := w.b0.toNat_lt; have h1 := w.b1.toNat_lt
  have h2 := w.b2.toNat_lt; have h3 := w.b3.toNat_lt
  simp only [Encode.leNat, Word32.toNat, SByte.toUInt8]
  congr 1
  · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.b0.toNat]; congr 1; omega
  congr 1
  · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.b1.toNat]; congr 1; omega
  congr 1
  · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.b2.toNat]; congr 1; omega
  congr 1
  · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.b3.toNat]; congr 1; omega

theorem leNat_8_word64 (w : Word64) :
    Encode.leNat 8 w.toNat =
      [w.lo.b0.toUInt8, w.lo.b1.toUInt8, w.lo.b2.toUInt8, w.lo.b3.toUInt8,
       w.hi.b0.toUInt8, w.hi.b1.toUInt8, w.hi.b2.toUInt8, w.hi.b3.toUInt8] := by
  have hlo0 := w.lo.b0.toNat_lt; have hlo1 := w.lo.b1.toNat_lt
  have hlo2 := w.lo.b2.toNat_lt; have hlo3 := w.lo.b3.toNat_lt
  have hhi0 := w.hi.b0.toNat_lt; have hhi1 := w.hi.b1.toNat_lt
  have hhi2 := w.hi.b2.toNat_lt; have hhi3 := w.hi.b3.toNat_lt
  simp only [Encode.leNat, Word64.toNat, Word32.toNat, SByte.toUInt8]
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.lo.b0.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.lo.b1.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.lo.b2.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.lo.b3.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.hi.b0.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.hi.b1.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.hi.b2.toNat]; congr 1; omega
  congr 1; · rw [← ui8_ofNat_mod, ← ui8_ofNat_mod w.hi.b3.toNat]; congr 1; omega

private theorem le_4_word32 (w : Word32) :
    Encode.le 4 (UInt64.ofNat w.toNat) = [w.b0.toUInt8, w.b1.toUInt8, w.b2.toUInt8, w.b3.toUInt8] := by
  have hlt : w.toNat < 2 ^ 64 := Nat.lt_trans w.toNat_lt (by decide)
  simp only [Encode.le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, leNat_4_word32]

private theorem le_8_word64 (w : Word64) :
    Encode.le 8 (UInt64.ofNat w.toNat) =
      [w.lo.b0.toUInt8, w.lo.b1.toUInt8, w.lo.b2.toUInt8, w.lo.b3.toUInt8,
       w.hi.b0.toUInt8, w.hi.b1.toUInt8, w.hi.b2.toUInt8, w.hi.b3.toUInt8] := by
  have hlo := w.lo.toNat_lt; have hhi := w.hi.toNat_lt
  have hlt : w.toNat < 2 ^ 64 := by unfold Word64.toNat; omega
  simp only [Encode.le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, leNat_8_word64]

private theorem le_1_sbyte (b : SByte) :
    Encode.le 1 (UInt64.ofNat b.toNat) = [b.toUInt8] := by
  have hlt : b.toNat < 2 ^ 64 := Nat.lt_trans b.toNat_lt (by decide)
  simp only [Encode.le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, leNat_1_sbyte]

/-! ### Exact Byte-Level Equivalence with `IxCC.X86.Encode.encodeList` -/

private theorem toDisp32_eq_zero_iff (d : SByte) :
    (sbyteToDisp32 d == 0) = d.isZero := by
  rcases d with ⟨hi, lo⟩
  cases hi <;> cases lo <;> rfl

private theorem fitsDisp8_toDisp32 (d : SByte) :
    Encode.fitsDisp8 (sbyteToDisp32 d) = true := by
  rcases d with ⟨hi, lo⟩
  cases hi <;> cases lo <;> rfl

private theorem le1_toDisp32 (d : SByte) :
    Encode.le 1 (sbyteToDisp32 d).toUInt64 = [d.toUInt8] := by
  rcases d with ⟨hi, lo⟩
  cases hi <;> cases lo <;> rfl

private theorem reg4_low_eq (r : Reg4) :
    Encode.registerLow (Encode.gprCode r.toGPR) = r.lo.toNat := by
  cases r <;> rfl

private theorem reg4_ext_eq (r : Reg4) :
    Encode.registerExtended (Encode.gprCode r.toGPR) = (r.hi == .i) := by
  cases r <;> rfl

private theorem reg4_highByte_eq (r : Reg4) :
    r.toGPR.highByteCode = r.isHighByte := by
  cases r <;> rfl

private theorem reg4_isRspR12_eq (r : Reg4) :
    (r.lo.toNat == 4) = r.isRspR12 := by
  cases r <;> rfl

private theorem reg4_bne5_eq (r : Reg4) :
    (r.lo.toNat != 5) = !r.isRbpR13 := by
  cases r <;> rfl

private theorem idxReg_low_eq (r : IdxReg) :
    Encode.registerLow (Encode.indexRegCode r.toIndexReg) = r.lo.toNat := by
  cases r <;> rfl

private theorem idxReg_ext_eq (r : IdxReg) :
    Encode.registerExtended (Encode.indexRegCode r.toIndexReg) = (r.hi == .i) := by
  cases r <;> rfl

private theorem modRM_eq_ixcc (m : Pair2) (r rm : Oct) :
    (SByte.modRM m r rm).toUInt8 = Encode.modRM m.toNat r.toNat rm.toNat := by
  have hm := SByte.modRM_toNat m r rm
  have h1 : r.toNat % 8 = r.toNat := Nat.mod_eq_of_lt (by cases r <;> decide)
  have h2 : rm.toNat % 8 = rm.toNat := Nat.mod_eq_of_lt (by cases rm <;> decide)
  simp only [SByte.toUInt8, Encode.modRM, hm, h1, h2]
  congr 1; omega

private theorem sib_eq_ixcc (s : Pair2) (idx base : Oct) :
    (SByte.modRM s idx base).toUInt8 = Encode.sib s.toNat idx.toNat base.toNat := by
  have hm := SByte.modRM_toNat s idx base
  have h0 : s.toNat % 4 = s.toNat := Nat.mod_eq_of_lt (by cases s <;> decide)
  have h1 : idx.toNat % 8 = idx.toNat := Nat.mod_eq_of_lt (by cases idx <;> decide)
  have h2 : base.toNat % 8 = base.toNat := Nat.mod_eq_of_lt (by cases base <;> decide)
  simp only [SByte.toUInt8, Encode.sib, hm, h0, h1, h2]
  congr 1; omega

private theorem emitMemTail_eq_ixcc (reg : Oct) (base : Reg4) (disp : SByte) :
    (emitMemTail reg base disp).toByteList.toListUInt8 =
      (Encode.memoryTail reg.toNat { base := some base.toGPR, displacement := sbyteToDisp32 disp }).bytes := by
  unfold emitMemTail memIsMode0 Encode.memoryTail Encode.dispMode Encode.dispBytes
  dsimp only
  rw [toDisp32_eq_zero_iff disp, fitsDisp8_toDisp32 disp, le1_toDisp32 disp,
      reg4_low_eq, reg4_isRspR12_eq, reg4_bne5_eq]
  cases h0 : disp.isZero <;> cases h5 : base.isRbpR13 <;> cases h4 : base.isRspR12 <;>
    simp [DList.toByteList, DList.push, DList.push2, DList.push3, ByteList.toListUInt8,
          modRM_eq_ixcc, Pair2.toNat, Oct.toNat, Encode.sib, Encode.scaleBits]
  all_goals
    have hbl : base.lo = .o4 := by
      cases base <;> simp [Reg4.isRspR12] at h4 <;> rfl
    simp [hbl]; rfl

private theorem emitIdxTail_eq_ixcc (reg : Oct) (base : Reg4) (idx : IdxReg) (sc : Scale)
    (sp : Pair2) (hsc : Encode.scaleBits sc = sp.toNat) :
    (emitIdxTail reg base idx sp).toByteList.toListUInt8 =
      (Encode.memoryTail reg.toNat { base := some base.toGPR, index := some idx.toIndexReg, scale := sc }).bytes := by
  unfold emitIdxTail Encode.memoryTail Encode.dispMode Encode.dispBytes
  simp only [Option.map, Option.isSome, Bool.true_or, ↓reduceIte]
  rw [reg4_low_eq, idxReg_low_eq, reg4_bne5_eq, hsc]
  cases h5 : base.isRbpR13 <;>
    simp only [DList.toByteList, DList.push2, DList.push3, ByteList.toListUInt8,
               Bool.not_false, Bool.not_true]
  · rw [modRM_eq_ixcc, sib_eq_ixcc]; rfl
  · rw [modRM_eq_ixcc, sib_eq_ixcc]; rfl

private theorem reg4_rex_eq_ixcc (w r x b : Bit) :
    (SByte.rex w r x b).toUInt8 =
      Encode.rexByte (w == .i) (r == .i) (x == .i) (b == .i) := by
  cases w <;> cases r <;> cases x <;> cases b <;> rfl

private theorem needRex2_eq (r b : Bit) :
    needRex2 r b = ((r == .i) || (b == .i)) := by
  cases r <;> cases b <;> rfl

private theorem needRex3_eq (r x b : Bit) :
    needRex3 r x b = ((r == .i) || (x == .i) || (b == .i)) := by
  cases r <;> cases x <;> cases b <;> rfl

private theorem needRexByte_eq (r b : Bit) (f : Bool) :
    needRexByte r b f = ((r == .i) || (b == .i) || f) := by
  cases r <;> cases b <;> cases f <;> rfl

private theorem emitOptRex_toListUInt8 (need : Bool) (r x b : Bit) (rest : DList) :
    (emitOptRex need r x b rest).toByteList.toListUInt8 =
      (if need then [Encode.rexByte false (r == .i) (x == .i) (b == .i)] else []) ++
        rest.toByteList.toListUInt8 := by
  cases need with
  | false => rfl
  | true =>
    unfold emitOptRex
    rw [DList.toListUInt8_append (DList.isAppend_push _)]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8, reg4_rex_eq_ixcc, ↓reduceIte]
    rfl

private theorem memTail_rexX_none (reg : Nat) (base : Reg4) (disp : Imm32) :
    (Encode.memoryTail reg { base := some base.toGPR, displacement := disp }).rexX = false := by
  unfold Encode.memoryTail; dsimp only
  split <;> rfl

private theorem memTail_rexB_base (reg : Nat) (base : Reg4) (disp : Imm32) :
    (Encode.memoryTail reg { base := some base.toGPR, displacement := disp }).rexB = (base.hi == .i) := by
  unfold Encode.memoryTail; dsimp only
  rw [reg4_ext_eq]; split <;> rfl

private theorem memTail_rexX_idx (reg : Nat) (base : Reg4) (idx : IdxReg) (sc : Scale) :
    (Encode.memoryTail reg { base := some base.toGPR, index := some idx.toIndexReg, scale := sc }).rexX = (idx.hi == .i) := by
  unfold Encode.memoryTail
  simp only [Option.map, Option.isSome, Bool.true_or, ↓reduceIte]
  exact idxReg_ext_eq idx

private theorem memTail_rexB_idx (reg : Nat) (base : Reg4) (idx : IdxReg) (sc : Scale) :
    (Encode.memoryTail reg { base := some base.toGPR, index := some idx.toIndexReg, scale := sc }).rexB = (base.hi == .i) := by
  unfold Encode.memoryTail; dsimp only
  rw [reg4_ext_eq]; split <;> rfl

private theorem sbyte_lit_toUInt8 (h l : Nib) :
    (SByte.mk h l).toUInt8 = UInt8.ofNat (h.toNat * 16 + l.toNat) := rfl

/-- **THEOREM (`encodeInstr_eq_ixcc`):** Every non-label, non-syscall/ud2 `MicroInstr`
emitted by Peano-free `B0Elf.encodeInstrChecked` produces the **exact** byte sequence
computed by `IxCC.X86.Encode.encodeList` for the corresponding typed `IxCC.X86.Op` row! -/
theorem encodeInstr_eq_ixcc (labels : Trie Word32) (pc nextPc : Word32)
    (ins : MicroInstr) (dl : DList) (op : Op) (args : List Arg)
    (he : encodeInstrChecked labels pc ins = some (nextPc, dl))
    (hr : toIxccRow labels pc ins = some (op, args)) :
    dl.toByteList.toListUInt8 = Encode.encodeList op args := by
  cases ins <;> simp only [toIxccRow] at hr <;> simp only [encodeInstrChecked] at he
  · cases hr
  · -- jmp
    rename_i tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at he hr
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push _)]
    simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
               Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
               Encode.tail, Encode.immBytes, ImmKind.bytes,
               Op.jmpRel32, desc, Table.jmpDesc, le_4_word32]
    rfl
  · -- jcc
    rename_i cc tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at he hr
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push2 _ _)]
    cases cc <;>
      simp only [DList.toByteList, DList.push2, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Cond4.jccOp2, Cond4.toCondition, Encode.encodeList, Encode.fields, Encode.rexPrefix,
                 Encode.opcodeBytes, Encode.tail, Encode.immBytes,
                 ImmKind.bytes, Op.jccRel32, desc, Table.jccDesc, Condition.code, le_4_word32] <;> rfl
  · -- call
    rename_i tgt
    cases ht : Trie8.lookup labels tgt <;> simp [ht] at he hr
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push _)]
    simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
               Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
               Encode.tail, Encode.immBytes, ImmKind.bytes,
               Op.callRel32, desc, Table.callDesc, le_4_word32]
    rfl
  · -- ret
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩; rfl
  · -- movRR
    rename_i dst src
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    simp only [DList.toByteList, DList.push3, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
          Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.movDesc, Table.sized,
          Pair2.toNat, LegacyPrefix.bytes, OpMap.bytes]
    rfl
  · -- movImm32
    rename_i dst imm
    rcases hr with ⟨rfl, rfl⟩
    cases dst <;> simp [Reg4.hi] at he <;> rcases he with ⟨_, rfl⟩
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    · rw [DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]; rfl
    all_goals
      rw [DList.toListUInt8_append (DList.isAppend_push _),
          DList.toListUInt8_append (DList.isAppend_push _)]
      simp only [DList.toByteList, DList.push, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_4_word32]
      rfl
  · -- movImm64
    rename_i dst imm
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push2 _ _)]
    cases dst <;>
      simp only [DList.toByteList, DList.push2, DList.pushW64, DList.pushW32, DList.push4, ByteList.toListUInt8,
                 Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
                 Encode.tail, Encode.immBytes, ImmKind.bytes,
                 desc, Table.movDesc, Table.sized, Table.moveImm, le_8_word64] <;> rfl
  · -- push
    rename_i r
    rcases hr with ⟨rfl, rfl⟩
    cases r <;> simp [Reg4.hi] at he <;> rcases he with ⟨_, rfl⟩ <;> rfl
  · -- pop
    rename_i r
    rcases hr with ⟨rfl, rfl⟩
    cases r <;> simp [Reg4.hi] at he <;> rcases he with ⟨_, rfl⟩ <;> rfl
  · -- load64
    rename_i dst base disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push2 _ _), emitMemTail_eq_ixcc]
    simp only [DList.toByteList, DList.push2, ByteList.toListUInt8, reg4_rex_eq_ixcc,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_none, memTail_rexB_base,
          desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    rfl
  · -- store64
    rename_i base src disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push2 _ _), emitMemTail_eq_ixcc]
    simp only [DList.toByteList, DList.push2, ByteList.toListUInt8, reg4_rex_eq_ixcc,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_none, memTail_rexB_base,
          desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    rfl
  · -- load32
    rename_i dst base disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push _),
        emitMemTail_eq_ixcc, needRex2_eq]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_none, memTail_rexB_base,
          desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases dst.hi <;> cases base.hi <;> rfl
  · -- store32
    rename_i base src disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push _),
        emitMemTail_eq_ixcc, needRex2_eq]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_none, memTail_rexB_base,
          desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases src.hi <;> cases base.hi <;> rfl
  · -- load16u
    rename_i dst base disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push2 _ _),
        emitMemTail_eq_ixcc, needRex2_eq]
    simp only [DList.toByteList, DList.push2, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_none, memTail_rexB_base,
          desc, Table.movzxDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases dst.hi <;> cases base.hi <;> rfl
  · -- load8u
    rename_i dst base disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push2 _ _),
        emitMemTail_eq_ixcc, needRex2_eq]
    simp only [DList.toByteList, DList.push2, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_none, memTail_rexB_base,
          desc, Table.movzxDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases dst.hi <;> cases base.hi <;> rfl
  · -- store8
    rename_i base src disp
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push _),
        emitMemTail_eq_ixcc, needRexByte_eq]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, reg4_highByte_eq, memTail_rexX_none, memTail_rexB_base,
          RegOp.highByteCode, desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases src.hi <;> cases base.hi <;> cases src.isHighByte <;> rfl
  · -- load32Idx4
    rename_i dst base idx
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push _),
        emitIdxTail_eq_ixcc dst.lo base idx .four .p2 rfl, needRex3_eq]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_idx, memTail_rexB_idx,
          desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases dst.hi <;> cases idx.hi <;> cases base.hi <;> rfl
  · -- store32Idx4
    rename_i base idx src
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push _),
        emitIdxTail_eq_ixcc src.lo base idx .four .p2 rfl, needRex3_eq]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_idx, memTail_rexB_idx,
          desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases src.hi <;> cases idx.hi <;> cases base.hi <;> rfl
  · -- load8Idx1
    rename_i dst base idx
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push2 _ _),
        emitIdxTail_eq_ixcc dst.lo base idx .one .p0 rfl, needRex3_eq]
    simp only [DList.toByteList, DList.push2, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, memTail_rexX_idx, memTail_rexB_idx,
          desc, Table.movzxDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases dst.hi <;> cases idx.hi <;> cases base.hi <;> rfl
  · -- store8Idx1
    rename_i base idx src
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    have hneed : (match src.isHighByte with | true => true | false => needRex3 src.hi idx.hi base.hi) =
        ((src.hi == .i) || (idx.hi == .i) || (base.hi == .i) || src.isHighByte) := by
      cases src.isHighByte <;> rw [needRex3_eq] <;> simp
    rw [emitOptRex_toListUInt8, DList.toListUInt8_append (DList.isAppend_push _),
        emitIdxTail_eq_ixcc src.lo base idx .one .p0 rfl, hneed]
    simp only [DList.toByteList, DList.push, ByteList.toListUInt8,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes,
          Encode.tail, Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, reg4_highByte_eq, memTail_rexX_idx, memTail_rexB_idx,
          RegOp.highByteCode, desc, Table.movDesc, Table.sized, LegacyPrefix.bytes, OpMap.bytes,
          List.append_nil, List.nil_append, List.cons_append]
    cases src.hi <;> cases idx.hi <;> cases base.hi <;> cases src.isHighByte <;> rfl
  · -- aluRR
    rename_i op dst src
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    cases op <;>
      simp only [DList.toByteList, DList.push3, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
            AluKind.opMR, AluKind.toMnemonic,
            Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
            Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
            Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.arithDesc,
            Table.addArith, Table.orArith, Table.andArith, Table.subArith, Table.xorArith, Table.cmpArith,
            Table.sized, Pair2.toNat, LegacyPrefix.bytes, OpMap.bytes] <;> rfl
  · -- aluImm8
    rename_i op dst imm
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    cases op <;>
      simp only [DList.toByteList, DList.push4, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
            AluKind.digit, AluKind.toMnemonic, ImmKind.bytes, le_1_sbyte,
            Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
            Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
            Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.arithDesc,
            Table.addArith, Table.orArith, Table.andArith, Table.subArith, Table.xorArith, Table.cmpArith,
            Table.sized, Pair2.toNat, Oct.toNat, LegacyPrefix.bytes, OpMap.bytes] <;> rfl
  · -- aluImm32
    rename_i op dst imm
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    rw [DList.toListUInt8_append (DList.isAppend_push3 _ _ _)]
    cases op <;>
      simp only [DList.toByteList, DList.push3, DList.pushW32, DList.push4, ByteList.toListUInt8,
            reg4_rex_eq_ixcc, modRM_eq_ixcc, AluKind.digit, AluKind.toMnemonic, ImmKind.bytes, le_4_word32,
            Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
            Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
            Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.arithDesc,
            Table.addArith, Table.orArith, Table.andArith, Table.subArith, Table.xorArith, Table.cmpArith,
            Table.sized, Table.fullImm, Pair2.toNat, Oct.toNat, LegacyPrefix.bytes, OpMap.bytes] <;> rfl
  · -- testRR
    rename_i a b
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    simp only [DList.toByteList, DList.push3, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
          Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.testDesc, Table.sized,
          Pair2.toNat, LegacyPrefix.bytes, OpMap.bytes]
    rfl
  · -- imulRR
    rename_i dst src
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    simp only [DList.toByteList, DList.push4, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
          Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Encode.regOpCode, Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.imulDesc, Table.sized,
          Pair2.toNat, LegacyPrefix.bytes, OpMap.bytes]
    rfl
  · -- shiftImm8
    rename_i op dst imm
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    cases op <;>
      simp only [DList.toByteList, DList.push4, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
            ShiftKind.digit, ShiftKind.toMnemonic, ImmKind.bytes, le_1_sbyte,
            Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
            Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
            Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.shiftDesc, Table.rotateDesc,
            ShiftOp.digit, RotateOp.digit, Table.sized, Pair2.toNat, Oct.toNat,
            LegacyPrefix.bytes, OpMap.bytes] <;> rfl
  · -- shiftCl
    rename_i op dst
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    cases op <;>
      simp only [DList.toByteList, DList.push3, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
            ShiftKind.digit, ShiftKind.toMnemonic,
            Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
            Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
            Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.shiftDesc, Table.rotateDesc,
            ShiftOp.digit, RotateOp.digit, Table.sized, Pair2.toNat, Oct.toNat,
            LegacyPrefix.bytes, OpMap.bytes] <;> rfl
  · -- negR
    rename_i dst
    rcases he with ⟨_, rfl⟩; rcases hr with ⟨rfl, rfl⟩
    simp only [DList.toByteList, DList.push3, ByteList.toListUInt8, reg4_rex_eq_ixcc, modRM_eq_ixcc,
          Encode.encodeList, Encode.fields, Encode.rexPrefix, Encode.opcodeBytes, Encode.tail,
          Encode.rmTail, Encode.regField, Encode.immBytes, Encode.rexR, Encode.byteForce,
          Option.any, reg4_low_eq, reg4_ext_eq, desc, Table.negDesc, Table.sized,
          Pair2.toNat, Oct.toNat, LegacyPrefix.bytes, OpMap.bytes]
    rfl
  · cases hr
  · cases hr

/-! ### Exact Static ELF64 Header Agreement with `IxCC.X86.Exe` -/

theorem elfHeader_eq_ixcc :
    elfHeader.toByteList.toListUInt8 =
      IxCC.X86.Exe.headerBytesFor 3
        { noteOffset := 0, noteSize := 0, textOffset := 0, textSize := 0,
          dataOffset := 0, dataSize := 0, shellOffset := 232, shellSize := 0 } := by
  rfl

private theorem exe_le64_eq_leNat (n : Nat) :
    IxCC.X86.Exe.le64 n = Encode.leNat 8 n := by
  change [UInt8.ofNat (n / 1), UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536),
          UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 4294967296),
          UInt8.ofNat (n / 1099511627776), UInt8.ofNat (n / 281474976710656),
          UInt8.ofNat (n / 72057594037927936)] =
         [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 256 / 256),
          UInt8.ofNat (n / 256 / 256 / 256), UInt8.ofNat (n / 256 / 256 / 256 / 256),
          UInt8.ofNat (n / 256 / 256 / 256 / 256 / 256),
          UInt8.ofNat (n / 256 / 256 / 256 / 256 / 256 / 256),
          UInt8.ofNat (n / 256 / 256 / 256 / 256 / 256 / 256 / 256)]
  simp only [Nat.div_div_eq_div_mul, Nat.div_one]

private theorem isAppend_pushW32 (w : Word32) : DList.IsAppend (DList.pushW32 w) :=
  DList.isAppend_push4 _ _ _ _

private theorem isAppend_pushW64 (w : Word64) : DList.IsAppend (DList.pushW64 w) :=
  DList.isAppend_append (isAppend_pushW32 w.lo) (isAppend_pushW32 w.hi)

private theorem isAppend_programHeader (pType pFlags : Word32) (pOffset pAddr pFileSz pMemSz pAlign : Word64) :
    DList.IsAppend (programHeader pType pFlags pOffset pAddr pFileSz pMemSz pAlign) :=
  DList.isAppend_append (isAppend_pushW32 pType) <|
  DList.isAppend_append (isAppend_pushW32 pFlags) <|
  DList.isAppend_append (isAppend_pushW64 pOffset) <|
  DList.isAppend_append (isAppend_pushW64 pAddr) <|
  DList.isAppend_append (isAppend_pushW64 pAddr) <|
  DList.isAppend_append (isAppend_pushW64 pFileSz) <|
  DList.isAppend_append (isAppend_pushW64 pMemSz) (isAppend_pushW64 pAlign)

private theorem programHeader_toListUInt8 (pType pFlags : Word32) (pOffset pAddr pFileSz pMemSz pAlign : Word64) :
    (programHeader pType pFlags pOffset pAddr pFileSz pMemSz pAlign).toByteList.toListUInt8 =
      (DList.pushW32 pType).toByteList.toListUInt8 ++
      (DList.pushW32 pFlags).toByteList.toListUInt8 ++
      (DList.pushW64 pOffset).toByteList.toListUInt8 ++
      (DList.pushW64 pAddr).toByteList.toListUInt8 ++
      (DList.pushW64 pAddr).toByteList.toListUInt8 ++
      (DList.pushW64 pFileSz).toByteList.toListUInt8 ++
      (DList.pushW64 pMemSz).toByteList.toListUInt8 ++
      (DList.pushW64 pAlign).toByteList.toListUInt8 := by
  unfold programHeader
  rw [DList.toListUInt8_append (isAppend_pushW32 _),
      DList.toListUInt8_append (isAppend_pushW32 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _)]
  simp only [List.append_assoc]

theorem programHeaders_eq_ixcc (fileSz : Word32) :
    (programHeaders fileSz).toByteList.toListUInt8 =
      [(1, 5, 0, 0x400000, fileSz.toNat, fileSz.toNat, 0x1000),
       (1, 6, 0, 0x600000, 0, 0x400000, 0x1000),
       (0x6474e551, 6, 0, 0, 0, 0, 16)].flatMap IxCC.X86.Exe.programHeaderBytes := by
  have hz : Word32.zero.toNat = 0 := rfl
  have hwn : (Word64.ofWord32 fileSz).toNat = fileSz.toNat := by
    unfold Word64.ofWord32 Word64.toNat
    dsimp only
    rw [hz, Nat.zero_mul, Nat.add_zero]
  have hle8 : (DList.pushW64 (Word64.ofWord32 fileSz)).toByteList.toListUInt8 =
      IxCC.X86.Exe.le64 fileSz.toNat := by
    rw [exe_le64_eq_leNat, ← hwn, leNat_8_word64]
    rfl
  unfold programHeaders
  rw [DList.toListUInt8_append (isAppend_programHeader _ _ _ _ _ _ _),
      DList.toListUInt8_append (isAppend_programHeader _ _ _ _ _ _ _)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h1 : (programHeader (Word32.ofSByte ⟨.x0, .x1⟩) (Word32.ofSByte ⟨.x0, .x5⟩)
              Word64.zero (Word64.ofWord32 fileBaseW32) (Word64.ofWord32 fileSz)
              (Word64.ofWord32 fileSz) (Word64.ofWord32 pageAlignW32)).toByteList.toListUInt8 =
            IxCC.X86.Exe.programHeaderBytes (1, 5, 0, 0x400000, fileSz.toNat, fileSz.toNat, 0x1000) := by
    rw [programHeader_toListUInt8, hle8]
    unfold IxCC.X86.Exe.programHeaderBytes
    have ha : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x1⟩)).toByteList.toListUInt8 = IxCC.X86.Exe.le32 1 := rfl
    have hb : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x5⟩)).toByteList.toListUInt8 = IxCC.X86.Exe.le32 5 := rfl
    have hc : (DList.pushW64 Word64.zero).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0 := rfl
    have hd : (DList.pushW64 (Word64.ofWord32 fileBaseW32)).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0x400000 := rfl
    have he : (DList.pushW64 (Word64.ofWord32 pageAlignW32)).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0x1000 := rfl
    rw [ha, hb, hc, hd, he]
  have h2 : (programHeader (Word32.ofSByte ⟨.x0, .x1⟩) (Word32.ofSByte ⟨.x0, .x6⟩)
              Word64.zero (Word64.ofWord32 bssBaseW32) Word64.zero
              (Word64.ofWord32 bssSizeW32) (Word64.ofWord32 pageAlignW32)).toByteList.toListUInt8 =
            IxCC.X86.Exe.programHeaderBytes (1, 6, 0, 0x600000, 0, 0x400000, 0x1000) := by
    rw [programHeader_toListUInt8]
    unfold IxCC.X86.Exe.programHeaderBytes
    have ha : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x1⟩)).toByteList.toListUInt8 = IxCC.X86.Exe.le32 1 := rfl
    have hb : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x6⟩)).toByteList.toListUInt8 = IxCC.X86.Exe.le32 6 := rfl
    have hc : (DList.pushW64 Word64.zero).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0 := rfl
    have hd : (DList.pushW64 (Word64.ofWord32 bssBaseW32)).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0x600000 := rfl
    have he : (DList.pushW64 (Word64.ofWord32 bssSizeW32)).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0x400000 := rfl
    have hf : (DList.pushW64 (Word64.ofWord32 pageAlignW32)).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0x1000 := rfl
    rw [ha, hb, hc, hd, he, hf]
  have h3 : (programHeader ⟨⟨.x5, .x1⟩, ⟨.xE, .x5⟩, ⟨.x7, .x4⟩, ⟨.x6, .x4⟩⟩ (Word32.ofSByte ⟨.x0, .x6⟩)
              Word64.zero Word64.zero Word64.zero Word64.zero (Word64.ofSByte ⟨.x1, .x0⟩)).toByteList.toListUInt8 =
            IxCC.X86.Exe.programHeaderBytes (0x6474e551, 6, 0, 0, 0, 0, 16) := by
    rw [programHeader_toListUInt8]
    unfold IxCC.X86.Exe.programHeaderBytes
    have ha : (DList.pushW32 ⟨⟨.x5, .x1⟩, ⟨.xE, .x5⟩, ⟨.x7, .x4⟩, ⟨.x6, .x4⟩⟩).toByteList.toListUInt8 =
        IxCC.X86.Exe.le32 0x6474e551 := rfl
    have hb : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x6⟩)).toByteList.toListUInt8 = IxCC.X86.Exe.le32 6 := rfl
    have hc : (DList.pushW64 Word64.zero).toByteList.toListUInt8 = IxCC.X86.Exe.le64 0 := rfl
    have hd : (DList.pushW64 (Word64.ofSByte ⟨.x1, .x0⟩)).toByteList.toListUInt8 = IxCC.X86.Exe.le64 16 := rfl
    rw [ha, hb, hc, hd]
  rw [h1, h2, h3]

theorem elfHeader_length : elfHeader.toByteList.length = 64 := rfl

theorem programHeaders_length (fileSz : Word32) :
    (programHeaders fileSz).toByteList.length = 168 := by
  have h := congrArg List.length (programHeaders_eq_ixcc fileSz)
  rw [ByteList.length_toListUInt8] at h
  rw [h]
  simp [List.flatMap, IxCC.X86.Exe.programHeaderBytes, IxCC.X86.Exe.le32, IxCC.X86.Exe.le64]

theorem elfHeaderTree_eq_dlist :
    elfHeaderTree.toListUInt8 = elfHeader.toByteList.toListUInt8 := rfl

theorem elfHeaderTree_eq_ixcc :
    elfHeaderTree.toListUInt8 =
      IxCC.X86.Exe.headerBytesFor 3
        { noteOffset := 0, noteSize := 0, textOffset := 0, textSize := 0,
          dataOffset := 0, dataSize := 0, shellOffset := 232, shellSize := 0 } := rfl

private theorem programHeaderTree_eq_dlist (pType pFlags : Word32)
    (pOffset pAddr pFileSz pMemSz pAlign : Word64) :
    (programHeaderTree pType pFlags pOffset pAddr pFileSz pMemSz pAlign).toListUInt8 =
      (programHeader pType pFlags pOffset pAddr pFileSz pMemSz pAlign).toByteList.toListUInt8 := by
  unfold programHeaderTree
  simp only [ByteTree.toListUInt8]
  rw [programHeader_toListUInt8]
  rw [DList.toListUInt8_append (isAppend_pushW32 _),
      DList.toListUInt8_append (isAppend_pushW32 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _),
      DList.toListUInt8_append (isAppend_pushW64 _)]
  simp only [List.append_assoc]

theorem programHeadersTree_eq_dlist (fileSz : Word32) :
    (programHeadersTree fileSz).toListUInt8 = (programHeaders fileSz).toByteList.toListUInt8 := by
  unfold programHeadersTree programHeaders
  rw [DList.toListUInt8_append (isAppend_programHeader _ _ _ _ _ _ _),
      DList.toListUInt8_append (isAppend_programHeader _ _ _ _ _ _ _)]
  simp only [ByteTree.toListUInt8, programHeaderTree_eq_dlist]

theorem programHeadersTree_eq_ixcc (fileSz : Word32) :
    (programHeadersTree fileSz).toListUInt8 =
      [(1, 5, 0, 0x400000, fileSz.toNat, fileSz.toNat, 0x1000),
       (1, 6, 0, 0x600000, 0, 0x400000, 0x1000),
       (0x6474e551, 6, 0, 0, 0, 0, 16)].flatMap IxCC.X86.Exe.programHeaderBytes := by
  rw [programHeadersTree_eq_dlist, programHeaders_eq_ixcc]

theorem emitStaticElfChecked_eq_total {prog : MicroProg} {elf : ByteTree}
    (h : emitStaticElfChecked prog = some elf) :
    emitStaticElf prog = elf := by
  unfold emitStaticElf
  rw [h]

theorem emitStaticElf_ne_empty_some {prog : MicroProg} {elf : ByteTree}
    (h : emitStaticElf prog = elf) (hne : elf ≠ ByteTree.empty) :
    emitStaticElfChecked prog = some elf := by
  unfold emitStaticElf at h
  cases hc : emitStaticElfChecked prog with
  | none =>
    rw [hc] at h
    exact absurd h.symm hne
  | some bs =>
    rw [hc] at h
    exact congrArg Option.some h

theorem emitStaticElfChecked_headers_eq_ixcc {prog : MicroProg} {elf : ByteTree}
    (h : emitStaticElfChecked prog = some elf) :
    let (textSz, labels) := measureProg prog Word32.zero Trie8.empty
    let fileSz := Word32.add hdrBytesW32 textSz
    ∃ endPc textBytes,
      emitProgChecked labels Word32.zero prog = some (endPc, textBytes) ∧
      elf.toListUInt8 =
        IxCC.X86.Exe.headerBytesFor 3
          { noteOffset := 0, noteSize := 0, textOffset := 0, textSize := 0,
            dataOffset := 0, dataSize := 0, shellOffset := 232, shellSize := 0 } ++
        [(1, 5, 0, 0x400000, fileSz.toNat, fileSz.toNat, 0x1000),
         (1, 6, 0, 0x600000, 0, 0x400000, 0x1000),
         (0x6474e551, 6, 0, 0, 0, 0, 16)].flatMap IxCC.X86.Exe.programHeaderBytes ++
        textBytes.toListUInt8 := by
  unfold emitStaticElfChecked at h
  dsimp only at h ⊢
  generalize hm : measureProg prog Word32.zero Trie8.empty = m at h ⊢
  rcases m with ⟨textSz, labels⟩
  dsimp only at h ⊢
  rw [Word32.force_eq] at h
  cases he : emitProgChecked labels Word32.zero prog with
  | none => simp [he] at h
  | some p =>
    rcases p with ⟨endPc, textBytes⟩
    simp only [he, Option.some.injEq] at h
    subst h
    refine ⟨endPc, textBytes, rfl, ?_⟩
    simp only [ByteTree.toListUInt8, elfHeaderTree_eq_ixcc, programHeadersTree_eq_ixcc]

end Bridge

end IxCC.Bootstrap.B0Elf
