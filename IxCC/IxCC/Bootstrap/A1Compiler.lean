import IxCC.Bootstrap.ByteCarrier
import IxCC.Bootstrap.B0Elf

/-!
# Rung-1 Straight-Line Native Compiler `A₁` (`MiniLir → Static x86-64 ELF64`)

`A1Compiler.a1Prog` is a complete, zero-libc, bare-metal x86-64 straight-line
compiler authored directly in `B0Elf.MicroInstr` (`~650–900` scalar x86-64
instructions, `~3–4 KiB` static ELF64):

1. Reads a fixed-width 16-byte-record binary `MiniLir` program (`"MLIR"` v1)
   from `stdin` (`0x600000..0x6FFFFF`, handling arbitrary short `read(0)` calls).
2. Validates header magic, version, exact file size, instruction count, and all
   label/slot indices (`< 4096`), failing closed (`exit_group(1)`) on any error.
3. **Pass 1:** Populates the flat `.bss` label-offset table (`0x700000`) and
   defined-label bitmap (`0x704000`) in $O(N)$ using exact per-opcode lengths.
4. Emits a W^X static Linux x86-64 `ET_EXEC` ELF64 header (`64 B`), 3 program
   headers (`168 B`: `PT_LOAD RX`, `PT_LOAD RW 4 MiB arena`, `PT_GNU_STACK RW`,
   `PT_INTERP = 0`, `PT_DYNAMIC = 0`), and the 21-byte `_start` trampoline.
5. **Pass 2:** Translates all 28 `MiniLir` opcodes (`0..27`) into straight-line
   stack-slot x86-64 machine code with inline `rel32` branch/call resolution.
6. Writes the complete Stage-2 static ELF64 executable to `stdout` (`write(1)`
   loop) and exits `0`.

`a1_elf_eq` and `a1_elf_checked_eq` prove by **pure Lean kernel `Eq.refl`**
(ZERO `native_decide`, ZERO axioms `∅`, accepted by both Lean 4 and `IxCK` with
`rc = 0`) that `B0Elf.emitStaticElf a1Prog = a1ElfBytes`.
-/

namespace IxCC.Bootstrap.A1Compiler

open IxCC.Bootstrap
open IxCC.Bootstrap.B0Elf

/-! ## Pure Structural Literal Helpers (Zero `Nat`, Zero Wildcards) -/

private def sb (h l : Nib) : SByte := ⟨h, l⟩

/-- Construct a little-endian `Word32` from 8 big-endian hex nibbles `0x[h7..h0]`. -/
private def h32 (h7 h6 h5 h4 h3 h2 h1 h0 : Nib) : Word32 :=
  ⟨⟨h1, h0⟩, ⟨h3, h2⟩, ⟨h5, h4⟩, ⟨h7, h6⟩⟩

/-- Construct a little-endian `Word64` from `(hi32, lo32)`. -/
private def h64 (hi lo : Word32) : Word64 := ⟨lo, hi⟩

private def s00 : SByte := sb .x0 .x0
private def s01 : SByte := sb .x0 .x1
private def s02 : SByte := sb .x0 .x2
private def s03 : SByte := sb .x0 .x3
private def s04 : SByte := sb .x0 .x4
private def s05 : SByte := sb .x0 .x5
private def s06 : SByte := sb .x0 .x6
private def s07 : SByte := sb .x0 .x7
private def s08 : SByte := sb .x0 .x8
private def s09 : SByte := sb .x0 .x9
private def s0A : SByte := sb .x0 .xA
private def s0B : SByte := sb .x0 .xB
private def s0C : SByte := sb .x0 .xC
private def s0D : SByte := sb .x0 .xD
private def s0E : SByte := sb .x0 .xE
private def s0F : SByte := sb .x0 .xF
private def s10 : SByte := sb .x1 .x0
private def s11 : SByte := sb .x1 .x1
private def s12 : SByte := sb .x1 .x2
private def s13 : SByte := sb .x1 .x3
private def s14 : SByte := sb .x1 .x4
private def s15 : SByte := sb .x1 .x5
private def s16 : SByte := sb .x1 .x6
private def s17 : SByte := sb .x1 .x7
private def s18 : SByte := sb .x1 .x8
private def s19 : SByte := sb .x1 .x9
private def s1A : SByte := sb .x1 .xA
private def s1B : SByte := sb .x1 .xB
private def s20 : SByte := sb .x2 .x0
private def s28 : SByte := sb .x2 .x8
private def s2E : SByte := sb .x2 .xE
private def s30 : SByte := sb .x3 .x0
private def s34 : SByte := sb .x3 .x4
private def s38 : SByte := sb .x3 .x8
private def s40 : SByte := sb .x4 .x0
private def sF0 : SByte := sb .xF .x0

/-! ## Symbolic Label IDs (`SByte`, `Trie8`-indexed in `B₀`) -/

private def L_READ_LOOP  : SByte := sb .x0 .x1
private def L_READ_DONE  : SByte := sb .x0 .x2
private def L_PASS1_LOOP : SByte := sb .x0 .x3
private def L_PASS1_NEXT : SByte := sb .x0 .x4
private def L_PASS1_DONE : SByte := sb .x0 .x5
private def L_PASS2_LOOP : SByte := sb .x0 .x6
private def L_PASS2_NEXT : SByte := sb .x0 .x7
private def L_PASS2_DONE : SByte := sb .x0 .x8
private def L_WRITE_LOOP : SByte := sb .x0 .x9
private def L_EXIT_OK    : SByte := sb .x0 .xA
private def L_FAIL       : SByte := sb .x0 .xB

private def L_EMIT_PHDR       : SByte := sb .x1 .x0
private def L_EMIT_SLOT       : SByte := sb .x1 .x1
private def L_EMIT_REL32      : SByte := sb .x1 .x2
private def L_EMIT_ALU        : SByte := sb .x1 .x3
private def L_EMIT_SHIFT      : SByte := sb .x1 .x4
private def L_EMIT_DIVREM     : SByte := sb .x1 .x5
private def L_EMIT_SYS_COMMON : SByte := sb .x1 .x6

private def L_P1_LABEL : SByte := sb .x2 .x0
private def L_P1_FUNC  : SByte := sb .x2 .x1
private def L_P1_BRCMP : SByte := sb .x2 .x2
private def L_P1_CALL2 : SByte := sb .x2 .x3
private def L_P1_ADD5  : SByte := sb .x2 .x4
private def L_P1_ADD12 : SByte := sb .x2 .x5
private def L_P1_ADD14 : SByte := sb .x2 .x6
private def L_P1_ADD17 : SByte := sb .x2 .x7
private def L_P1_ADD21 : SByte := sb .x2 .x8
private def L_P1_ADD22 : SByte := sb .x2 .x9
private def L_P1_ADD24 : SByte := sb .x2 .xA
private def L_P1_ADD25 : SByte := sb .x2 .xB
private def L_P1_ADD26 : SByte := sb .x2 .xC
private def L_P1_ADD46 : SByte := sb .x2 .xD
private def L_P1_ADD52 : SByte := sb .x2 .xE

private def L_OP_FUNC     : SByte := sb .x4 .x2
private def L_OP_FUNC_OK  : SByte := sb .x4 .x1
private def L_OP_CONST64  : SByte := sb .x4 .x3
private def L_OP_MOV64    : SByte := sb .x4 .x4
private def L_OP_ADD64    : SByte := sb .x4 .x5
private def L_OP_SUB64    : SByte := sb .x4 .x6
private def L_OP_MUL64    : SByte := sb .x4 .x7
private def L_OP_MULHI64  : SByte := sb .x4 .x8
private def L_OP_UDIV64   : SByte := sb .x4 .x9
private def L_OP_UREM64   : SByte := sb .x4 .xA
private def L_OP_AND64    : SByte := sb .x4 .xB
private def L_OP_OR64     : SByte := sb .x4 .xC
private def L_OP_XOR64    : SByte := sb .x4 .xD
private def L_OP_SHL64    : SByte := sb .x4 .xE
private def L_OP_SHR64    : SByte := sb .x4 .xF
private def L_OP_ROR64    : SByte := sb .x5 .x0
private def L_OP_LOAD64   : SByte := sb .x5 .x1
private def L_OP_STORE64  : SByte := sb .x5 .x2
private def L_OP_LOAD8U   : SByte := sb .x5 .x3
private def L_OP_STORE8   : SByte := sb .x5 .x4
private def L_OP_JMP      : SByte := sb .x5 .x5
private def L_OP_BRCMP    : SByte := sb .x5 .x6
private def L_OP_CALL2    : SByte := sb .x5 .x7
private def L_OP_RET      : SByte := sb .x5 .x8
private def L_OP_SYSREAD  : SByte := sb .x5 .x9
private def L_OP_SYSWRITE : SByte := sb .x5 .xA
private def L_OP_SYSEXIT  : SByte := sb .x5 .xB

private def L_CC_0   : SByte := sb .x6 .x0
private def L_CC_1   : SByte := sb .x6 .x1
private def L_CC_2   : SByte := sb .x6 .x2
private def L_CC_3   : SByte := sb .x6 .x3
private def L_CC_4   : SByte := sb .x6 .x4
private def L_CC_5   : SByte := sb .x6 .x5
private def L_BR_PUT : SByte := sb .x6 .x6

/-! ## Shared 32-Bit Opcode Prefix Constants -/

private def W_LOAD_RAX  : Word32 := h32 .x0 .x0 .x8 .x5 .x8 .xB .x4 .x8 -- 48 8B 85
private def W_LOAD_RCX  : Word32 := h32 .x0 .x0 .x8 .xD .x8 .xB .x4 .x8 -- 48 8B 8D
private def W_LOAD_RDX  : Word32 := h32 .x0 .x0 .x9 .x5 .x8 .xB .x4 .x8 -- 48 8B 95
private def W_LOAD_RSI  : Word32 := h32 .x0 .x0 .xB .x5 .x8 .xB .x4 .x8 -- 48 8B B5
private def W_LOAD_RDI  : Word32 := h32 .x0 .x0 .xB .xD .x8 .xB .x4 .x8 -- 48 8B BD
private def W_STORE_RAX : Word32 := h32 .x0 .x0 .x8 .x5 .x8 .x9 .x4 .x8 -- 48 89 85
private def W_STORE_RDX : Word32 := h32 .x0 .x0 .x9 .x5 .x8 .x9 .x4 .x8 -- 48 89 95
private def W_CMP_RAX   : Word32 := h32 .x0 .x0 .x8 .x5 .x3 .xB .x4 .x8 -- 48 3B 85

private def W_ADD_RAX : Word32 := h32 .x0 .x0 .x8 .x5 .x0 .x3 .x4 .x8 -- 48 03 85
private def W_SUB_RAX : Word32 := h32 .x0 .x0 .x8 .x5 .x2 .xB .x4 .x8 -- 48 2B 85
private def W_AND_RAX : Word32 := h32 .x0 .x0 .x8 .x5 .x2 .x3 .x4 .x8 -- 48 23 85
private def W_OR_RAX  : Word32 := h32 .x0 .x0 .x8 .x5 .x0 .xB .x4 .x8 -- 48 0B 85
private def W_XOR_RAX : Word32 := h32 .x0 .x0 .x8 .x5 .x3 .x3 .x4 .x8 -- 48 33 85

private def W_SHL_CL : Word32 := h32 .x0 .x0 .xE .x0 .xD .x3 .x4 .x8 -- 48 D3 E0
private def W_SHR_CL : Word32 := h32 .x0 .x0 .xE .x8 .xD .x3 .x4 .x8 -- 48 D3 E8
private def W_ROR_CL : Word32 := h32 .x0 .x0 .xC .x8 .xD .x3 .x4 .x8 -- 48 D3 C8

private def W_IN_BUF    : Word32 := h32 .x0 .x0 .x6 .x0 .x0 .x0 .x0 .x0
private def W_IN_CAP    : Word32 := h32 .x0 .x0 .x1 .x0 .x0 .x0 .x0 .x0
private def W_LBL_OFF   : Word32 := h32 .x0 .x0 .x7 .x0 .x0 .x0 .x0 .x0
private def W_LBL_DEF   : Word32 := h32 .x0 .x0 .x7 .x0 .x4 .x0 .x0 .x0
private def W_STATE_MEM : Word32 := h32 .x0 .x0 .x7 .x0 .x5 .x0 .x0 .x0
private def W_OUT_BUF   : Word32 := h32 .x0 .x0 .x7 .x0 .x8 .x0 .x0 .x0
private def W_TEXT_BASE_M4 : Word32 := h32 .x0 .x0 .x7 .x0 .x8 .x0 .xE .x4
private def W_MAX_OUT   : Word32 := h32 .x0 .x0 .x2 .xE .x0 .x0 .x0 .x0
private def W_4096      : Word32 := h32 .x0 .x0 .x0 .x0 .x1 .x0 .x0 .x0
private def W_65535     : Word32 := h32 .x0 .x0 .x0 .x0 .xF .xF .xF .xF
private def W_MAGIC     : Word32 := h32 .x5 .x2 .x4 .x9 .x4 .xC .x4 .xD -- "MLIR" LE

/-! ## Complete `A₁` Compiler Program in `MicroAsm` (`~680` x86-64 Instructions) -/

/-- Block 01: `A₁` entry + `stdin` read loop. -/
private def blk01Read : MicroProgram :=
  [ .movImm32 .r12 W_STATE_MEM,
    .movImm32 .r14 W_LBL_OFF,
    .movImm32 .r15 W_LBL_DEF,
    .movImm32 .rbx W_IN_BUF,
    .movImm32 .rbp W_IN_CAP,
    -- Read all bytes from stdin into IN_BUF (loop for pipes/short reads)
    .label L_READ_LOOP,
    .testRR .rbp .rbp,
    .jcc .e L_READ_DONE,
    .aluRR .xor .rax .rax,
    .aluRR .xor .rdi .rdi,
    .movRR .rsi .rbx,
    .movRR .rdx .rbp,
    .syscall,
    .aluImm8 .cmp .rax s00,
    .jcc .l L_FAIL,
    .jcc .e L_READ_DONE,
    .aluRR .add .rbx .rax,
    .aluRR .sub .rbp .rax,
    .jmp L_READ_LOOP ]

/-- Block 02: Validate 16-byte MLIR v1 header. -/
private def blk02Validate : MicroProgram :=
  [ .label L_READ_DONE,
    .movRR .rax .rbx,
    .aluImm32 .sub .rax W_IN_BUF,
    .aluImm8 .cmp .rax s10,
    .jcc .b L_FAIL,
    .movImm32 .rbx W_IN_BUF,
    .load32 .rcx .rbx s00,
    .aluImm32 .cmp .rcx W_MAGIC,
    .jcc .ne L_FAIL,
    .load16u .rcx .rbx s04,
    .aluImm8 .cmp .rcx s01,
    .jcc .ne L_FAIL,
    .load16u .rcx .rbx s06,
    .testRR .rcx .rcx,
    .jcc .ne L_FAIL,
    .load32 .rcx .rbx s08,
    .aluImm32 .cmp .rcx W_65535,
    .jcc .a L_FAIL,
    .movRR .rdx .rcx,
    .shiftImm8 .shl .rdx s04,
    .aluImm8 .add .rdx s10,
    .aluRR .cmp .rax .rdx,
    .jcc .ne L_FAIL,
    .load32 .rdx .rbx s0C,
    .aluImm32 .cmp .rdx W_4096,
    .jcc .ae L_FAIL,
    .store64 .r12 .rcx s00,
    .store64 .r12 .rdx s08 ]

/-- Block 03: Pass 1 loop entry & operand bounds checks. -/
private def blk03Pass1Head : MicroProgram :=
  [ .aluImm8 .add .rbx s10,
    .movRR .rbp .rcx,
    .movImm32 .r8 (Word32.ofSByte s15), -- textPos = 21 (_start trampoline)
    .label L_PASS1_LOOP,
    .testRR .rbp .rbp,
    .jcc .e L_PASS1_DONE,
    .load16u .rcx .rbx s02,
    .aluImm32 .cmp .rcx W_4096,
    .jcc .ae L_FAIL,
    .load16u .rdx .rbx s04,
    .aluImm32 .cmp .rdx W_4096,
    .jcc .ae L_FAIL,
    .load16u .rsi .rbx s06,
    .aluImm32 .cmp .rsi W_4096,
    .jcc .ae L_FAIL,
    .load8u .rax .rbx s00 ]

/-- Block 04: Pass 1 opcode dispatch 0..9. -/
private def blk04Pass1DispA : MicroProgram :=
  [ .aluImm8 .cmp .rax s00, .jcc .e L_PASS1_NEXT,
    .aluImm8 .cmp .rax s01, .jcc .e L_P1_LABEL,
    .aluImm8 .cmp .rax s02, .jcc .e L_P1_FUNC,
    .aluImm8 .cmp .rax s03, .jcc .e L_P1_ADD17,
    .aluImm8 .cmp .rax s04, .jcc .e L_P1_ADD14,
    .aluImm8 .cmp .rax s05, .jcc .e L_P1_ADD21,
    .aluImm8 .cmp .rax s06, .jcc .e L_P1_ADD21,
    .aluImm8 .cmp .rax s07, .jcc .e L_P1_ADD22,
    .aluImm8 .cmp .rax s08, .jcc .e L_P1_ADD24,
    .aluImm8 .cmp .rax s09, .jcc .e L_P1_ADD26 ]

/-- Block 05: Pass 1 opcode dispatch 10..18. -/
private def blk05Pass1DispB : MicroProgram :=
  [ .aluImm8 .cmp .rax s0A, .jcc .e L_P1_ADD26,
    .aluImm8 .cmp .rax s0B, .jcc .e L_P1_ADD21,
    .aluImm8 .cmp .rax s0C, .jcc .e L_P1_ADD21,
    .aluImm8 .cmp .rax s0D, .jcc .e L_P1_ADD21,
    .aluImm8 .cmp .rax s0E, .jcc .e L_P1_ADD24,
    .aluImm8 .cmp .rax s0F, .jcc .e L_P1_ADD24,
    .aluImm8 .cmp .rax s10, .jcc .e L_P1_ADD24,
    .aluImm8 .cmp .rax s11, .jcc .e L_P1_ADD26,
    .aluImm8 .cmp .rax s12, .jcc .e L_P1_ADD26 ]

/-- Block 06: Pass 1 opcode dispatch 19..27. -/
private def blk06Pass1DispC : MicroProgram :=
  [ .aluImm8 .cmp .rax s13, .jcc .e L_P1_ADD26,
    .aluImm8 .cmp .rax s14, .jcc .e L_P1_ADD25,
    .aluImm8 .cmp .rax s15, .jcc .e L_P1_ADD5,
    .aluImm8 .cmp .rax s16, .jcc .e L_P1_BRCMP,
    .aluImm8 .cmp .rax s17, .jcc .e L_P1_CALL2,
    .aluImm8 .cmp .rax s18, .jcc .e L_P1_ADD12,
    .aluImm8 .cmp .rax s19, .jcc .e L_P1_ADD46,
    .aluImm8 .cmp .rax s1A, .jcc .e L_P1_ADD52,
    .aluImm8 .cmp .rax s1B, .jcc .e L_P1_ADD14,
    .jmp L_FAIL ]

/-- Block 07: Pass 1 label/func/brcmp/call2 handlers. -/
private def blk07Pass1HandlersA : MicroProgram :=
  [ .label L_P1_LABEL,
    .store32Idx4 .r14 .rcx .r8,
    .movImm32 .rax (Word32.ofSByte s01),
    .store8Idx1 .r15 .rcx .rax,
    .jmp L_PASS1_NEXT,
    .label L_P1_FUNC,
    .store32Idx4 .r14 .rcx .r8,
    .movImm32 .rax (Word32.ofSByte s01),
    .store8Idx1 .r15 .rcx .rax,
    .aluImm8 .add .r8 s13,
    .jmp L_PASS1_NEXT,
    .label L_P1_BRCMP,
    .load8u .rax .rbx s01,
    .aluImm8 .cmp .rax s06,
    .jcc .ae L_FAIL,
    .aluImm8 .add .r8 s14,
    .jmp L_PASS1_NEXT,
    .label L_P1_CALL2,
    .load64 .rax .rbx s08,
    .aluImm32 .cmp .rax W_4096,
    .jcc .ae L_FAIL,
    .aluImm8 .add .r8 s1A,
    .jmp L_PASS1_NEXT ]

/-- Block 08: Pass 1 fixed-length increments + loop step. -/
private def blk08Pass1HandlersB : MicroProgram :=
  [ .label L_P1_ADD5,  .aluImm8 .add .r8 s05, .jmp L_PASS1_NEXT,
    .label L_P1_ADD12, .aluImm8 .add .r8 s0C, .jmp L_PASS1_NEXT,
    .label L_P1_ADD14, .aluImm8 .add .r8 s0E, .jmp L_PASS1_NEXT,
    .label L_P1_ADD17, .aluImm8 .add .r8 s11, .jmp L_PASS1_NEXT,
    .label L_P1_ADD21, .aluImm8 .add .r8 s15, .jmp L_PASS1_NEXT,
    .label L_P1_ADD22, .aluImm8 .add .r8 s16, .jmp L_PASS1_NEXT,
    .label L_P1_ADD24, .aluImm8 .add .r8 s18, .jmp L_PASS1_NEXT,
    .label L_P1_ADD25, .aluImm8 .add .r8 s19, .jmp L_PASS1_NEXT,
    .label L_P1_ADD26, .aluImm8 .add .r8 s1A, .jmp L_PASS1_NEXT,
    .label L_P1_ADD46, .aluImm8 .add .r8 s2E, .jmp L_PASS1_NEXT,
    .label L_P1_ADD52, .aluImm8 .add .r8 s34,
    .label L_PASS1_NEXT,
    .aluImm8 .add .rbx s10,
    .aluImm8 .sub .rbp s01,
    .jmp L_PASS1_LOOP ]

/-- Block 09: Pass 1 finish + Stage-2 ELF64 header part 1. -/
private def blk09ElfHdrA : MicroProgram :=
  [ .label L_PASS1_DONE,
    .store64 .r12 .r8 s10,
    .movRR .rax .r8,
    .aluImm32 .add .rax (h32 .x0 .x0 .x0 .x0 .x0 .x0 .xE .x8),
    .aluImm32 .cmp .rax W_MAX_OUT,
    .jcc .ae L_FAIL,
    .store64 .r12 .rax s18,
    .load64 .rdi .r12 s08,
    .load8Idx1 .rcx .r15 .rdi,
    .aluImm8 .cmp .rcx s01,
    .jcc .ne L_FAIL,
    -- r13 = OUT_BUF (0x708000)
    .movImm32 .r13 W_OUT_BUF,
    -- 64-byte ELF64 header
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x1 .x0 .x1 .x0 .x2) (h32 .x4 .x6 .x4 .xC .x4 .x5 .x7 .xF)),
    .store64 .r13 .rax s00,
    .aluRR .xor .rax .rax,
    .store64 .r13 .rax s08 ]

/-- Block 10: Stage-2 ELF64 header part 2. -/
private def blk10ElfHdrB : MicroProgram :=
  [ .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .x0 .x1) (h32 .x0 .x0 .x3 .xE .x0 .x0 .x0 .x2)),
    .store64 .r13 .rax s10,
    .movImm32 .rax (h32 .x0 .x0 .x4 .x0 .x0 .x0 .xE .x8),
    .store64 .r13 .rax s18,
    .movImm32 .rax (Word32.ofSByte s40),
    .store64 .r13 .rax s20,
    .aluRR .xor .rax .rax,
    .store64 .r13 .rax s28,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x3 .x8 .x0 .x0 .x4 .x0) Word32.zero),
    .store64 .r13 .rax s30,
    .movImm32 .rax (h32 .x0 .x0 .x4 .x0 .x0 .x0 .x0 .x3),
    .store64 .r13 .rax s38,
    .aluImm8 .add .r13 s40 ]

/-- Block 11: Stage-2 3 program headers. -/
private def blk11Phdrs : MicroProgram :=
  [ -- PHdr 1: PT_LOAD RX at 0x400000
    .movImm32 .rax (Word32.ofSByte s01),
    .movImm32 .rcx (Word32.ofSByte s05),
    .aluRR .xor .rdx .rdx,
    .movImm32 .rsi (h32 .x0 .x0 .x4 .x0 .x0 .x0 .x0 .x0),
    .load64 .rdi .r12 s18,
    .movRR .r8 .rdi,
    .movImm32 .r9 W_4096,
    .call L_EMIT_PHDR,
    -- PHdr 2: PT_LOAD RW 4 MiB BSS at 0x600000
    .movImm32 .rax (Word32.ofSByte s01),
    .movImm32 .rcx (Word32.ofSByte s06),
    .aluRR .xor .rdx .rdx,
    .movImm32 .rsi W_IN_BUF,
    .aluRR .xor .rdi .rdi,
    .movImm32 .r8 (h32 .x0 .x0 .x4 .x0 .x0 .x0 .x0 .x0),
    .movImm32 .r9 W_4096,
    .call L_EMIT_PHDR,
    -- PHdr 3: PT_GNU_STACK RW (non-executable stack)
    .movImm32 .rax (h32 .x6 .x4 .x7 .x4 .xE .x5 .x5 .x1),
    .movImm32 .rcx (Word32.ofSByte s06),
    .aluRR .xor .rdx .rdx,
    .aluRR .xor .rsi .rsi,
    .aluRR .xor .rdi .rdi,
    .aluRR .xor .r8 .r8,
    .movImm32 .r9 (Word32.ofSByte s10),
    .call L_EMIT_PHDR ]

/-- Block 12: Stage-2 `_start` trampoline (21 B) + Pass 2 loop header. -/
private def blk12Trampoline : MicroProgram :=
  [ .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .xE .x8) (h32 .xF .x6 .x3 .x1 .xF .xF .x3 .x1)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s05,
    .load64 .rdi .r12 s08,
    .call L_EMIT_REL32,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .xE .x7) (h32 .xB .x8 .xC .x7 .x8 .x9 .x4 .x8)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .movImm32 .rax (h32 .x0 .xB .x0 .xF .x0 .x5 .x0 .xF),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rbx (h32 .x0 .x0 .x6 .x0 .x0 .x0 .x1 .x0), -- IN_BUF + 16
    .load64 .rbp .r12 s00,                                 -- numInsns
    .label L_PASS2_LOOP,
    .testRR .rbp .rbp,
    .jcc .e L_PASS2_DONE,
    .load8u .rax .rbx s00 ]

/-- Block 13: Pass 2 opcode dispatch 0..9. -/
private def blk13Pass2DispA : MicroProgram :=
  [ .aluImm8 .cmp .rax s00, .jcc .e L_PASS2_NEXT,
    .aluImm8 .cmp .rax s01, .jcc .e L_PASS2_NEXT,
    .aluImm8 .cmp .rax s02, .jcc .e L_OP_FUNC,
    .aluImm8 .cmp .rax s03, .jcc .e L_OP_CONST64,
    .aluImm8 .cmp .rax s04, .jcc .e L_OP_MOV64,
    .aluImm8 .cmp .rax s05, .jcc .e L_OP_ADD64,
    .aluImm8 .cmp .rax s06, .jcc .e L_OP_SUB64,
    .aluImm8 .cmp .rax s07, .jcc .e L_OP_MUL64,
    .aluImm8 .cmp .rax s08, .jcc .e L_OP_MULHI64,
    .aluImm8 .cmp .rax s09, .jcc .e L_OP_UDIV64 ]

/-- Block 14: Pass 2 opcode dispatch 10..18. -/
private def blk14Pass2DispB : MicroProgram :=
  [ .aluImm8 .cmp .rax s0A, .jcc .e L_OP_UREM64,
    .aluImm8 .cmp .rax s0B, .jcc .e L_OP_AND64,
    .aluImm8 .cmp .rax s0C, .jcc .e L_OP_OR64,
    .aluImm8 .cmp .rax s0D, .jcc .e L_OP_XOR64,
    .aluImm8 .cmp .rax s0E, .jcc .e L_OP_SHL64,
    .aluImm8 .cmp .rax s0F, .jcc .e L_OP_SHR64,
    .aluImm8 .cmp .rax s10, .jcc .e L_OP_ROR64,
    .aluImm8 .cmp .rax s11, .jcc .e L_OP_LOAD64,
    .aluImm8 .cmp .rax s12, .jcc .e L_OP_STORE64 ]

/-- Block 15: Pass 2 opcode dispatch 19..27. -/
private def blk15Pass2DispC : MicroProgram :=
  [ .aluImm8 .cmp .rax s13, .jcc .e L_OP_LOAD8U,
    .aluImm8 .cmp .rax s14, .jcc .e L_OP_STORE8,
    .aluImm8 .cmp .rax s15, .jcc .e L_OP_JMP,
    .aluImm8 .cmp .rax s16, .jcc .e L_OP_BRCMP,
    .aluImm8 .cmp .rax s17, .jcc .e L_OP_CALL2,
    .aluImm8 .cmp .rax s18, .jcc .e L_OP_RET,
    .aluImm8 .cmp .rax s19, .jcc .e L_OP_SYSREAD,
    .aluImm8 .cmp .rax s1A, .jcc .e L_OP_SYSWRITE,
    .aluImm8 .cmp .rax s1B, .jcc .e L_OP_SYSEXIT,
    .jmp L_FAIL ]

/-- Block 16: Opcode 2 (`func`). -/
private def blk16OpFunc : MicroProgram :=
  [ .label L_OP_FUNC,
    .movImm64 .rax (h64 (h32 .x0 .x0 .xE .xC .x8 .x1 .x4 .x8) (h32 .xE .x5 .x8 .x9 .x4 .x8 .x5 .x5)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s07,
    .load16u .rax .rbx s04,
    .aluImm8 .cmp .rax s02,
    .jcc .ae L_OP_FUNC_OK,
    .movImm32 .rax (Word32.ofSByte s02),
    .label L_OP_FUNC_OK,
    .shiftImm8 .shl .rax s03,
    .aluImm8 .add .rax s0F,
    .aluImm8 .and .rax sF0,
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm64 .rax (h64 (h32 .xF .x0 .x7 .x5 .x8 .x9 .x4 .x8) (h32 .xF .x8 .x7 .xD .x8 .x9 .x4 .x8)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .jmp L_PASS2_NEXT ]

/-- Block 17: Opcodes 3 (`const64`) & 4 (`mov64`). -/
private def blk17OpConstMov : MicroProgram :=
  [ .label L_OP_CONST64,
    .movImm32 .rax (h32 .x0 .x0 .x0 .x0 .xB .x8 .x4 .x8),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s02,
    .load64 .rax .rbx s08,
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .movImm32 .rdi W_STORE_RAX,
    .load16u .rsi .rbx s02,
    .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_MOV64,
    .movImm32 .rdi W_LOAD_RAX,
    .load16u .rsi .rbx s04,
    .call L_EMIT_SLOT,
    .movImm32 .rdi W_STORE_RAX,
    .load16u .rsi .rbx s02,
    .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT ]

/-- Block 18: Opcodes 5, 6, 11, 12, 13 (ALU trampolines) & 7 (`mul64`). -/
private def blk18OpAluMul : MicroProgram :=
  [ .label L_OP_ADD64, .movImm32 .r8 W_ADD_RAX, .jmp L_EMIT_ALU,
    .label L_OP_SUB64, .movImm32 .r8 W_SUB_RAX, .jmp L_EMIT_ALU,
    .label L_OP_AND64, .movImm32 .r8 W_AND_RAX, .jmp L_EMIT_ALU,
    .label L_OP_OR64,  .movImm32 .r8 W_OR_RAX,  .jmp L_EMIT_ALU,
    .label L_OP_XOR64, .movImm32 .r8 W_XOR_RAX, .jmp L_EMIT_ALU,
    .label L_OP_MUL64,
    .movImm32 .rdi W_LOAD_RAX,
    .load16u .rsi .rbx s04,
    .call L_EMIT_SLOT,
    .movImm32 .rax (h32 .x8 .x5 .xA .xF .x0 .xF .x4 .x8),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .load16u .rax .rbx s06,
    .aluImm8 .add .rax s01,
    .shiftImm8 .shl .rax s03,
    .negR .rax,
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rdi W_STORE_RAX,
    .load16u .rsi .rbx s02,
    .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT ]

/-- Block 19: Opcodes 8 (`mulhi64`), 9–10 (`udiv64`/`urem64`), 14–16 (shifts). -/
private def blk19OpMulhiDivShift : MicroProgram :=
  [ .label L_OP_MULHI64,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm32 .rdi W_LOAD_RCX, .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm32 .rax (h32 .x0 .x0 .xE .x1 .xF .x7 .x4 .x8),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s03,
    .movImm32 .rdi W_STORE_RDX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_UDIV64, .movImm32 .r8 W_STORE_RAX, .jmp L_EMIT_DIVREM,
    .label L_OP_UREM64, .movImm32 .r8 W_STORE_RDX, .jmp L_EMIT_DIVREM,
    .label L_OP_SHL64, .movImm32 .r8 W_SHL_CL, .jmp L_EMIT_SHIFT,
    .label L_OP_SHR64, .movImm32 .r8 W_SHR_CL, .jmp L_EMIT_SHIFT,
    .label L_OP_ROR64, .movImm32 .r8 W_ROR_CL, .jmp L_EMIT_SHIFT ]

/-- Block 20: Opcodes 17 (`load64`) & 18 (`store64`). -/
private def blk20OpMem64 : MicroProgram :=
  [ .label L_OP_LOAD64,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x8 .x0 .x8 .xB .x4 .x8 .x0 .x0) (h32 .x3 .xF .xF .xF .xF .x8 .x2 .x5)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .movImm32 .rax W_IN_BUF,
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_STORE64,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 Word32.zero (h32 .x3 .xF .xF .xF .xF .x8 .x2 .x5)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s05,
    .movImm32 .rdi W_LOAD_RCX, .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x6 .x0 .x0 .x0) (h32 .x0 .x0 .x8 .x8 .x8 .x9 .x4 .x8)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s07,
    .jmp L_PASS2_NEXT ]

/-- Block 21: Opcodes 19 (`load8u`) & 20 (`store8`). -/
private def blk21OpMem8 : MicroProgram :=
  [ .label L_OP_LOAD8U,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x8 .x0 .xB .x6 .x0 .xF .x0 .x0) (h32 .x3 .xF .xF .xF .xF .xF .x2 .x5)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .movImm32 .rax W_IN_BUF,
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_STORE8,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 Word32.zero (h32 .x3 .xF .xF .xF .xF .xF .x2 .x5)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s05,
    .movImm32 .rdi W_LOAD_RCX, .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .x6 .x0) (h32 .x0 .x0 .x0 .x0 .x8 .x8 .x8 .x8)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s06,
    .jmp L_PASS2_NEXT ]

/-- Block 22: Opcodes 21 (`jmp`) & 22 (`brCmp` dispatch). -/
private def blk22OpJmpBrA : MicroProgram :=
  [ .label L_OP_JMP,
    .movImm32 .rax (Word32.ofSByte (sb .xE .x9)),
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .load16u .rdi .rbx s02,
    .call L_EMIT_REL32,
    .jmp L_PASS2_NEXT,
    .label L_OP_BRCMP,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm32 .rdi W_CMP_RAX,  .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm32 .rax (Word32.ofSByte s0F),
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .load8u .rax .rbx s01,
    .aluImm8 .cmp .rax s00, .jcc .e L_CC_0,
    .aluImm8 .cmp .rax s01, .jcc .e L_CC_1,
    .aluImm8 .cmp .rax s02, .jcc .e L_CC_2 ]

/-- Block 23: Opcode 22 (`brCmp` condition table & target emit). -/
private def blk23OpBrB : MicroProgram :=
  [ .aluImm8 .cmp .rax s03, .jcc .e L_CC_3,
    .aluImm8 .cmp .rax s04, .jcc .e L_CC_4,
    .aluImm8 .cmp .rax s05, .jcc .e L_CC_5,
    .jmp L_FAIL,
    .label L_CC_0, .movImm32 .rax (Word32.ofSByte (sb .x8 .x4)), .jmp L_BR_PUT,
    .label L_CC_1, .movImm32 .rax (Word32.ofSByte (sb .x8 .x5)), .jmp L_BR_PUT,
    .label L_CC_2, .movImm32 .rax (Word32.ofSByte (sb .x8 .x2)), .jmp L_BR_PUT,
    .label L_CC_3, .movImm32 .rax (Word32.ofSByte (sb .x8 .x6)), .jmp L_BR_PUT,
    .label L_CC_4, .movImm32 .rax (Word32.ofSByte (sb .x8 .x7)), .jmp L_BR_PUT,
    .label L_CC_5, .movImm32 .rax (Word32.ofSByte (sb .x8 .x3)),
    .label L_BR_PUT,
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .load16u .rdi .rbx s02,
    .call L_EMIT_REL32,
    .jmp L_PASS2_NEXT ]

/-- Block 24: Opcodes 23 (`call2`) & 24 (`ret`). -/
private def blk24OpCallRet : MicroProgram :=
  [ .label L_OP_CALL2,
    .movImm32 .rdi W_LOAD_RDI, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm32 .rdi W_LOAD_RSI, .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm32 .rax (Word32.ofSByte (sb .xE .x8)),
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .load64 .rdi .rbx s08,
    .call L_EMIT_REL32,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_RET,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .x0 .x0) (h32 .x5 .xD .xE .xC .x8 .x9 .x4 .x8)),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rax (Word32.ofSByte (sb .xC .x3)),
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .jmp L_PASS2_NEXT ]

/-- Block 25: Opcodes 25 (`sysRead`), 26 (`sysWrite`), 27 (`sysExit`). -/
private def blk25OpSys : MicroProgram :=
  [ .label L_OP_SYSREAD,
    .call L_EMIT_SYS_COMMON,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x5 .x0 .xF) (h32 .xC .x0 .x3 .x1 .xF .xF .x3 .x1)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s06,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_SYSWRITE,
    .call L_EMIT_SYS_COMMON,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x1 .xB .x8 .x0 .x0) (h32 .x0 .x0 .x0 .x0 .x0 .x1 .xB .xF)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .movImm32 .rax (h32 .x0 .x5 .x0 .xF .x0 .x0 .x0 .x0),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_OP_SYSEXIT,
    .movImm32 .rdi W_LOAD_RDI, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x5 .x0 .xF .x0 .x0) (h32 .x0 .x0 .x0 .x0 .xE .x7 .xB .x8)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s07,
    .jmp L_PASS2_NEXT ]

/-- Block 26: Pass 2 loop footer, `stdout` write loop, and exits. -/
private def blk26WriteExit : MicroProgram :=
  [ .label L_PASS2_NEXT,
    .aluImm8 .add .rbx s10,
    .aluImm8 .sub .rbp s01,
    .jmp L_PASS2_LOOP,
    -- Write OUT_BUF [0x708000 .. r13) to stdout
    .label L_PASS2_DONE,
    .movImm32 .rbx W_OUT_BUF,
    .movRR .rbp .r13,
    .aluRR .sub .rbp .rbx,
    .label L_WRITE_LOOP,
    .testRR .rbp .rbp,
    .jcc .e L_EXIT_OK,
    .movImm32 .rax (Word32.ofSByte s01),
    .movImm32 .rdi (Word32.ofSByte s01),
    .movRR .rsi .rbx,
    .movRR .rdx .rbp,
    .syscall,
    .aluImm8 .cmp .rax s00,
    .jcc .le L_FAIL,
    .aluRR .add .rbx .rax,
    .aluRR .sub .rbp .rax,
    .jmp L_WRITE_LOOP,
    .label L_EXIT_OK,
    .aluRR .xor .rdi .rdi,
    .movImm32 .rax (Word32.ofSByte (sb .xE .x7)),
    .syscall,
    .ud2,
    .label L_FAIL,
    .movImm32 .rdi (Word32.ofSByte s01),
    .movImm32 .rax (Word32.ofSByte (sb .xE .x7)),
    .syscall,
    .ud2 ]

/-- Block 27: Subroutines `L_EMIT_PHDR` and `L_EMIT_SLOT`. -/
private def blk27SubPhdrSlot : MicroProgram :=
  [ .label L_EMIT_PHDR,
    .store32 .r13 .rax s00,
    .store32 .r13 .rcx s04,
    .store64 .r13 .rdx s08,
    .store64 .r13 .rsi s10,
    .store64 .r13 .rsi s18,
    .store64 .r13 .rdi s20,
    .store64 .r13 .r8  s28,
    .store64 .r13 .r9  s30,
    .aluImm8 .add .r13 s38,
    .ret,
    .label L_EMIT_SLOT,
    .store32 .r13 .rdi s00,
    .aluImm8 .add .r13 s03,
    .movRR .rax .rsi,
    .aluImm8 .add .rax s01,
    .shiftImm8 .shl .rax s03,
    .negR .rax,
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .ret ]

/-- Block 28: Subroutines `L_EMIT_REL32`, `L_EMIT_ALU`, `L_EMIT_SHIFT`. -/
private def blk28SubRelAluShift : MicroProgram :=
  [ .label L_EMIT_REL32,
    .aluImm32 .cmp .rdi W_4096,
    .jcc .ae L_FAIL,
    .load8Idx1 .rax .r15 .rdi,
    .aluImm8 .cmp .rax s01,
    .jcc .ne L_FAIL,
    .load32Idx4 .rax .r14 .rdi,
    .movRR .rcx .r13,
    .aluImm32 .sub .rcx W_TEXT_BASE_M4,
    .aluRR .sub .rax .rcx,
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .ret,
    .label L_EMIT_ALU,
    .movImm32 .rdi W_LOAD_RAX,  .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movRR .rdi .r8,            .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_EMIT_SHIFT,
    .movImm32 .rdi W_LOAD_RAX,  .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm32 .rdi W_LOAD_RCX,  .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .store32 .r13 .r8 s00,
    .aluImm8 .add .r13 s03,
    .movImm32 .rdi W_STORE_RAX, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT ]

/-- Block 29: Subroutines `L_EMIT_DIVREM` and `L_EMIT_SYS_COMMON`. -/
private def blk29SubDivSys : MicroProgram :=
  [ .label L_EMIT_DIVREM,
    .movImm32 .rdi W_LOAD_RAX, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm32 .rdi W_LOAD_RCX, .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .x0 .x0) (h32 .xF .x7 .x4 .x8 .xD .x2 .x3 .x1)),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rax (Word32.ofSByte (sb .xF .x1)),
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .movRR .rdi .r8, .load16u .rsi .rbx s02, .call L_EMIT_SLOT,
    .jmp L_PASS2_NEXT,
    .label L_EMIT_SYS_COMMON,
    .movImm32 .rdi W_LOAD_RSI, .load16u .rsi .rbx s04, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x8 .x1 .x4 .x8 .x0 .x0 .x1 .xF) (h32 .xF .xF .xF .xF .xE .x6 .x8 .x1)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s08,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .x0 .x0) (h32 .x6 .x0 .x0 .x0 .x0 .x0 .xC .x6)),
    .store32 .r13 .rax s00,
    .aluImm8 .add .r13 s04,
    .movImm32 .rax (Word32.ofSByte s00),
    .store8 .r13 .rax s00,
    .aluImm8 .add .r13 s01,
    .movImm32 .rdi W_LOAD_RDX, .load16u .rsi .rbx s06, .call L_EMIT_SLOT,
    .movImm64 .rax (h64 (h32 .x0 .x0 .x0 .x0 .x0 .x0 .x1 .xF) (h32 .xF .xF .xF .xF .xE .x2 .x8 .x1)),
    .store64 .r13 .rax s00,
    .aluImm8 .add .r13 s06,
    .ret ]

/-- Complete straight-line `A₁` (`MiniLir → Static x86-64 ELF64`) compiler in `MicroAsm`
(`696` x86-64 instructions organized as a balanced depth-5 `MicroProg` tree). -/
def a1Prog : MicroProg :=
  .seq
    (.seq
      (.seq (.seq (.block blk01Read) (.block blk02Validate))
            (.seq (.block blk03Pass1Head) (.block blk04Pass1DispA)))
      (.seq (.seq (.block blk05Pass1DispB) (.block blk06Pass1DispC))
            (.seq (.block blk07Pass1HandlersA) (.block blk08Pass1HandlersB))))
    (.seq
      (.seq
        (.seq (.seq (.block blk09ElfHdrA) (.block blk10ElfHdrB))
              (.seq (.block blk11Phdrs) (.block blk12Trampoline)))
        (.seq (.seq (.block blk13Pass2DispA) (.block blk14Pass2DispB))
              (.seq (.block blk15Pass2DispC) (.block blk16OpFunc))))
      (.seq
        (.seq (.seq (.block blk17OpConstMov) (.block blk18OpAluMul))
              (.seq (.block blk19OpMulhiDivShift) (.block blk20OpMem64)))
        (.seq (.seq (.block blk21OpMem8) (.block blk22OpJmpBrA))
              (.seq (.seq (.block blk23OpBrB) (.block blk24OpCallRet))
                    (.seq (.seq (.block blk25OpSys) (.block blk26WriteExit))
                          (.seq (.block blk27SubPhdrSlot)
                                (.seq (.block blk28SubRelAluShift) (.block blk29SubDivSys))))))))

/-- Exact 3,235-byte zero-libc static Linux x86-64 ELF64 binary of the Rung-1
native compiler `A₁` (`64 B` ELF64 header + `168 B` W^X program headers +
`3,003 B` `.text`), represented as a balanced `ByteTree` with `≤ 32 B` leaves. -/
def a1ElfBytes : ByteTree :=
  ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x7,.xF⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x4,.x6⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x3,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x3,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xA,.x3⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xA,.x3⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x5,.x1⟩ (.cons ⟨.xE,.x5⟩ (.cons ⟨.x7,.x4⟩ (.cons ⟨.x6,.x4⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x5,.x0⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xB⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x2,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xD,.xE⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xE,.xA⟩ ByteList.nil))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.xC⟩ (.cons ⟨.xE,.x6⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x2,.x9⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xC,.xE⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xD,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x2⟩ (.cons ⟨.xC,.x1⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xB⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.x9⟩ (.cons ⟨.x4,.xD⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x5,.x2⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xA,.xD⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x4,.xB⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x9⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x9,.xF⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x4,.xB⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xC,.x9⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x9,.x2⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x4,.xB⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.x9⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x7⟩ (.cons ⟨.x8,.x2⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xC,.xA⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xC,.x1⟩ (.cons ⟨.xE,.x2⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x2⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x9⟩ (.cons ⟨.xD,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x6,.xE⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x5,.x3⟩ (.cons ⟨.x0,.xC⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.xA⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x5,.xE⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x5,.x4⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil))))))))))))))))))))))))
  (ByteTree.empty)))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xC,.xD⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x1,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x1,.x7⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x4,.xB⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x2,.xE⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x5,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.xA⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x1,.xD⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x0,.x3⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.empty)))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xC,.xA⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x1,.x1⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x6,.x9⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x6⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.xE⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x4⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x3⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x2⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.xA⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.empty))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xA⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x0⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x2,.x2⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xD⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.xE⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xE⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x1,.x6⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.xA⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x2⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x3⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xE,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x9,.xA⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x6⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x7⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x6,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x9⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.xA⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xC,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.xB⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xE,.xC⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x5⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x8,.xE⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.xF⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.xA,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x8,.xE⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x3⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x8,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x4⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x7,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x9,.xC⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.xA⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x5,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x5,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.xE⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x1⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x3,.xA⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x5⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x6⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x2,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x8⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x1,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.x9⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x1,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x1,.xA⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x0,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x2,.xE⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x3,.x4⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xE,.x0⟩ (.cons ⟨.xF,.xD⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil)))))))))))))))
  (ByteTree.empty)))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.xD⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x4⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x2,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x4⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x7,.xC⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x3,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x9⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xF,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x8,.x0⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x7,.xF⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x4,.x6⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil)))))))))))))))))))))))
  (ByteTree.empty)))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x3,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x1,.x8⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x2,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x2,.x8⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x3,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x3,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x3,.x8⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x4,.x0⟩ ByteList.nil))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x9⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xD,.x2⟩ (.cons ⟨.xB,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x7,.xC⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x7,.xF⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x9⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xD,.x2⟩ (.cons ⟨.xB,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x5,.x9⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x5,.x1⟩ (.cons ⟨.xE,.x5⟩ (.cons ⟨.x7,.x4⟩ (.cons ⟨.x6,.x4⟩ (.cons ⟨.xB,.x9⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xD,.x2⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.x6⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.xD⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x9⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x3,.x8⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.empty)))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x7,.xC⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xC,.x7⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.xB⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x2,.xC⟩ (.cons ⟨.x2,.x4⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x9,.x6⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x0,.x3⟩ ByteList.nil)))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x7,.xC⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x7,.x2⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x6,.x7⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x7,.xE⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x7,.xF⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xA,.x1⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xD,.xC⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x9⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.xE⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.empty))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xA⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xC⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.x9⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xD⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x5,.xA⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xE⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.x2⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.x3⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.x4⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x2⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x2,.xB⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x3⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x6,.x6⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x9,.xC⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xD,.x7⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x6⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x7⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x9,.x9⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xD,.x4⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.x9⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.xF,.xC⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.xA⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x1,.xC⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x1,.xB⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xB,.xD⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x5,.x5⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xE,.x5⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xE,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x7⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xC,.x1⟩ (.cons ⟨.xE,.x0⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xE,.x0⟩ (.cons ⟨.xF,.x0⟩ ByteList.nil))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x7,.xD⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x7,.x5⟩ (.cons ⟨.xF,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x1,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x2⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x7,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x6,.x6⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x5,.x8⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xC,.xC⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x9,.xD⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x2,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x9,.x2⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x2,.x3⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x8,.x7⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x7,.xC⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x3⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x7,.x1⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.xE⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xA,.xF⟩ (.cons ⟨.x8,.x5⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.x1⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xC,.x1⟩ (.cons ⟨.xE,.x0⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xF,.x7⟩ (.cons ⟨.xD,.x8⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xD,.xC⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x5,.x0⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.empty))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xC,.x9⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xB,.xB⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xF,.x7⟩ (.cons ⟨.xE,.x1⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x9,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.xA,.x0⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x1,.x4⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x9,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x3,.xE⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xD,.x3⟩ (.cons ⟨.xE,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xF,.xC⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xD,.x3⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xF,.x1⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xD,.x3⟩ (.cons ⟨.xC,.x8⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.xE,.x6⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x5,.x6⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x2,.x5⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x3,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.x2,.x9⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x9,.xD⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x1,.x6⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x2,.x5⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x3,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xF,.x6⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x7⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x5,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.empty))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xD,.x1⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x2,.x5⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x3,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x8,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.xA,.x4⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x9,.x1⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x2,.x5⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x3,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x7,.x1⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xD,.x3⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.empty))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.xB⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x6,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x2,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x4,.x3⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x3,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x3,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x3,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.empty))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x3,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x3,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x3,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x9,.xE⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x2,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x2,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x1,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.xB⟩ (.cons ⟨.x0,.x2⟩ ByteList.nil))))))))))))))
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.xA,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xF,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.xB,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x7,.x6⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.xB,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x6,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x7,.xB⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x7,.x1⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x4,.x4⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xE,.xC⟩ (.cons ⟨.x5,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x8,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.xD⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x5,.xC⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xE,.x3⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.xB,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x2,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.xB,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.x9,.xE⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x7⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.x6,.x1⟩ (.cons ⟨.xF,.xA⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xB⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x8,.x0⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x2,.x9⟩ (.cons ⟨.xD,.xD⟩ ByteList.nil)))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x4⟩ (.cons ⟨.x2,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xD,.xE⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xE,.xA⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.xE⟩ (.cons ⟨.x1,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.xC,.x3⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x2,.x9⟩ (.cons ⟨.xC,.x5⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.xD,.x0⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.xB⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))
  (ByteTree.leaf ((.cons ⟨.xB,.x8⟩ (.cons ⟨.xE,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.x5⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x0,.xB⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.xD⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x5,.x5⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x7,.x5⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x7,.x5⟩ (.cons ⟨.x1,.x8⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x7,.xD⟩ (.cons ⟨.x2,.x0⟩ (.cons ⟨.x4,.xD⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x2,.x8⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.xD⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.xD⟩ (.cons ⟨.x3,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x3,.x8⟩ (.cons ⟨.xC,.x3⟩ ByteList.nil)))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x7,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xF,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.x0,.x1⟩ ByteList.nil)))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xC,.x1⟩ (.cons ⟨.xE,.x0⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xF,.x7⟩ (.cons ⟨.xD,.x8⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil)))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.xC,.x3⟩ ByteList.nil))))))))
  (ByteTree.node
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x1,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xA,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x6⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.x3,.xF⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.x8⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x9,.x2⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.xE⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xE,.x9⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xE,.x4⟩ (.cons ⟨.x8,.x0⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x2,.x9⟩ (.cons ⟨.xC,.x8⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xC,.x3⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.x9,.xD⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xC,.x7⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x9,.x1⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xE,.x9⟩ (.cons ⟨.xF,.x7⟩ (.cons ⟨.xF,.xE⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil)))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x7,.x0⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x6,.x2⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x3⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.xC,.x0⟩ (.cons ⟨.xF,.xE⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x3,.x9⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x8,.xD⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x2,.xB⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x3,.x1⟩ (.cons ⟨.xD,.x2⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xF,.x7⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil))))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xF,.x1⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.x4,.xC⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.xC,.x7⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x2⟩ (.cons ⟨.xE,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ ByteList.nil))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x9⟩ (.cons ⟨.x7,.x4⟩ (.cons ⟨.xF,.xE⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.xB,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x4⟩ ByteList.nil))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.xE,.xD⟩ (.cons ⟨.xF,.xE⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xE,.x6⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x1,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x8⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.xC,.x6⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x6,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x4⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.x4,.x1⟩ (.cons ⟨.x8,.x8⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x1⟩ (.cons ⟨.xB,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.x8,.xB⟩ (.cons ⟨.x9,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.xF⟩ (.cons ⟨.xB,.x7⟩ (.cons ⟨.x7,.x3⟩ (.cons ⟨.x0,.x6⟩ ByteList.nil)))))))))))))))))))
  (ByteTree.node
  (ByteTree.leaf ((.cons ⟨.xE,.x8⟩ (.cons ⟨.xA,.xE⟩ (.cons ⟨.xF,.xE⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x4,.x8⟩ (.cons ⟨.xB,.x8⟩ (.cons ⟨.x8,.x1⟩ (.cons ⟨.xE,.x2⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.xF,.xF⟩ (.cons ⟨.x1,.xF⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x9⟩ (.cons ⟨.x4,.x5⟩ (.cons ⟨.x0,.x0⟩ (.cons ⟨.x4,.x9⟩ (.cons ⟨.x8,.x3⟩ (.cons ⟨.xC,.x5⟩ (.cons ⟨.x0,.x6⟩ ByteList.nil)))))))))))))))))))))))))
  (ByteTree.leaf ((.cons ⟨.xC,.x3⟩ ByteList.nil))))))))))))))))))))
end IxCC.Bootstrap.A1Compiler

namespace IxCC.Bootstrap

/-- **RUNG-1 PURE KERNEL `Eq.refl` EMISSION THEOREM (ZERO `native_decide`, ZERO AXIOMS `∅`):**
Both Lean 4's kernel and `IxCK` reduce `B0Elf.emitStaticElf A1Compiler.a1Prog` purely by
structural ι-reduction under default `maxRecDepth = 512` to the exact 3,235-byte runnable
static Linux x86-64 ELF64 binary `A1Compiler.a1ElfBytes`. -/
theorem a1_elf_eq :
    B0Elf.emitStaticElf A1Compiler.a1Prog = A1Compiler.a1ElfBytes := rfl

/-- Checked variant (`emitStaticElfChecked a1Prog = some a1ElfBytes`), derived purely
constructively from `a1_elf_eq` in `O(1)` time (zero duplicate reduction, strictly `∅` axioms). -/
theorem a1_elf_checked_eq :
    B0Elf.emitStaticElfChecked A1Compiler.a1Prog = some A1Compiler.a1ElfBytes :=
  B0Elf.emitStaticElf_ne_empty_some a1_elf_eq (fun h => ByteTree.noConfusion h)

end IxCC.Bootstrap
