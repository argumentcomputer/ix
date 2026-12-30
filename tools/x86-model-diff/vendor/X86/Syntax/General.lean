-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Operand

/-! General-purpose instructions, grouped as in SDM 1 5.1 and APM 1 3.3. -/

@[expose] public section
namespace X86.Insn

inductive Direction | left | right
inductive Sign | unsigned | signed

/-- APX can tell some instructions to leave the flags alone (NF). -/
inductive FlagEffect | set | keep

/-! ## Data transfer -/

/-- If the condition fails, memory is not accessed. A register destination is written in full. -/
inductive CfcmovOperands (sz : Size)
  /-- Zero on failure. -/
  | toReg (dst : Gpr) (src : RegMem sz)
  | toMem (dst : Address) (src : Gpr)
  /-- `other` on failure. -/
  | select (dst other : Gpr) (src : RegMem sz)

inductive EnqcmdOp | enqcmd | enqcmds

inductive Move
  | mov (size : Size) (operands : TwoOperands size)
  /-- MOVZX, MOVSX and MOVSXD; on RAX also CBW, CWDE and CDQE. Some encodings have a source as
  wide as the destination, or wider. -/
  | extend (sign : Sign) (size : Size16Up) (dst : Gpr) (srcSize : Size32Down)
      (src : RegMem srcSize.size)
  /-- CWD, CDQ and CQO fill RDX with the sign of RAX. -/
  | cwd (size : Size16Up)
  /-- A load with a hint that other processors will read the line too. It only steers caches. -/
  | movrs (size : Size) (dst : Reg size) (src : Address)
  /-- MOVBE reverses the bytes. -/
  | movbeLoad (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
  | movbeStore (size : Size16Up) (dst : Address) (src : Gpr)
  | bswap (size : Size16Up) (dst : Gpr)
  /-- Load AL from the table at RBX, indexed by AL. -/
  | xlat (seg : Seg) (addressSize : Size16Up)
  | lea (size : Size16Up) (dst : Gpr) (src : Address)
  | cmovcc (cond : Cond) (size : Size16Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size)
  | cfcmovcc (cond : Cond) (size : Size16Up) (operands : CfcmovOperands size.size)
  /-- A non-temporal store. -/
  | movnti (size : Size32Up) (dst : Address) (src : Gpr)
  /-- A non-temporal store that is atomic when aligned. -/
  | movdiri (size : Size32Up) (dst : Address) (src : Gpr)
  /-- Copy 64 bytes with one atomic non-temporal store. -/
  | movdir64b (dst : Gpr) (src : Address)
  /-- Send 64 bytes to a device. Sent to memory, they are dropped and ZF asks for a retry. -/
  | enqcmd (op : EnqcmdOp) (dst : Gpr) (src : Address)
  | nop
  /-- UD2 and other opcodes that are read in full and then invalid. -/
  | ud2

/-! ## Exchange -/

inductive RaoOp | aadd | aand | aor | axor

inductive Exchange
  | xchg (size : Size) (left : RegMem size) (right : Reg size)
  | xadd (size : Size) (dst : RmwDest size) (src : Reg size)
  | cmpxchg (size : Size) (dst : RmwDest size) (src : Reg size)
  /-- CMPXCHG8B and CMPXCHG16B, on two words of `size`. -/
  | cmpxchg8b16b (size : Size32Up) (lock : Lock) (dst : Address)
  /-- Add to memory if it compares as `cond` says; always locked. -/
  | cmpccxadd (cond : Cond) (size : Size32Up) (dst : Address) (compared addend : Gpr)
  /-- An atomic update ordered like a non-temporal store. Only its faults are modelled. -/
  | rao (op : RaoOp) (size : Size32Up) (dst : Address) (src : Gpr)

/-! ## The stack -/

/-- `size` is the width of a slot. -/
inductive StackInstr
  | push (size : Size16Up) (src : RegMemImm size.size)
  | pop (size : Size16Up) (dst : RegMem size.size)
  | push2 (first second : Gpr)
  | pop2 (first second : Gpr)
  | pusha (size : Size16To32)
  | popa (size : Size16To32)
  /-- Make a stack frame, copying `level - 1` outer frame pointers. -/
  | enter (size : Size16Up) (frameSize : Bits 16) (level : Bits 8)
  | leave (size : Size16Up)

/-! ## Arithmetic, logic and comparison -/

inductive AluOp | add | sub | and | or | xor
inductive CarryOp | adc | sbb
inductive AdxOp | adcx | adox
inductive UnaryOp | inc | dec | neg

inductive SourceCond
  | always | never
  | cond (c : Cond)

/-- If the condition fails, a comparison sets these flags instead, with PF as CF and AF clear. -/
structure Guard where
  cond : SourceCond
  (of sf zf cf : Bool)

/-- The binary result that is corrected to decimal. -/
inductive Adjusted | sum | difference

inductive Arithmetic
  | alu (op : AluOp) (size : Size) (operands : Ndd (RmwOperands size) (TwoOperands size))
      (effect : FlagEffect)
  | withCarry (op : CarryOp) (size : Size) (operands : Ndd (RmwOperands size) (TwoOperands size))
  /-- Add with a carry in CF or OF, and change no other flag. -/
  | adx (op : AdxOp) (size : Size32Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size)
  | unary (op : UnaryOp) (size : Size) (dst : Ndd (RmwDest size) (RegMem size))
      (effect : FlagEffect)
  | not (size : Size) (dst : Ndd (RmwDest size) (RegMem size))
  | cmp (size : Size) (operands : TwoOperands size)
  | test (size : Size) (left : RegMem size) (right : RegImm size)
  | ccmp (guard : Guard) (size : Size) (operands : TwoOperands size)
  | ctest (guard : Guard) (size : Size) (left : RegMem size) (right : RegImm size)
  /-- One-operand MUL and IMUL. -/
  | mul (sign : Sign) (size : Size) (src : RegMem size) (effect : FlagEffect)
  | imul (size : Size16Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | imulImm (size : Size16Up) (dst : Gpr) (src : RegMem size.size) (factor : Bits size.bits)
      (effect : FlagEffect)
  /-- The 16-bit form that clears the rest of the register. -/
  | imulzu (dst : Gpr) (src : RegMem .b16) (factor : Bits 16) (effect : FlagEffect)
  | mulx (size : Size32Up) (high low : Gpr) (src : RegMem size.size)
  | div (sign : Sign) (size : Size) (src : RegMem size) (effect : FlagEffect)
  /-- AAA and AAS correct one decimal digit in AL and carry into AH. -/
  | asciiAdjust (result : Adjusted)
  /-- DAA and DAS correct two decimal digits in AL. -/
  | decimalAdjust (result : Adjusted)
  | aam (base : Bits 8)
  | aad (base : Bits 8)

/-! ## Shifts and rotates -/

inductive ShiftOp | shl | shr | sar | rol | ror
inductive PlainShift | shl | shr | sar

inductive Shift
  | shift (op : ShiftOp) (size : Size) (dst : Ndd (RegMem size) (RegMem size)) (count : ShiftCount)
      (effect : FlagEffect)
  /-- SHLD and SHRD. -/
  | doubleShift (direction : Direction) (size : Size16Up)
      (dst : Ndd (RegMem size.size) (RegMem size.size)) (fill : Gpr) (count : ShiftCount)
      (effect : FlagEffect)
  /-- RCL and RCR. -/
  | carryRotate (direction : Direction) (size : Size) (dst : Ndd (RegMem size) (RegMem size))
      (count : ShiftCount)
  /-- SHLX, SHRX and SARX, which like RORX keep the flags. -/
  | shiftx (op : PlainShift) (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (count : Gpr)
  | rorx (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (count : Bits 8)

/-! ## Bits and bytes -/

inductive BtOp | bts | btr | btc
inductive BlsOp | blsi | blsmsk | blsr

inductive BitOps
  | bt (size : Size16Up) (base : RegMem size.size) (offset : RegImm size.size)
  | bitModify (op : BtOp) (size : Size16Up) (base : RmwDest size.size) (offset : RegImm size.size)
  /-- BSF and BSR. -/
  | scan (start : Half) (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
  /-- TZCNT and LZCNT. -/
  | countZeros (start : Half) (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
      (effect : FlagEffect)
  | popcnt (size : Size16Up) (dst : Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | bls (op : BlsOp) (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | andn (size : Size32Up) (dst left : Gpr) (right : RegMem size.size) (effect : FlagEffect)
  | bextr (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (control : Gpr)
      (effect : FlagEffect)
  | bzhi (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (index : Gpr) (effect : FlagEffect)
  | pdep (size : Size32Up) (dst src : Gpr) (mask : RegMem size.size)
  | pext (size : Size32Up) (dst src : Gpr) (mask : RegMem size.size)
  | setcc (cond : Cond) (dst : RegMem .b8)
  /-- SETcc on the whole register. -/
  | setzucc (cond : Cond) (dst : Gpr)
  | crc32 (size : Size) (dst : Gpr) (src : RegMem size)

/-! ## Near jumps, calls and returns -/

inductive LoopOp | loop | loope | loopne

/-- The NOTRACK prefix lets an indirect branch land on something other than ENDBR. -/
inductive Tracking | tracked | noTrack
  deriving DecidableEq

/-- `size` is the width of the target and of the return address.
`offset` is relative to the next instruction. -/
inductive Branch
  | jcc (cond : Cond) (size : Size16Up) (offset : Bits 64)
  /-- JCXZ, JECXZ and JRCXZ; `counter` is the width of RCX. -/
  | jrcxz (counter size : Size16Up) (offset : Bits 64)
  | loop (op : LoopOp) (counter size : Size16Up) (offset : Bits 64)
  | jmp (size : Size16Up) (offset : Bits 64)
  | jmpabs (target : Bits 64)
  | jmpIndirect (tracking : Tracking) (size : Size16Up) (target : RegMem size.size)
  | call (size : Size16Up) (offset : Bits 64)
  | callIndirect (tracking : Tracking) (size : Size16Up) (target : RegMem size.size)
  | ret (size : Size16Up) (popBytes : Bits 16)

/-! ## Far transfers, software interrupts and system calls -/

/-- A segment selector with an offset. In memory the offset comes first. -/
inductive FarPointer (sz : Size)
  | imm (selector : Bits 16) (offset : Bits sz.bits)
  | mem (a : Address)

inductive FarInstr
  | jmpFar (size : Size16Up) (target : FarPointer size.size)
  | callFar (size : Size16Up) (target : FarPointer size.size)
  | retFar (size : Size16Up) (popBytes : Bits 16)
  | int (vector : Bits 8)
  | int3 | int1 | into
  | bound (size : Size16To32) (index : Gpr) (bounds : Address)
  | iret (size : Size16Up)
  | syscall | sysenter

/-! ## Strings -/

inductive Times | once | counted

/-- `seg` is the segment of the operand at RSI. -/
inductive StringOp
  | movs (seg : Seg) (times : Times)
  | stos (times : Times)
  | lods (seg : Seg) (times : Times)
  | cmps (seg : Seg) (loop : Rep)
  | scas (loop : Rep)

structure StringInstr where
  op : StringOp
  size : Size
  /-- The width of RSI, RDI and RCX. -/
  addressSize : Size16Up

/-! ## Ports -/

inductive PortInstr
  /-- IN and OUT; the port is in DX if not given. -/
  | inPort (size : Size32Down) (port : Option (Bits 8))
  | outPort (size : Size32Down) (port : Option (Bits 8))
  /-- Strings from and to the port in DX. -/
  | ins (size : Size32Down) (addressSize : Size16Up) (times : Times)
  | outs (size : Size32Down) (seg : Seg) (addressSize : Size16Up) (times : Times)

/-! ## Flags -/

inductive FlagInstr
  | clc | stc | cmc | cld | std | cli | sti | lahf | sahf
  /-- Fill AL with CF. SDM 3B 25.15. -/
  | salc
  | pushf (size : Size16Up)
  | popf (size : Size16Up)

/-! ## Segments -/

/-- The segment registers whose base is read and written directly. -/
inductive BaseSeg | fs | gs

/-- A register, or 16 bits of memory. -/
inductive RegMem16
  | reg (size : Size16Up) (r : Gpr)
  | mem (a : Address)

inductive SegmentInstr
  | movToSeg (dst : LoadableSeg) (src : RegMem .b16)
  | movFromSeg (dst : RegMem16) (src : Seg)
  | pushSeg (size : Size16Up) (src : Seg)
  | popSeg (size : Size16Up) (dst : LoadableSeg)
  /-- LDS, LES, LFS, LGS and LSS. -/
  | loadFar (size : Size16Up) (seg : LoadableSeg) (dst : Gpr) (src : Address)
  /-- RDFSBASE, RDGSBASE, WRFSBASE and WRGSBASE. -/
  | readBase (size : Size32Up) (dst : Gpr) (src : BaseSeg)
  | writeBase (size : Size32Up) (dst : BaseSeg) (src : Gpr)
  | lar (size : Size16Up) (dst : Gpr) (selector : RegMem .b16)
  | lsl (size : Size16Up) (dst : Gpr) (selector : RegMem .b16)
  | verr (selector : RegMem .b16)
  | verw (selector : RegMem .b16)
  | arpl (dst : RegMem .b16) (src : Gpr)

/-! ## Fences and cache control -/

/-- The suffix of the PREFETCH mnemonic. -/
inductive PrefetchHint | none | t0 | t1 | t2 | nta | w | it0 | it1 | rst2

inductive CacheInstr
  | sfence | lfence | mfence | serialize | mcommit | pause
  | prefetch (hint : PrefetchHint) (target : Address)
  | cldemote (target : Address)
  | clwb (target : Address)
  | clflush (target : Address)
  | clflushopt (target : Address)
  | clzero (seg : Seg) (addressSize : Size16Up)

end X86.Insn
