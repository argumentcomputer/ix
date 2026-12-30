import IxCC.X86.State

/-!
# Instruction-table vocabulary

One row of the x86 table is an `Op`: a mnemonic, an operand width, an SDM
encoding class ("Op/En") and, for zero-extending moves, a source width.
`desc : Op → OpDesc` (in `Table.Rows`) gives each row its operand slots, its
single semantic function, its flag effects and its encoding descriptor. The
typed machine, the byte machine, the encoder and the decoder all read these
rows; none of them enumerates instruction forms.

Flags are the four the model reads (CF, ZF, SF, OF). Each row declares, per
flag, whether it sets it, leaves it undefined or leaves it unchanged, and
which flags its semantics may read (`flagsIn`). PF and AF are unmodelled and
never read. A `set` flag whose value the semantics leaves `none` is
undefined after that execution (a shift's OF for counts other than one).

Besides its slots, a row may name implicit register operands (`div`'s
`rax`/`rdx`, a shift's `cl`) and implicit stack traffic through `rsp`
(`push`, `pop`, `call`, `ret`).
-/

namespace IxCC.X86

/-! ## Rows -/

inductive Mnemonic where
  | add | adc | or | and | sub | sbb | xor | cmp | test
  | not | neg | dec
  | shl | shr | sar | rol | ror
  | bswap | bsr | lzcnt | tzcnt
  | mov | movzx | movsx | movsxd | lea | imul | mul | div | idiv | cdq | cqo
  | setcc (condition : Condition) | cmovcc (condition : Condition)
  | push | pop
  | call | jmp | jcc (condition : Condition) | ret
  | movdqu | movdqa | pxor | por | pand | paddb | paddd | paddq | psubb | psubd
  | pslld | psrld | punpckldq | punpckhdq | pshufd | pcmpeqb | pcmpeqd | pmovmskb
  | movd | movq | pshufb | popcnt
  | aesenc | aesenclast | aesdec | aesdeclast | aesimc | aeskeygenassist | pclmulqdq
  | rorx | shlx | shrx | sarx | mulx
  | adcx | adox
  deriving Repr, Inhabited

private def condTag : Condition → Nat
  | .eq => 0 | .ne => 1 | .unsignedLt => 2 | .unsignedLe => 3
  | .unsignedGt => 4 | .unsignedGe => 5 | .signedLt => 6
  | .signedLe => 7 | .signedGt => 8 | .signedGe => 9

private def condOfTag? : Nat → Option Condition
  | 0 => some .eq | 1 => some .ne | 2 => some .unsignedLt | 3 => some .unsignedLe
  | 4 => some .unsignedGt | 5 => some .unsignedGe | 6 => some .signedLt
  | 7 => some .signedLe | 8 => some .signedGt | 9 => some .signedGe
  | _ => none

def Mnemonic.toTag : Mnemonic → Nat
  | .add => 0 | .adc => 1 | .or => 2 | .and => 3 | .sub => 4 | .sbb => 5
  | .xor => 6 | .cmp => 7 | .test => 8 | .not => 9 | .neg => 10 | .dec => 11
  | .shl => 12 | .shr => 13 | .sar => 14 | .rol => 15 | .ror => 16
  | .bswap => 17 | .bsr => 18 | .lzcnt => 19 | .tzcnt => 20
  | .mov => 21 | .movzx => 22 | .movsx => 23 | .movsxd => 24 | .lea => 25
  | .imul => 26 | .mul => 27 | .div => 28 | .idiv => 29 | .cdq => 30 | .cqo => 31
  | .push => 32 | .pop => 33 | .call => 34 | .jmp => 35 | .ret => 36
  | .movdqu => 37 | .movdqa => 38 | .pxor => 39 | .por => 40 | .pand => 41
  | .paddb => 42 | .paddd => 43 | .paddq => 44 | .psubb => 45 | .psubd => 46
  | .pslld => 47 | .psrld => 48 | .punpckldq => 49 | .punpckhdq => 50
  | .pshufd => 51 | .pcmpeqb => 52 | .pcmpeqd => 53 | .pmovmskb => 54
  | .movd => 55 | .movq => 56 | .pshufb => 57 | .popcnt => 58
  | .aesenc => 59 | .aesenclast => 60 | .aesdec => 61 | .aesdeclast => 62
  | .aesimc => 63 | .aeskeygenassist => 64 | .pclmulqdq => 65
  | .rorx => 66 | .shlx => 67 | .shrx => 68 | .sarx => 69 | .mulx => 70
  | .adcx => 71 | .adox => 72
  | .setcc c => 73 + condTag c
  | .cmovcc c => 83 + condTag c
  | .jcc c => 93 + condTag c

def Mnemonic.ofTag? : Nat → Option Mnemonic
  | 0 => some .add | 1 => some .adc | 2 => some .or | 3 => some .and
  | 4 => some .sub | 5 => some .sbb | 6 => some .xor | 7 => some .cmp
  | 8 => some .test | 9 => some .not | 10 => some .neg | 11 => some .dec
  | 12 => some .shl | 13 => some .shr | 14 => some .sar | 15 => some .rol
  | 16 => some .ror | 17 => some .bswap | 18 => some .bsr | 19 => some .lzcnt
  | 20 => some .tzcnt | 21 => some .mov | 22 => some .movzx | 23 => some .movsx
  | 24 => some .movsxd | 25 => some .lea | 26 => some .imul | 27 => some .mul
  | 28 => some .div | 29 => some .idiv | 30 => some .cdq | 31 => some .cqo
  | 32 => some .push | 33 => some .pop | 34 => some .call | 35 => some .jmp
  | 36 => some .ret | 37 => some .movdqu | 38 => some .movdqa | 39 => some .pxor
  | 40 => some .por | 41 => some .pand | 42 => some .paddb | 43 => some .paddd
  | 44 => some .paddq | 45 => some .psubb | 46 => some .psubd | 47 => some .pslld
  | 48 => some .psrld | 49 => some .punpckldq | 50 => some .punpckhdq
  | 51 => some .pshufd | 52 => some .pcmpeqb | 53 => some .pcmpeqd
  | 54 => some .pmovmskb | 55 => some .movd | 56 => some .movq
  | 57 => some .pshufb | 58 => some .popcnt | 59 => some .aesenc
  | 60 => some .aesenclast | 61 => some .aesdec | 62 => some .aesdeclast
  | 63 => some .aesimc | 64 => some .aeskeygenassist | 65 => some .pclmulqdq
  | 66 => some .rorx | 67 => some .shlx | 68 => some .shrx | 69 => some .sarx
  | 70 => some .mulx | 71 => some .adcx | 72 => some .adox
  | n =>
    if n < 83 then (condOfTag? (n - 73)).map .setcc
    else if n < 93 then (condOfTag? (n - 83)).map .cmovcc
    else (condOfTag? (n - 93)).map .jcc

theorem Mnemonic.ofTag_toTag (m : Mnemonic) : Mnemonic.ofTag? m.toTag = some m := by
  cases m with
  | setcc c => cases c <;> rfl
  | cmovcc c => cases c <;> rfl
  | jcc c => cases c <;> rfl
  | _ => rfl

theorem Mnemonic.toTag_inj {a b : Mnemonic} (h : a.toTag = b.toTag) : a = b := by
  have ha := Mnemonic.ofTag_toTag a
  have hb := Mnemonic.ofTag_toTag b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

instance : DecidableEq Mnemonic := fun a b =>
  if h : a.toTag = b.toTag then isTrue (Mnemonic.toTag_inj h)
  else isFalse fun hab => h (hab ▸ rfl)

instance : BEq Mnemonic := instBEqOfDecidableEq

/-- Hardware ISA tier required to execute a table row:
- `base`: portable x86-64-v1 + SSE2 (guaranteed on every 64-bit x86 CPU);
- `ssse3`: Supplemental SSE3 (`pshufb`);
- `sse42`: SSE4.2 / POPCNT (`popcnt`);
- `aesni`: AES-NI 128-bit cryptographic instructions (`aesenc`, `aesdec`, `aesimc`, `aeskeygenassist`);
- `pclmulqdq`: Carry-Less Multiplication (`pclmulqdq`, CPUID.01H:ECX.PCLMULQDQ[bit 1]);
- `abm`: Advanced Bit Manipulation / LZCNT (`lzcnt`, CPUID.80000001H:ECX.LZCNT[bit 5]; distinct from
  `bmi2` because CPUs lacking ABM/LZCNT silently execute `F3 0F BD` as variable-time `bsr`);
- `bmi1`: Bit Manipulation 1 (`tzcnt`, CPUID.(EAX=07H,ECX=0H):EBX.BMI1[bit 3]; distinct from `bmi2`
  because CPUs lacking BMI1 silently execute `F3 0F BC` as variable-time `bsf`);
- `bmi2`: Bit Manipulation 2 (`rorx`, `shlx`, `shrx`, `sarx`, `mulx`);
- `adx`: Multi-Precision Add-Carry Extensions (`adcx`, `adox`);
- `avx2`: 256-bit AVX2 (`ymm` vector operations);
- `avx512f`..`avx512ifma`: AVX-512 foundation and Ice Lake+ / Zen 4+ vector extensions;
- `gfni`, `vaes`, `vpclmulqdq`, `shani`: vector/crypto acceleration extensions. -/
inductive IsaTier where
  | base | ssse3 | sse42 | aesni | pclmulqdq | abm | bmi1 | bmi2 | adx | avx2
  | avx512f | avx512cd | avx512bw | avx512dq | avx512vl
  | avx512vbmi | avx512vbmi2 | avx512bitalg | avx512vpopcntdq | avx512vnni | avx512ifma
  | gfni | vaes | vpclmulqdq | shani
  deriving Repr, Inhabited

def IsaTier.toTag : IsaTier → Nat
  | .base => 0 | .ssse3 => 1 | .sse42 => 2 | .aesni => 3 | .pclmulqdq => 4
  | .abm => 5 | .bmi1 => 6 | .bmi2 => 7 | .adx => 8 | .avx2 => 9
  | .avx512f => 10 | .avx512cd => 11 | .avx512bw => 12 | .avx512dq => 13
  | .avx512vl => 14 | .avx512vbmi => 15 | .avx512vbmi2 => 16 | .avx512bitalg => 17
  | .avx512vpopcntdq => 18 | .avx512vnni => 19 | .avx512ifma => 20
  | .gfni => 21 | .vaes => 22 | .vpclmulqdq => 23 | .shani => 24

def IsaTier.ofTag? : Nat → Option IsaTier
  | 0 => some .base | 1 => some .ssse3 | 2 => some .sse42 | 3 => some .aesni
  | 4 => some .pclmulqdq | 5 => some .abm | 6 => some .bmi1 | 7 => some .bmi2
  | 8 => some .adx | 9 => some .avx2 | 10 => some .avx512f | 11 => some .avx512cd
  | 12 => some .avx512bw | 13 => some .avx512dq | 14 => some .avx512vl
  | 15 => some .avx512vbmi | 16 => some .avx512vbmi2 | 17 => some .avx512bitalg
  | 18 => some .avx512vpopcntdq | 19 => some .avx512vnni | 20 => some .avx512ifma
  | 21 => some .gfni | 22 => some .vaes | 23 => some .vpclmulqdq | 24 => some .shani
  | _ => none

theorem IsaTier.ofTag_toTag (t : IsaTier) : IsaTier.ofTag? t.toTag = some t := by
  cases t <;> rfl

theorem IsaTier.toTag_inj {a b : IsaTier} (h : a.toTag = b.toTag) : a = b := by
  have ha := IsaTier.ofTag_toTag a
  have hb := IsaTier.ofTag_toTag b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

instance : DecidableEq IsaTier := fun a b =>
  if h : a.toTag = b.toTag then isTrue (IsaTier.toTag_inj h)
  else isFalse fun hab => h (hab ▸ rfl)

instance : BEq IsaTier := instBEqOfDecidableEq

/-- SDM "Op/En" encoding classes: which operand lives in ModRM.rm, ModRM.reg,
the opcode's low three bits, or the immediate. -/
inductive OpEn where
  /-- `op r/m, r` -/
  | MR
  /-- `op r, r/m` -/
  | RM
  /-- `op r/m, imm` with ModRM.reg an opcode extension -/
  | MI
  /-- `op r/m, imm8` (sign-extended) with ModRM.reg an opcode extension -/
  | MI8
  /-- `op r/m` with ModRM.reg an opcode extension -/
  | M
  /-- `op r/m, cl` with ModRM.reg an opcode extension; `cl` is implicit -/
  | MC
  /-- `op r, imm` with the register in the opcode -/
  | OI
  /-- `op r` with the register in the opcode -/
  | O
  /-- `op r, r/m, imm` -/
  | RMI
  /-- `op r, r/m, imm8` (sign-extended) -/
  | RMI8
  /-- `op r, r/m, vvvv` (VEX 3-operand: ModRM.reg, ModRM.rm, VEX.vvvv) -/
  | RMV
  /-- `op vvvv, r, r/m` (VEX 3-operand: VEX.vvvv, ModRM.reg, ModRM.rm) -/
  | VRM
  /-- `op rel32` -/
  | D32
  /-- no operands -/
  | ZO
  deriving Repr, Inhabited

def OpEn.toTag : OpEn → Nat
  | .MR => 0 | .RM => 1 | .MI => 2 | .MI8 => 3 | .M => 4 | .MC => 5
  | .OI => 6 | .O => 7 | .RMI => 8 | .RMI8 => 9 | .RMV => 10 | .VRM => 11
  | .D32 => 12 | .ZO => 13

def OpEn.ofTag? : Nat → Option OpEn
  | 0 => some .MR | 1 => some .RM | 2 => some .MI | 3 => some .MI8
  | 4 => some .M | 5 => some .MC | 6 => some .OI | 7 => some .O
  | 8 => some .RMI | 9 => some .RMI8 | 10 => some .RMV | 11 => some .VRM
  | 12 => some .D32 | 13 => some .ZO
  | _ => none

theorem OpEn.ofTag_toTag (e : OpEn) : OpEn.ofTag? e.toTag = some e := by
  cases e <;> rfl

theorem OpEn.toTag_inj {a b : OpEn} (h : a.toTag = b.toTag) : a = b := by
  have ha := OpEn.ofTag_toTag a
  have hb := OpEn.ofTag_toTag b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

instance : DecidableEq OpEn := fun a b =>
  if h : a.toTag = b.toTag then isTrue (OpEn.toTag_inj h)
  else isFalse fun hab => h (hab ▸ rfl)

instance : BEq OpEn := instBEqOfDecidableEq

/-- One table row: one opcode at one operand size. -/
structure Op where
  mn : Mnemonic
  w : Width
  form : OpEn
  src : Width := w
  deriving DecidableEq, Repr, Inhabited

instance : BEq Op := instBEqOfDecidableEq

/-- Rows that transfer control have dedicated typed constructors and byte
effects. -/
def Op.control (o : Op) : Bool :=
  match o.mn with
  | .call | .jmp | .jcc _ | .ret => true
  | _ => false

/-- Rows that read flags as data (`setcc`, `cmovcc`, `adc`, `sbb`). The typed
machine has no flags, so they run only as the consumer of a fused pair. -/
def Op.consumer (o : Op) : Bool :=
  match o.mn with
  | .setcc _ | .cmovcc _ | .adc | .sbb | .adcx | .adox => true
  | _ => false

/-- Rows the typed machine runs alone: neither control nor flag consumers. -/
def Op.linear (o : Op) : Bool :=
  match o.mn with
  | .call | .jmp | .jcc _ | .ret | .setcc _ | .cmovcc _ | .adc | .sbb | .adcx | .adox => false
  | _ => true

/-! ## Operands -/

/-- A machine operand. Immediates are stored in their canonical 64-bit form:
the sign extension of the bits the encoding carries. -/
inductive Arg where
  | reg (register : GPR)
  | xmm (register : XMM)
  | mem (address : MemAddr)
  | imm (value : Word)
  deriving DecidableEq, Repr, Inhabited

instance : BEq Arg := instBEqOfDecidableEq

/-- As byte registers, codes 4–7 name AH–BH unless a REX prefix is present;
with REX they name SPL, BPL, SIL and DIL. -/
def GPR.highByteCode : GPR → Bool
  | .rsp | .rbp | .rsi | .rdi => true
  | _ => false

inductive ImmKind where
  | none | imm8 | imm16 | imm32 | imm64
  deriving DecidableEq, Repr, Inhabited

instance : BEq ImmKind := instBEqOfDecidableEq

def ImmKind.bytes : ImmKind → Nat
  | .none => 0
  | .imm8 => 1
  | .imm16 => 2
  | .imm32 => 4
  | .imm64 => 8

def signExtend8 (value : UInt8) : Word :=
  let raw := value.toUInt64
  if value < 0x80 then raw else raw ||| 0xffffffffffffff00

def signExtend16 (value : UInt16) : Word :=
  let raw := value.toUInt64
  if value < 0x8000 then raw else raw ||| 0xffffffffffff0000

/-- The 64-bit value an immediate field of this kind denotes. -/
def ImmKind.norm : ImmKind → Word → Word
  | .none, value => value
  | .imm8, value => signExtend8 value.toUInt8
  | .imm16, value => signExtend16 value.toUInt16
  | .imm32, value => signExtend32 value.toUInt32
  | .imm64, value => value

/-- Sign-extend the low `width` bits to 64 bits. -/
def Width.signExtend (width : Width) (value : Word) : Word :=
  let v := width.truncate value
  match width with
  | .w8 => signExtend8 v.toUInt8
  | .w16 => signExtend16 v.toUInt16
  | .w32 => signExtend32 v.toUInt32
  | .w64 => v

/-- Reverse the bytes of the low `width` bits (`BSWAP` at `.w32` and `.w64`). -/
def Width.bswap (width : Width) (value : Word) : Word :=
  let v := width.truncate value
  let b0 := v &&& 0xff
  let b1 := (v >>> 8) &&& 0xff
  let b2 := (v >>> 16) &&& 0xff
  let b3 := (v >>> 24) &&& 0xff
  let b4 := (v >>> 32) &&& 0xff
  let b5 := (v >>> 40) &&& 0xff
  let b6 := (v >>> 48) &&& 0xff
  let b7 := (v >>> 56) &&& 0xff
  match width with
  | .w8 => b0
  | .w16 => (b0 <<< 8) ||| b1
  | .w32 => (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
  | .w64 =>
      (b0 <<< 56) ||| (b1 <<< 48) ||| (b2 <<< 40) ||| (b3 <<< 32) |||
        (b4 <<< 24) ||| (b5 <<< 16) ||| (b6 <<< 8) ||| b7

inductive ArgKind where
  | reg | xmm | mem | imm8 | imm16 | imm32 | imm64 | rel32
  deriving DecidableEq, Repr, Inhabited

instance : BEq ArgKind := instBEqOfDecidableEq

/-- Scale bits have no effect without an index; the canonical address
records scale one. -/
def MemAddr.canonical (address : MemAddr) : Bool :=
  address.index.isSome || address.scale == .one

def ArgKind.accepts : ArgKind → Arg → Bool
  | .reg, .reg _ => true
  | .xmm, .xmm _ => true
  | .mem, .mem address => address.canonical
  | .imm8, .imm value => ImmKind.imm8.norm value == value
  | .imm16, .imm value => ImmKind.imm16.norm value == value
  | .imm32, .imm value | .rel32, .imm value => ImmKind.imm32.norm value == value
  | .imm64, .imm _ => true
  | _, _ => false

inductive Role where
  | read | write | readWrite
  /-- The slot contributes its effective address, not its contents (`lea`). -/
  | address
  deriving DecidableEq, Repr, Inhabited

instance : BEq Role := instBEqOfDecidableEq

structure Slot where
  kinds : List ArgKind
  width : Width
  role : Role
  vec : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : BEq Slot := instBEqOfDecidableEq

/-- Memory footprint size of a slot in bytes (`16` for 128-bit vector slots). -/
def Slot.bytes (s : Slot) : Nat :=
  if s.vec then 16 else s.width.bytes

/-- Whether a slot exclusively names an XMM register. -/
def Slot.isXmm (s : Slot) : Bool :=
  s.kinds == [.xmm]

/-- Implicit stack traffic through `rsp`. -/
inductive StackEffect where
  | none | push | pop
  deriving DecidableEq, Repr, Inhabited

instance : BEq StackEffect := instBEqOfDecidableEq

/-- An implicit register operand: `div`'s `rax`/`rdx`, or a shift's `cl`.
Reads see the full register (the semantics truncates); writes follow the
width's partial-register rule, like explicit register slots. -/
structure Implicit where
  reg : GPR
  width : Width
  role : Role
  deriving DecidableEq, Repr, Inhabited

instance : BEq Implicit := instBEqOfDecidableEq

def Role.reads : Role → Bool
  | .read | .readWrite => true
  | .write | .address => false

def Role.writes : Role → Bool
  | .write | .readWrite => true
  | .read | .address => false

/-! ## Flags -/

inductive Flag where
  | cf | zf | sf | of
  deriving DecidableEq, Repr, Inhabited

instance : BEq Flag := instBEqOfDecidableEq

inductive FlagEffect where
  | set | undefined | unchanged
  deriving DecidableEq, Repr, Inhabited

instance : BEq FlagEffect := instBEqOfDecidableEq

/-- The value of one flag after a row with this effect. -/
def FlagEffect.pick : FlagEffect → Option Bool → Option Bool → Option Bool
  | .set, _, computed => computed
  | .unchanged, before, _ => before
  | .undefined, _, _ => none

namespace ByteEval

/-- The four condition flags read by emitted branches. `none` is undefined;
reading an undefined flag is a fault, never a guess. -/
structure Flags where
  carry : Option Bool := none
  zero : Option Bool := none
  sign : Option Bool := none
  overflow : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

instance : BEq Flags := instBEqOfDecidableEq

def Flags.test (flags : Flags) : Condition → Option Bool
  | .eq => flags.zero
  | .ne => flags.zero.map not
  | .unsignedLt => flags.carry
  | .unsignedLe => do return (← flags.carry) || (← flags.zero)
  | .unsignedGt => do return !((← flags.carry) || (← flags.zero))
  | .unsignedGe => flags.carry.map not
  | .signedLt => do return (← flags.sign) ^^ (← flags.overflow)
  | .signedLe => do return ((← flags.sign) ^^ (← flags.overflow)) || (← flags.zero)
  | .signedGt => do return !(((← flags.sign) ^^ (← flags.overflow)) || (← flags.zero))
  | .signedGe => do return !((← flags.sign) ^^ (← flags.overflow))

def Flags.get (flags : Flags) : Flag → Option Bool
  | .cf => flags.carry
  | .zf => flags.zero
  | .sf => flags.sign
  | .of => flags.overflow

/-- What a row's semantics may observe: only the flags it declares. -/
def Flags.restrict (reads : List Flag) (flags : Flags) : Flags :=
  { carry := if reads.contains .cf then flags.carry else none
    zero := if reads.contains .zf then flags.zero else none
    sign := if reads.contains .sf then flags.sign else none
    overflow := if reads.contains .of then flags.overflow else none }

/-- Flags after a row: `set` flags from the semantics, `unchanged` flags
from before, `undefined` flags unknown. -/
def Flags.merge (effect : Flag → FlagEffect) (before computed : Flags) : Flags :=
  { carry := (effect .cf).pick before.carry computed.carry
    zero := (effect .zf).pick before.zero computed.zero
    sign := (effect .sf).pick before.sign computed.sign
    overflow := (effect .of).pick before.overflow computed.overflow }

def resultFlags (result : BitVec bits) (carry overflow : Bool) : Flags :=
  ⟨some carry, some (result == 0), some result.msb, some overflow⟩

def addFlags (left right : BitVec bits) : Flags :=
  resultFlags (left + right) (BitVec.uaddOverflow left right) (BitVec.saddOverflow left right)

def subFlags (left right : BitVec bits) : Flags :=
  resultFlags (left - right) (BitVec.usubOverflow left right) (BitVec.ssubOverflow left right)

def aluFlags (operation : AluOp) (width : Width) (left right : Word) : Flags :=
  let left := left.toBitVec.setWidth width.bits
  let right := right.toBitVec.setWidth width.bits
  match operation with
  | .add => addFlags left right
  | .sub => subFlags left right
  | .and => resultFlags (left &&& right) false false
  | .or => resultFlags (left ||| right) false false
  | .xor => resultFlags (left ^^^ right) false false

/-- `ADC` flags at `width` with input carry `cf`: CF is unsigned carry-out of
`left + right + cf`, OF is signed overflow, ZF and SF follow the truncated sum. -/
def adcFlags (width : Width) (left right : Word) (cf : Bool) : Flags :=
  let l := left.toBitVec.setWidth width.bits
  let r := right.toBitVec.setWidth width.bits
  let cNat : Nat := if cf then 1 else 0
  let cInt : Int := if cf then 1 else 0
  let cBV : BitVec width.bits := BitVec.ofNat width.bits cNat
  let res := l + r + cBV
  let carry := decide (2 ^ width.bits ≤ l.toNat + r.toNat + cNat)
  let overflow := decide (res.toInt ≠ l.toInt + r.toInt + cInt)
  resultFlags res carry overflow

/-- `SBB` flags at `width` with input borrow `cf`: CF is unsigned borrow-out of
`left - right - cf`, OF is signed overflow, ZF and SF follow the truncated diff. -/
def sbbFlags (width : Width) (left right : Word) (cf : Bool) : Flags :=
  let l := left.toBitVec.setWidth width.bits
  let r := right.toBitVec.setWidth width.bits
  let cNat : Nat := if cf then 1 else 0
  let cInt : Int := if cf then 1 else 0
  let cBV : BitVec width.bits := BitVec.ofNat width.bits cNat
  let res := l - r - cBV
  let carry := decide (l.toNat < r.toNat + cNat)
  let overflow := decide (res.toInt ≠ l.toInt - r.toInt - cInt)
  resultFlags res carry overflow

/-- Two- and three-operand IMUL set CF = OF = signed overflow; SF and ZF
are undefined. -/
def mulFlags (width : Width) (left right : Word) : Flags :=
  let overflow := BitVec.smulOverflow
    (left.toBitVec.setWidth width.bits) (right.toBitVec.setWidth width.bits)
  { carry := some overflow, overflow := some overflow }

/-- One-operand unsigned MUL (`F7 /4`) sets CF = OF = whether the high half
of the product is nonzero; SF and ZF are undefined. -/
def umulFlags (high : Nat) : Flags :=
  let overflow := decide (high != 0)
  { carry := some overflow, overflow := some overflow }

end ByteEval

inductive ShiftOp where
  | shl | shr | sar
  deriving DecidableEq, Repr, Inhabited

instance : BEq ShiftOp := instBEqOfDecidableEq

inductive RotateOp where
  | rol | ror
  deriving DecidableEq, Repr, Inhabited

instance : BEq RotateOp := instBEqOfDecidableEq

/-- The count a shift uses: the low five bits, or six at width 64. -/
def shiftCount (width : Width) (count : Word) : Nat :=
  (count &&& (if width == .w64 then 63 else 31)).toNat

/-- The shifted low `width` bits. A count at or above the width (possible at
widths 8 and 16) shifts every bit out. -/
def ShiftOp.apply (operation : ShiftOp) (width : Width) (value : Word) (count : Nat) : BitVec width.bits :=
  let bits := value.toBitVec.setWidth width.bits
  match operation with
  | .shl => bits <<< count
  | .shr => bits >>> count
  | .sar => bits.sshiftRight count

@[simp] theorem ShiftOp.apply_zero (operation : ShiftOp) (width : Width) (value : Word) :
    operation.apply width value 0 = value.toBitVec.setWidth width.bits := by
  cases operation <;> simp [ShiftOp.apply]

/-- The rotated low `width` bits (`ROL`/`ROR`). -/
def RotateOp.apply (operation : RotateOp) (width : Width) (value : Word) (count : Nat) : BitVec width.bits :=
  let bits := value.toBitVec.setWidth width.bits
  let r := count % width.bits
  if r == 0 then bits
  else
    match operation with
    | .rol => (bits <<< r) ||| (bits >>> (width.bits - r))
    | .ror => (bits >>> r) ||| (bits <<< (width.bits - r))

@[simp] theorem RotateOp.apply_zero (operation : RotateOp) (width : Width) (value : Word) :
    operation.apply width value 0 = value.toBitVec.setWidth width.bits := rfl

namespace ByteEval

/-- SHL/SHR/SAR flags (SDM, SAL/SAR/SHL/SHR) for a masked count. For a
nonzero count CF is the last bit shifted out, SF and ZF follow the result,
and OF is defined only for a one-bit shift. CF is left undefined once the
count reaches the width (the SDM leaves it undefined for SHL and SHR; the
model does so for SAR too). A zero count leaves every flag unchanged on
the processor (`before`); when `before` is omitted (`{}`), the flag-free
table semantics leaves them undefined, which refines any processor flags
since reading an undefined flag faults. -/
def shiftFlags (operation : ShiftOp) (width : Width) (value : Word) (count : Nat) (before : Flags := {}) : Flags :=
  if count == 0 then before
  else
    let bits := value.toBitVec.setWidth width.bits
    let result := operation.apply width value count
    let carry : Option Bool :=
      if count < width.bits then
        some (match operation with
          | .shl => bits.getLsbD (width.bits - count)
          | .shr | .sar => bits.getLsbD (count - 1))
      else none
    let overflow : Option Bool :=
      if count == 1 then
        match operation with
        | .shl => carry.map (result.msb ^^ ·)
        | .shr => some bits.msb
        | .sar => some false
      else none
    { carry, zero := some (result == 0), sign := some result.msb, overflow }

@[simp] theorem evalShift_zero_flags (operation : ShiftOp) (width : Width) (value : Word) (before : Flags) :
    shiftFlags operation width value 0 before = before := rfl

/-- ROL/ROR flags (SDM, RCL/RCR/ROL/ROR) for a masked count. When the effective
rotation `count % width.bits` is zero (including `count = 0`), no rotation bits
are moved (`before`); otherwise CF is the bit rotated into the carry (LSB of
result for ROL, MSB of result for ROR) and OF is defined for a one-bit rotate.
SF and ZF are unaffected. -/
def rotateFlags (operation : RotateOp) (width : Width) (value : Word) (count : Nat) (before : Flags := {}) : Flags :=
  if count % width.bits == 0 then before
  else
    let result := operation.apply width value count
    let carry : Bool :=
      match operation with
      | .rol => result.getLsbD 0
      | .ror => result.msb
    let overflow : Option Bool :=
      if count == 1 then
        some (match operation with
          | .rol => result.msb ^^ carry
          | .ror => result.msb ^^ result.getLsbD (width.bits - 2))
      else none
    { before with carry := some carry, overflow }

@[simp] theorem evalRotate_zero_flags (operation : RotateOp) (width : Width) (value : Word) (before : Flags) :
    rotateFlags operation width value 0 before = before := by
  simp [rotateFlags]

/-- Flag refinement: every flag defined in `model` has the same value in `hw`. -/
def Flags.Refines (model hw : Flags) : Prop :=
  ∀ f b, model.get f = some b → hw.get f = some b

theorem evalShift_zero_flags_refines (operation : ShiftOp) (width : Width) (value : Word) (before : Flags) :
    Flags.Refines (shiftFlags operation width value 0) (shiftFlags operation width value 0 before) := by
  intro f b h
  cases f <;> simp [shiftFlags, Flags.get] at h

theorem evalRotate_zero_flags_refines (operation : RotateOp) (width : Width) (value : Word) (before : Flags) :
    Flags.Refines (rotateFlags operation width value 0) (rotateFlags operation width value 0 before) := by
  intro f b h
  cases f <;> simp [rotateFlags, Flags.get] at h

end ByteEval

def Condition.reads : Condition → List Flag
  | .eq | .ne => [.zf]
  | .unsignedLt | .unsignedGe => [.cf]
  | .unsignedLe | .unsignedGt => [.cf, .zf]
  | .signedLt | .signedGe => [.sf, .of]
  | .signedLe | .signedGt => [.sf, .of, .zf]

/-! ## Semantics and encoding descriptors -/

def AluOp.eval (operation : AluOp) (left right : Word) : Word :=
  match operation with
  | .add => left + right
  | .sub => left - right
  | .and => left &&& right
  | .or => left ||| right
  | .xor => left ^^^ right

inductive SemFault where
  | undefinedCondition (condition : Condition)
  /-- `#DE`: a zero divisor or a quotient that does not fit. -/
  | divideError
  deriving DecidableEq, Repr, Inhabited

instance : BEq SemFault := instBEqOfDecidableEq

structure SemIn where
  /-- Values of the read slots in order, then the implicit registers read,
  then an implicit popped word. -/
  args : List Word
  /-- The flags the row declares in `flagsIn`; the rest are undefined. -/
  flags : ByteEval.Flags

structure SemOut where
  /-- Values for the written slots in order (or the pushed word). -/
  results : List Word
  /-- Values for the implicit registers written, in order. -/
  implicit : List Word := []
  /-- Values of the flags the row sets; the rest are ignored. -/
  flags : ByteEval.Flags := {}
  /-- For conditional control rows: whether the branch is taken. -/
  taken : Option Bool := none

inductive LegacyPrefix where
  | none | p66 | pF2 | pF3
  deriving DecidableEq, Repr, Inhabited

instance : BEq LegacyPrefix := instBEqOfDecidableEq

def LegacyPrefix.code : LegacyPrefix → Nat
  | .none => 0
  | .p66 => 1
  | .pF2 => 2
  | .pF3 => 3

def LegacyPrefix.bytes : LegacyPrefix → List UInt8
  | .none => []
  | .p66 => [0x66]
  | .pF2 => [0xf2]
  | .pF3 => [0xf3]

/-- VEX `pp` field encoding (`00`=none, `01`=66, `10`=F3, `11`=F2). -/
@[simp] def LegacyPrefix.vexPP : LegacyPrefix → Nat
  | .none => 0
  | .p66 => 1
  | .pF3 => 2
  | .pF2 => 3

/-- Value carried by a vector-row semantic input or output slot. -/
inductive RegVal where
  | word (w : Word)
  | vec (v : Vec128)
  deriving DecidableEq, Repr, Inhabited

instance : BEq RegVal := instBEqOfDecidableEq

def RegVal.asVec : RegVal → Vec128
  | .vec v => v
  | .word _ => 0

def RegVal.asWord : RegVal → Word
  | .word w => w
  | .vec _ => 0

/-- Register operand in either the GPR or XMM bank (both share x86-64's 4-bit
ModRM/REX encoding). -/
inductive RegOp where
  | gpr (register : GPR)
  | xmm (register : XMM)
  deriving DecidableEq, Repr, Inhabited

instance : BEq RegOp := instBEqOfDecidableEq

def RegOp.toArg : RegOp → Arg
  | .gpr r => .reg r
  | .xmm r => .xmm r

def RegOp.highByteCode : RegOp → Bool
  | .gpr r => r.highByteCode
  | .xmm _ => false

def Arg.regOp? : Arg → Option RegOp
  | .reg r => some (.gpr r)
  | .xmm r => some (.xmm r)
  | _ => none

inductive OpMap where
  | legacy | x0F | x0F38 | x0F3A | vex0F | vex0F38 | vex0F3A
  deriving DecidableEq, Repr, Inhabited

instance : BEq OpMap := instBEqOfDecidableEq

@[simp] def OpMap.isVex : OpMap → Bool
  | .vex0F | .vex0F38 | .vex0F3A => true
  | .legacy | .x0F | .x0F38 | .x0F3A => false

/-- VEX `mmmmm` 5-bit map selector (`1`=`0F`, `2`=`0F38`, `3`=`0F3A`). -/
@[simp] def OpMap.vexMapCode : OpMap → Nat
  | .vex0F => 1
  | .vex0F38 => 2
  | .vex0F3A => 3
  | _ => 0

@[simp] def OpMap.bytes : OpMap → List UInt8
  | .legacy => []
  | .x0F => [0x0f]
  | .x0F38 => [0x0f, 0x38]
  | .x0F3A => [0x0f, 0x3a]
  | .vex0F | .vex0F38 | .vex0F3A => []

inductive ModRMUse where
  | none
  /-- ModRM.reg holds a register operand. -/
  | reg
  /-- ModRM.reg holds an opcode extension `/d`. -/
  | digit (value : Nat)
  deriving DecidableEq, Repr, Inhabited

instance : BEq ModRMUse := instBEqOfDecidableEq

inductive Emb where
  | none
  /-- The register operand lives in the opcode's low three bits. -/
  | regLow3
  deriving DecidableEq, Repr, Inhabited

instance : BEq Emb := instBEqOfDecidableEq

structure EncDesc where
  lprefix : LegacyPrefix := .none
  rexW : Bool := false
  map : OpMap := .legacy
  opcode : UInt8
  modrm : ModRMUse := .none
  emb : Emb := .none
  imm : ImmKind := .none
  /-- The ModRM.reg or opcode register is a byte register: without REX,
  codes 4–7 would name AH–BH, so REX is emitted for SPL–DIL. -/
  byteReg : Bool := false
  /-- The ModRM.rm register (when mod = 3) is a byte register. -/
  byteRM : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : BEq EncDesc := instBEqOfDecidableEq

structure OpDesc where
  slots : List Slot
  /-- Implicit register operands, read after the slots and written after
  them. -/
  implicit : List Implicit := []
  stack : StackEffect := .none
  /-- The one semantic function, shared by the typed and byte machines. -/
  sem : SemIn → Except SemFault SemOut
  /-- Optional total 128-bit vector semantic function (zero flags read/written,
  zero semantic faults). Scalar rows leave this `none`. -/
  vecSem : Option (List RegVal → List RegVal) := none
  flagsOut : Flag → FlagEffect := fun _ => .unchanged
  flagsIn : List Flag := []
  /-- A decidable precondition under which `sem` cannot fault. -/
  safe : SemIn → Bool := fun _ => true
  enc : EncDesc
  /-- The Intel-syntax mnemonic LLVM prints for the row. -/
  mnemonic : String

end IxCC.X86
