-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Map.Move
public import X86.Encode.Map.Exchange
public import X86.Encode.Map.StackInstr
public import X86.Encode.Map.Arithmetic
public import X86.Encode.Map.Shift
public import X86.Encode.Map.BitOps
public import X86.Encode.Map.Branch
public import X86.Encode.Map.FarInstr
public import X86.Encode.Map.StringInstr
public import X86.Encode.Map.PortInstr
public import X86.Encode.Map.FlagInstr
public import X86.Encode.Map.SegmentInstr
public import X86.Encode.Map.CacheInstr
public import X86.Encode.Map.X87Instr
public import X86.Encode.Map.MmxMove
public import X86.Encode.Map.SimdMove
public import X86.Encode.Map.SimdInt
public import X86.Encode.Map.SimdCompare
public import X86.Encode.Map.SimdShuffle
public import X86.Encode.Map.Opmask
public import X86.Encode.Map.SimdFloat
public import X86.Encode.Map.SimdMath
public import X86.Encode.Map.SimdConvert
public import X86.Encode.Map.Crypto
public import X86.Encode.Map.Amx
public import X86.Encode.Map.StateInstr
public import X86.Encode.Map.SystemInstr
public import X86.Encode.Map.Privileged
public import X86.Encode.Map.WaitInstr
public import X86.Encode.Map.TsxInstr
public import X86.Encode.Map.CetInstr
public import X86.Encode.Map.UintrInstr
public import X86.Encode.Map.Virtualization
public import X86.Encode.Map.Confidential

/-! From an instruction to bytes: `add rax, rcx` is `48 01 C8`. -/

@[expose] public section
namespace X86
namespace Encode
open Insn Decode

/-- The ways to write an instruction: one form for each decoder line that reads it, except a few
aliases that the encoder never writes. Among forms of equal length `encode` takes the first. -/
def forms : Instr → List Form
  | .move i => moveForms i
  | .exchange i => exchangeForms i
  | .stack i => stackForms i
  | .arithmetic i => arithmeticForms i
  | .shift i => shiftForms i
  | .bitOps i => bitOpsForms i
  | .branch i => branchForms i
  | .far i => farForms i
  | .string i => stringForms i
  | .port i => portForms i
  | .flag i => flagForms i
  | .segment i => segmentForms i
  | .cache i => cacheForms i
  | .x87 i => x87Forms i
  | .mmxMove i => mmxMoveForms i
  | .simdMove i => simdMoveForms i
  | .simdInt i => simdIntForms i
  | .simdCompare i => simdCompareForms i
  | .simdShuffle i => simdShuffleForms i
  | .opmask i => opmaskForms i
  | .simdFloat i => simdFloatForms i
  | .simdMath i => simdMathForms i
  | .simdConvert i => simdConvertForms i
  | .crypto i => cryptoForms i
  | .amx i => amxForms i
  | .state i => stateForms i
  | .system i => systemForms i
  | .privileged i => privilegedForms i
  | .wait i => waitForms i
  | .tsx i => tsxForms i
  | .cet i => cetForms i
  | .uintr i => uintrForms i
  | .vmx i => vmxForms i
  | .svm i => svmForms i
  | .confidential i => confidentialForms i

/-- The first of the shortest. -/
def leastBytes : List (List Byte) → Option (List Byte)
  | [] => none
  | bytes :: rest =>
    some (((leastBytes rest).filter fun other => other.length <ᵇ bytes.length).getD bytes)

/-- Forms that assemblers avoid outside 16-bit code: 16-bit MOVSXD and XBEGIN, and MOVQ with memory
through REX.W. -/
def Form.unusual (f : Form) : Bool :=
  (f.operands.size == some .b16 &&
    (f.opcode == 0x63 || f.variant.conditions.contains (.modrm 0xF8))) ||
  (f.rm.isMemory && f.variant.conditions.contains (.w .size64) &&
    [0x0F6E, 0x0F7E].contains f.opcode)

/-- The shortest bytes, of a usual form if there is one. -/
def best (write : Form → Option (List Byte)) (fs : List Form) : Option (List Byte) :=
  (leastBytes ((fs.filter (!·.unusual)).filterMap write)).or (leastBytes (fs.filterMap write))

/-- Each form with each width of displacement. Bytes may repeat. -/
def everyWidth (write : Nat → Form → Option (List Byte)) (fs : List Form) : List (List Byte) :=
  [0, 1, 2].flatMap fun least => fs.filterMap (write least)

end Encode
open Decode Encode

/-- The bytes of each form that the dialect allows, with each width of displacement. The list may
repeat bytes. Another dialect may decode them differently. -/
def encodings (d : Dialect) (i : Instr) : List (List Byte) :=
  everyWidth (Form.bytes · d) (forms i)

/-- The shortest of the encodings without a forced displacement, preferring forms that assemblers
use, or `none` if the dialect has none. Offsets, as of a jump or a RIP-relative address, count from
the end of the instruction, so the length chosen changes what they reach. A displacement must be
sign-extended, as the decoder returns it: address C0100000 in 32-bit code is FFFFFFFFC0100000. -/
def encode (d : Dialect) (i : Instr) : Option (List Byte) :=
  best (Form.bytes 0 d) (forms i)

end X86
