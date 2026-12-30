import IxCC.X86.ByteEval

/-!
# Certified `x86-64` ISA Specification Syntax (`IxCC.X86.Spec.Syntax`)

Tight, self-contained, **`Choice`-free** specification vocabulary for the exact
`x86-64` instruction subset emitted by `IxCC` (`IxCC.X86.Op.rows`).

Design invariants (matching `W2-G` / `PLAN-1.0-CONSOLIDATED.md`):
- Zero imports from `tools/x86-model-diff/vendor/X86/` (which remains strictly
  an off-TCB differential oracle).
- Zero `Choice.free` nondeterminism oracle or random-fill parameters: defined
  flags are `some b` and architecturally undefined flags are `none`
  (reading an undefined flag faults explicitly rather than guessing).
- Flat canonical 64-bit user-space address check `isCanonicalAddr` matches
  Linux x86-64 `TASK_SIZE` (`a < 2^47`, bit 47 = 0).
- Explicit typed audit inventory (`flagRefinementAuditRows` and `bsrZeroAuditRow`)
  recording the 40 shift/rotate flag-refinement rows and `ROW [273] bsr w64 RM`
  observed by `tools/x86-model-diff` (zero JSON).
-/

set_option autoImplicit false

namespace IxCC.X86.Spec

open IxCC.X86

/-- Canonical low-half user-space virtual address on `x86-64-linux`
(`0 ≤ a < 2^47`, matching 4-level paging `TASK_SIZE_MAX` and `ThreadLayout`). -/
def isCanonicalUserAddr (addr : Word) : Bool :=
  decide (addr.toNat < 2 ^ 47)

/-- Canonical 48-bit sign-extended virtual address on `x86-64`
(bits `[63:47]` all `0` or all `1`). -/
def isCanonicalAddr (addr : Word) : Bool :=
  let hi := addr.toNat / 2 ^ 47
  hi == 0 || hi == 0x1ffff

theorem isCanonicalAddr_of_user {addr : Word} (h : isCanonicalUserAddr addr = true) :
    isCanonicalAddr addr = true := by
  simp only [isCanonicalUserAddr, decide_eq_true_eq] at h
  simp only [isCanonicalAddr, Nat.div_eq_of_lt h, beq_self_eq_true, Bool.true_or]

/-- Deterministic architectural fault vocabulary for the `Choice`-free spec.
`undefinedFlag` covers reading an undefined flag (e.g. `jcc`/`setcc`/`cmovcc`
or `adc`/`sbb`/`adcx`/`adox` on `none`, as well as `bsr` on `src = 0` when
enforcing `bsrSafe`). -/
inductive SpecFault where
  | memory (fault : MemoryFault)
  | decode (rip : Word)
  | undefinedFlag (condition : Condition)
  | divideError
  | reservedMxcsr (val : UInt32)
  | unaligned64 (addr : Word)
  | nonCanonicalRip (rip : Word)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Translate a `ByteEval.Fault` into a `SpecFault`. -/
def SpecFault.ofByte : ByteEval.Fault → SpecFault
  | .memory fault => .memory fault
  | .decode rip => .decode rip
  | .undefinedCondition condition => .undefinedFlag condition
  | .divideError => .divideError
  | .reservedMxcsr val => .reservedMxcsr val
  | .unaligned64 addr => .unaligned64 addr

/-- Translate a `SpecFault` back into a `ByteEval.Fault` (for flat-RIP faults). -/
def SpecFault.toByte? : SpecFault → Option ByteEval.Fault
  | .memory fault => some (.memory fault)
  | .decode rip => some (.decode rip)
  | .undefinedFlag condition => some (.undefinedCondition condition)
  | .divideError => some .divideError
  | .reservedMxcsr val => some (.reservedMxcsr val)
  | .unaligned64 addr => some (.unaligned64 addr)
  | .nonCanonicalRip _ => none

@[simp] theorem SpecFault.toByte?_ofByte (f : ByteEval.Fault) :
    (SpecFault.ofByte f).toByte? = some f := by
  cases f <;> rfl

/-- Exact deterministic architectural state for the `Choice`-free `x86-64` spec.
No `Choice`, `Rng`, or microarchitectural fields exist anywhere in this state. -/
structure SpecState where
  gprs : GPR → Word
  xmms : XMM → Vec128
  zmms : ZMMRegisters := ZMMRegisters.zero
  mem : Memory
  rip : Word
  flags : ByteEval.Flags := {}

/-- Embed a `ByteEval.State` into `SpecState`. -/
def SpecState.ofByte (s : ByteEval.State) : SpecState where
  gprs := s.core.registers
  xmms := s.core.xmms
  zmms := s.core.zmms
  mem := s.core.memory
  rip := s.rip
  flags := s.flags

/-- Project a `SpecState` back into `ByteEval.State`. -/
def SpecState.toByte (s : SpecState) : ByteEval.State where
  core := { registers := s.gprs, xmms := s.xmms, zmms := s.zmms, memory := s.mem }
  rip := s.rip
  flags := s.flags

@[simp] theorem SpecState.toByte_ofByte (s : ByteEval.State) :
    (SpecState.ofByte s).toByte = s := by
  cases s with
  | mk core rip flags =>
    cases core
    rfl

@[simp] theorem SpecState.ofByte_toByte (s : SpecState) :
    SpecState.ofByte s.toByte = s := by
  cases s
  rfl

/-- Decoded instruction representation in the `Spec` layer. -/
structure SpecInsn where
  op : Op
  args : List Arg
  length : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def SpecInsn.ofDecoded (d : Decode.Decoded) : SpecInsn :=
  match d.operation with
  | .op o args => ⟨o, args, d.length⟩

def SpecInsn.toDecoded (i : SpecInsn) : Decode.Decoded :=
  ⟨.op i.op i.args, i.length⟩

@[simp] theorem SpecInsn.toDecoded_ofDecoded (d : Decode.Decoded) :
    (SpecInsn.ofDecoded d).toDecoded = d := by
  cases d with
  | mk op len =>
    cases op
    rfl

@[simp] theorem SpecInsn.ofDecoded_toDecoded (i : SpecInsn) :
    SpecInsn.ofDecoded i.toDecoded = i := by
  cases i
  rfl

/-- Classified instruction family in the certified `x86-64` subset. -/
inductive InsnFamily where
  | callRel
  | jmpRel
  | jccRel (condition : Condition)
  | ret
  | alu
  | carry
  | shift
  | rotate
  | move
  | mulDiv
  | bitOp
  | condData
  | stack
  | vec
  | bmi2
  deriving BEq, DecidableEq, Repr, Inhabited

def classifyOp (o : Op) : InsnFamily :=
  match o.mn with
  | .call => .callRel
  | .jmp => .jmpRel
  | .jcc c => .jccRel c
  | .ret => .ret
  | .add | .or | .and | .sub | .xor | .cmp | .test | .not | .neg | .dec => .alu
  | .adc | .sbb | .adcx | .adox => .carry
  | .shl | .shr | .sar => .shift
  | .rol | .ror => .rotate
  | .mov | .movzx | .movsx | .movsxd | .lea | .cdq | .cqo => .move
  | .imul | .mul | .div | .idiv => .mulDiv
  | .bswap | .bsr | .lzcnt | .tzcnt | .popcnt => .bitOp
  | .setcc _ | .cmovcc _ => .condData
  | .push | .pop => .stack
  | .movdqu | .movdqa | .pxor | .por | .pand | .paddb | .paddd | .paddq
  | .psubb | .psubd | .pslld | .psrld | .punpckldq | .punpckhdq | .pshufd
  | .pcmpeqb | .pcmpeqd | .pmovmskb | .movd | .movq | .pshufb
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc
  | .aeskeygenassist | .pclmulqdq => .vec
  | .rorx | .shlx | .shrx | .sarx | .mulx => .bmi2

/-- Reason an `IxCC` table row refines the external `x86-model` / Intel SDM oracle. -/
inductive RefinementReason where
  /-- `shl`/`shr`/`sar`: `count = 0` leaves all flags `none` (refining hw unchanged);
  `count ≥ width` leaves `CF = none` (refining SDM/SAR defined or free `CF`);
  `count > 1` leaves `OF = none` (refining SAR `OF = 0` when unshown). -/
  | shiftFlagsUndefRefines
  /-- `rol`/`ror`: `count % width = 0` leaves `CF`/`OF = none` (refining hw unchanged
  or nonzero-multiple-of-width defined `CF`). -/
  | rotateFlagsUndefRefines
  /-- `ROW [273] bsr w64 RM`: Intel SDM leaves `dst` and `CF/PF/AF/SF/OF` undefined
  when `src = 0`; `IxCC` enforces `bsrSafe : src ≠ 0` by raising `undefinedFlag .eq`
  (matching `Lir.Rhs.eval` `.bsr64 0 = none`) and leaves `CF/SF/OF = none`. -/
  | bsrZeroUndefinedTraps
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Typed audit record for a row flagged as `refined` in `tools/x86-model-diff`. -/
structure FlagRefinementEntry where
  op : Op
  reason : RefinementReason
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Complete enumeration of the 40 shift/rotate flag-refinement rows
(`{shl, shr, sar, rol, ror} × {w8, w16, w32, w64} × {MI, MC}`). -/
def shiftRotateRefinementRows : List FlagRefinementEntry :=
  let widths : List Width := [.w8, .w16, .w32, .w64]
  let shifts : List Mnemonic := [.shl, .shr, .sar]
  let rotates : List Mnemonic := [.rol, .ror]
  shifts.flatMap (fun mn => widths.flatMap fun w =>
    [⟨{ mn, w, form := .MI }, .shiftFlagsUndefRefines⟩,
     ⟨{ mn, w, form := .MC }, .shiftFlagsUndefRefines⟩]) ++
  rotates.flatMap (fun mn => widths.flatMap fun w =>
    [⟨{ mn, w, form := .MI }, .rotateFlagsUndefRefines⟩,
     ⟨{ mn, w, form := .MC }, .rotateFlagsUndefRefines⟩])

/-- Audit entry for `ROW [273] bsr w64 RM`. -/
def bsrZeroAuditRow : FlagRefinementEntry :=
  ⟨{ mn := .bsr, w := .w64, form := .RM }, .bsrZeroUndefinedTraps⟩

theorem shiftRotateRefinementRows_length :
    shiftRotateRefinementRows.length = 40 := by decide

theorem shiftRotateRefinementRows_in_table :
    shiftRotateRefinementRows.all (fun e => Op.rows.contains e.op) = true := by decide

theorem bsrZeroAuditRow_in_table :
    Op.rows.contains bsrZeroAuditRow.op = true := by decide

/-- Architectural flag-refinement check over `SpecState` (same definedness order
as `ByteEval.Flags.Refines`). -/
def SpecFlagsRefines (model hw : ByteEval.Flags) : Prop :=
  ByteEval.Flags.Refines model hw

end IxCC.X86.Spec
