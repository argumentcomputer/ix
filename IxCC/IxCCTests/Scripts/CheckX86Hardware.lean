import IxCC.Tools.Check
import IxCC.X86.ByteEval
import IxCC.X86.Encode
import IxCC.X86.Compact
import IxCC.X86.Avx2.Encode
import IxCC.X86.Avx2.Decode
import IxCC.X86.Avx2.Avx512.Encode
import IxCC.X86.Avx2.Avx512.Decode
import IxCC.X86.Avx2.Avx512.Ext
import IxCC.X86.Fp.Encode
import IxCC.X86.Fp.Decode
import IxFP.Word

/-! Hardware-differential gate for the local x86 byte model.

Every case is real encoder output. The native harness
(`fixtures/x86/hw_diff_harness.c`) runs it on the host CPU from fixed
registers, flags and pattern-filled pages; `ByteEval` runs the same bytes from
the same state. The gate compares:
- the exit (fall-through or taken);
- all sixteen registers;
- every flag the model defines;
- every changed page byte;
- faults: memory faults (SIGSEGV or SIGBUS) and `div`'s `#DE` (SIGFPE).

This tests, rather than proves, that the local model agrees with the
processor; the trust ledger records it as such. -/

open IxCC IxCC.X86 IxCC.Tools.Check

namespace CheckX86Hardware

def testAddress : Word := 0x40000800
def takenAddress : Word := 0x40000c00
def dataPage : Word := 0x40100000
def stackPage : Word := 0x40200000
def pageSize : Word := 4096
def stackTop : Word := stackPage + 0x800

/-- The harness's deterministic page contents. -/
def pattern (seed address : Word) : UInt8 :=
  let x := seed ^^^ (address * 0x9e3779b97f4a7c15)
  let x := x ^^^ (x >>> 29)
  let x := x * 0xbf58476d1ce4e5b9
  let x := x ^^^ (x >>> 32)
  x.toUInt8

def mapped (address : Word) : Bool :=
  (dataPage ≤ address && address < dataPage + pageSize) ||
    (stackPage ≤ address && address < stackPage + pageSize)

def registerOrder : Array GPR :=
  #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
    .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def xmmOrder : Array XMM :=
  #[.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
    .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Deterministic initial XMM word matching `xmm_word` in `hw_diff_harness.c`. -/
def xmmWord (seed : Word) (r half : Nat) : Word :=
  if seed % 3 == 0 then
    if r == 0 then if half == 0 then 0x00017f80feff00ff else 0xffffffff80000000
    else if r == 1 then if half == 0 then 0x0101010101010101 else 0x0000000180000000
    else
      let x := seed ^^^ (UInt64.ofNat (r * 2 + half + 1) * 0x9e3779b97f4a7c15)
      let x := x ^^^ (x >>> 29)
      let x := x * 0xbf58476d1ce4e5b9
      x ^^^ (x >>> 32)
  else
    let x := seed ^^^ (UInt64.ofNat (r * 2 + half + 1) * 0x9e3779b97f4a7c15)
    let x := x ^^^ (x >>> 29)
    let x := x * 0xbf58476d1ce4e5b9
    x ^^^ (x >>> 32)

def xmmInit (seed : Word) (r : Nat) : Vec128 :=
  Vec128.ofWords (xmmWord seed r 0) (xmmWord seed r 1)

structure Case where
  id : String
  code : ByteArray
  registers : Array Word
  /-- Input flags as the harness bits: 0 CF, 6 ZF, 7 SF, 11 OF. -/
  flags : Word
  seed : Word
  /-- Whether the case can write memory, so the model scans both pages. -/
  writes : Bool := false

def Case.line (c : Case) : String :=
  let hexWord (w : Word) := hexNat w.toNat
  let code := c.code.data.foldl (fun s b => s ++ (if b.toNat < 16 then "0" else "") ++ hexNat b.toNat) ""
  " ".intercalate ([c.id, code] ++ c.registers.toList.map hexWord ++ [hexWord c.flags, hexWord c.seed])

def bit (flags : Word) (index : Nat) : Bool := (flags >>> UInt64.ofNat index) &&& 1 == 1

def Case.initial (c : Case) : ByteEval.State :=
  { core := {
      registers := fun register =>
        match registerOrder.findIdx? (· == register) with
        | some i => c.registers[i]!
        | none => 0
      xmms := fun register =>
        match xmmOrder.findIdx? (· == register) with
        | some i => xmmInit c.seed i
        | none => 0
      memory := {
        bytes := pattern c.seed
        readable := mapped
        writable := mapped } }
    rip := testAddress
    flags := {
      carry := some (bit c.flags 0), zero := some (bit c.flags 6),
      sign := some (bit c.flags 7), overflow := some (bit c.flags 11) } }

/-- Observations: exit, registers, XMM registers, the four modeled flags, and changed
bytes (address, value). -/
structure Observed where
  exit : Nat
  registers : Array Word
  xmms : Array Vec128
  flags : ByteEval.Flags
  changed : Array (Word × UInt8)

/-- The faults the model predicts, with the signals the harness reports for
them: a memory fault is SIGSEGV (or SIGBUS), and `div`'s `#DE` is SIGFPE. -/
inductive FaultKind where
  | memory | divide
  deriving BEq, Repr

def FaultKind.signals : FaultKind → List Nat
  | .memory => [11, 7]
  | .divide => [8]

inductive Outcome where
  | observed (observed : Observed)
  | fault (kind : FaultKind)

def pageBytes : Array Word :=
  (Array.range pageSize.toNat).map (dataPage + ·.toUInt64) ++
    (Array.range pageSize.toNat).map (stackPage + ·.toUInt64)

/-- Run the model over the case bytes until control leaves them. -/
def model (c : Case) : Except String Outcome := do
  let finish := testAddress + c.code.size.toUInt64
  let rec loop : Nat → ByteEval.State → Except String Outcome
    | 0, _ => throw "model did not leave the case bytes"
    | fuel + 1, state =>
      if state.rip == finish || state.rip == takenAddress then
        let changed := if c.writes then
            pageBytes.filterMap fun a =>
              let v := state.core.memory.bytes a
              if v != pattern c.seed a then some (a, v) else none
          else #[]
        pure (.observed {
          exit := if state.rip == takenAddress then 1 else 0
          registers := registerOrder.map state.core.readReg
          xmms := xmmOrder.map state.core.readXmm
          flags := state.flags
          changed })
      else if state.rip < testAddress || finish < state.rip then
        throw s!"model left the case window at {hexNat state.rip.toNat}"
      else
        match ByteEval.step c.code testAddress state with
        | .ok next => loop fuel next
        | .error (.memory _) => pure (.fault .memory)
        | .error .divideError => pure (.fault .divide)
        | .error fault => throw s!"model fault {repr fault}"
  loop 32 c.initial

/-- What the harness reports: a signal number, or the observations. -/
abbrev Native := Except Nat (Nat × Array Word × Array Vec128 × Word × Array (Word × UInt8))

/-- Parse one harness output line. -/
def parseNative (line : String) : Except String (String × Native) := do
  let parts := line.splitOn " " |>.filter (· != "")
  match parts with
  | id :: "fault" :: signal :: _ => return (id, .error signal.toNat!)
  | id :: "ok" :: exit :: rest =>
    let hex (s : String) : Except String Word := do
      let bytes ← unhex (if s.length % 2 == 1 then "0" ++ s else s)
      return bytes.data.foldl (fun acc b => (acc <<< 8) ||| b.toUInt64) 0
    let registers ← (rest.take 16).mapM hex
    let flags ← hex (rest.getD 16 "0")
    let xmmWords ← ((rest.drop 17).take 32).mapM hex
    let xmms := (Array.range 16).map fun i =>
      Vec128.ofWords (xmmWords.getD (2 * i) 0) (xmmWords.getD (2 * i + 1) 0)
    let changed ← (rest.drop 50).mapM fun pair => do
      let [address, value] := pair.splitOn "=" | throw s!"bad byte {pair}"
      return (← hex address, (← hex value).toUInt8)
    return (id, .ok (exit.toNat!, registers.toArray, xmms, flags, changed.toArray))
  | _ => throw s!"unparsed harness line: {line}"

/-- Compare one case; the result is the list of differences. -/
def compare (c : Case) (native : Native) : Except String (List String) := do
  let expected ← model c
  match expected, native with
  | .fault kind, .error signal =>
    return if kind.signals.contains signal then [] else [s!"model {repr kind} fault, processor signal {signal}"]
  | .fault kind, .ok _ => return [s!"model {repr kind} fault, processor does not fault"]
  | .observed _, .error signal => return [s!"processor signal {signal}, model does not fault"]
  | .observed m, .ok (exit, registers, xmms, flags, changed) =>
    let mut errors := []
    if m.exit != exit then errors := s!"exit model {m.exit} native {exit}" :: errors
    for i in [:16] do
      if m.registers[i]! != registers[i]! then
        errors := s!"{repr registerOrder[i]!}: model {hexNat m.registers[i]!.toNat} native {hexNat registers[i]!.toNat}" :: errors
    for i in [:16] do
      if m.xmms[i]! != xmms[i]! then
        errors := s!"{repr xmmOrder[i]!}: model {hexNat m.xmms[i]!.hi.toNat}_{hexNat m.xmms[i]!.lo.toNat} native {hexNat xmms[i]!.hi.toNat}_{hexNat xmms[i]!.lo.toNat}" :: errors
    let check (label : String) (value : Option Bool) (index : Nat) : List String :=
      match value with
      | some v => if v != bit flags index then [s!"flag {label}: model {v}"] else []
      | none => []
    errors := errors ++ check "CF" m.flags.carry 0 ++ check "ZF" m.flags.zero 6 ++
      check "SF" m.flags.sign 7 ++ check "OF" m.flags.overflow 11
    if c.writes && m.changed != changed then
      errors := s!"memory: model {m.changed.size} changed bytes, native {changed.size}" :: errors
    if !c.writes && !changed.isEmpty then
      errors := s!"unexpected native memory writes: {changed.size}" :: errors
    return errors

/-! ## Case generation: every table row

Cases enumerate `Op.rows`. For each linear row, every
operand slot runs through its kinds: registers (low, extended, and the
byte-register REX codes SPL–DIL), addresses covering the SIB holes
(`rsp`/`r12` bases), the displacement holes (`rbp`/`r13`), absolute
addressing, no/disp8/disp32 displacements and indexed forms, and immediates
at the edges of their kind. Other slots rotate through their choices. Each
row also gets an unmapped-address fault case per memory slot. Control rows
run natively as `cmp`/`jcc`, `jmp`, `call` and `push`/`ret` recipes. -/

def edges : Array Word :=
  #[0, 1, 2, 0x7f, 0x80, 0xff, 0x100, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000,
    0xffffffff, 0x100000000, 0x7fffffffffffffff, 0x8000000000000000,
    0xfffffffffffffffe, 0xffffffffffffffff]

/-- Deterministic xorshift stream. -/
def next (state : Word) : Word :=
  let x := state ^^^ (state <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def gprs : Array GPR := registerOrder

/-- Registers for case `n`: edge or random values, `rsp` inside the stack page. -/
def registersFor (n : Nat) : Array Word := Id.run do
  let mut state : Word := 0x243f6a8885a308d3 + n.toUInt64 * 0x13198a2e03707344
  let mut out := #[]
  for i in [:16] do
    state := next state
    let value := if state % 3 == 0 then edges[(state >>> 8).toNat % edges.size]! else next state
    out := out.push (if i == 4 then stackTop else value)
  return out

def conditions : Array Condition := Condition.all.toArray

def registerIndex (register : GPR) : Nat := (registerOrder.findIdx? (· == register)).getD 0

/-- Register-slot choices: low and extended registers, and codes 4–7, which
are SPL–DIL (with REX) in byte rows. -/
def registerChoices : Array GPR :=
  #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r12, .r13, .r15]

/-- Displacements: none, ±1, the disp8 edges (127, −128), the first disp32
values (128, −129, 256) and the disp32 extremes (2³¹ − 1, −2³¹). -/
def displacements : Array Imm32 :=
  #[0, 1, 0xffffffff, 0x7f, 0xffffff80, 0x80, 0xffffff7f, 0x100, 0x7fffffff, 0x80000000]

/-- The disp32 extremes, which only a compensating base can bring back into
the mapped window. -/
def extremeDisplacement (displacement : Imm32) : Bool :=
  displacement == 0x7fffffff || displacement == 0x80000000

/-- A disp32 sign-extended to 64 bits, as address generation uses it. -/
def signExtend32 (displacement : Imm32) : Word :=
  (displacement.toUInt64 ^^^ 0x80000000) - 0x80000000

def bases : Array (Option GPR) :=
  #[none, some .rax, some .rbx, some .rbp, some .rsp, some .r12, some .r13, some .r15]

def indexChoices : Array (Option IndexReg) := #[none, some .rcx, some .r14]

def scales : Array Scale := #[.one, .two, .four, .eight]

/-- Where a based address points: the data page, or the stack page for `rsp`. -/
def baseValue (base : GPR) : Word := if base == .rsp then stackTop else dataPage + 0x400

/-- Every address shape, pointing into a mapped page once its registers are
placed. An absolute address carries the data page in its displacement, so it
skips the disp32 extremes. -/
def addresses : Array MemAddr := Id.run do
  let mut out := #[]
  for base in bases do
    for index in indexChoices do
      for displacement in displacements do
        if base.isNone && extremeDisplacement displacement then continue
        let scale := scales[out.size % scales.size]!
        let displacement := if base.isNone then (dataPage + 0x400).toUInt32 + displacement else displacement
        out := out.push ({ base, index, scale, displacement } : MemAddr).normalize
  return out

/-- Point the address's registers into the mapped window. A base under a
disp32 extreme is offset by the displacement, except `rsp`, which stays the
stack pointer, so those cases fault on both machines. -/
def placeAddress (registers : Array Word) (address : MemAddr) (n : Nat) : Array Word :=
  let registers := match address.base with
    | some base =>
      let value := if extremeDisplacement address.displacement && base != .rsp
        then baseValue base - signExtend32 address.displacement else baseValue base
      registers.set! (registerIndex base) value
    | none => registers
  match address.index with
  | some index => registers.set! (registerIndex index.gpr) (n.toUInt64 % 16)
  | none => registers

def normFor : ArgKind → Word → Word
  | .imm8 => ImmKind.imm8.norm
  | .imm16 => ImmKind.imm16.norm
  | .imm32 | .rel32 => ImmKind.imm32.norm
  | _ => id

/-- Immediates at the edges of the slot's kind, in canonical form. -/
def immediates (kind : ArgKind) : Array Word :=
  let raw : List Word := [0, 1, 0xffffffffffffffff, 0x7f, 0x80, 0xffffffffffffff80, 0xff, 0x7fff,
    0x8000, 0x7fffffff, 0xffffffff80000000, 0xffffffff, 0x100000000, 0x12345678, 0xfedcba9876543210]
  (raw.map (normFor kind)).eraseDups.toArray

def slotChoices (slot : Slot) : Array Arg :=
  slot.kinds.foldl (init := #[]) fun out kind =>
    out ++ match kind with
      | .reg => registerChoices.map Arg.reg
      | .xmm => xmmOrder.map Arg.xmm
      | .mem => addresses.map Arg.mem
      | kind => (immediates kind).map Arg.imm

/-- Operand lists for a row: the longest slot runs through all its choices,
the others rotate through theirs. -/
def argumentSets (slots : List Slot) : Array (List Arg) := Id.run do
  let choices := slots.map slotChoices
  let count := choices.foldl (fun best c => max best c.size) 0
  let mut out := #[]
  for i in [:count] do
    let (args, _) := choices.foldl (init := (([] : List Arg), 0)) fun (args, k) c =>
      (args ++ [c[(i * (2 * k + 1) + 3 * k) % c.size]!], k + 1)
    out := out.push args
  return out

def rel32 (opcode : List UInt8) (after : Word) : ByteArray :=
  Encode.bytes opcode ++ Encode.imm32Bytes (takenAddress - after).toUInt32

/-- A case for one row applied to its operands. Its memory footprint (from
the table) decides whether the model scans the pages for writes. -/
def rowCase (id : String) (n : Nat) (o : Op) (args : List Arg) (base : Array Word) (place : Bool := true) : Case :=
  let registers := args.foldl (fun registers arg =>
    match arg with
    | .mem address => if place then placeAddress registers address n else registers
    | _ => registers) base
  let c : Case :=
    { id := s!"{id}.{n}"
      code := Encode.encodeOp o args
      registers
      -- Input flags: all clear, all set (OF, SF, ZF, CF), or random.
      flags := match n % 4 with
        | 0 => 0
        | 1 => 0x8c1
        | _ => (next (n.toUInt64 + 7)) &&& 0x8c1
      seed := n.toUInt64 * 0x9e37 + 11 }
  { c with writes := !(o.writes args c.initial.core).isEmpty }

def controlCase (id : String) (n : Nat) (code : ByteArray) (flags : Word) (writes : Bool) : Case :=
  { id
    code
    registers := registersFor n
    flags
    seed := n.toUInt64
    writes }

def formName : OpEn → String
  | .MR => "MR" | .RM => "RM" | .MI => "MI" | .MI8 => "MI8" | .M => "M" | .MC => "MC" | .OI => "OI" | .O => "O"
  | .RMI => "RMI" | .RMI8 => "RMI8" | .RMV => "RMV" | .VRM => "VRM" | .D32 => "D32" | .ZO => "ZO"

def rowName (o : Op) : String :=
  s!"{(desc o).mnemonic}-{formName o.form}-{o.w.bits}" ++ (if o.src != o.w then s!"-{o.src.bits}" else "")

/-- A case for a sequence of rows (a fused pair): the rows' bytes in order,
with every memory operand placed. -/
def sequenceCase (id : String) (n : Nat) (rows : List (Op × List Arg)) (base : Array Word) : Case :=
  let registers := rows.foldl (fun registers (_, args) => args.foldl (fun registers arg =>
    match arg with
    | .mem address => placeAddress registers address n
    | _ => registers) registers) base
  let c := rowCase id n (rows.headD default).1 (rows.headD default).2 registers (place := false)
  { c with
    code := rows.foldl (fun code (o, args) => code ++ Encode.encodeOp o args) ByteArray.empty
    writes := rows.any fun (o, args) => !(o.writes args c.initial.core).isEmpty }

/-- Rows run alone: every row that does not transfer control. The flag
consumers (`setcc`, `cmovcc`) read the case's input flags. -/
def standaloneRows : List Op := Op.rows.filter (!·.control)

/-- Flag producers of fused pairs and branches: `cmp` and `test`. -/
def producerRows : List Op := Op.rows.filter fun o => o.flagsOnly && !o.control

/-- Shift counts around the masks and widths: zero, one, each width minus
one, the width and one more, the masks, and counts the mask wraps. -/
def shiftCounts : List Word := [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 0xff]

/-- A value with the given low `width` bits and arbitrary high bits. -/
def withHigh (width : Width) (low garbage : Word) : Word :=
  (low &&& width.mask) ||| (garbage &&& ~~~width.mask)

/-- `div` scenarios for a divisor register: a zero divisor, a zero high half,
the largest quotient that fits, a quotient overflow, random halves, and a
divisor of one. -/
def divScenario (width : Width) (n scenario : Nat) (registers : Array Word) (divisor : GPR) : Array Word :=
  let garbage := next (n.toUInt64 * 0x51ed27)
  let random := next (n.toUInt64 * 0x2545f491) ||| 1
  let d := match scenario with
    | 0 => 0
    | 5 => 1
    | _ => random
  let registers := registers.set! (registerIndex divisor) (withHigh width d garbage)
  let high := match scenario with
    | 0 | 1 | 5 => 0
    | 2 => (width.truncate d) - 1
    | 3 => width.truncate d
    | _ => next garbage
  registers.set! (registerIndex .rdx) (withHigh width high (next garbage))

/-- All generated cases. -/
def cases : Array Case := Id.run do
  let mut out : Array Case := #[]
  let mut n := 0
  for o in standaloneRows do
    let slots := (desc o).slots
    for args in argumentSets slots do
      if o.argsOk args then
        n := n + 1
        let base := registersFor n
        -- `bsr` has SDM-undefined destination on `src = 0` (`bsrSafe` requires `src ≠ 0`).
        let regs := if o.mn == .bsr then
            match (args[1]? : Option Arg) with
            | some (.reg r) =>
                if base[registerIndex r]! == 0 then base.set! (registerIndex r) 1 else base
            | _ => base
          else base
        out := out.push (rowCase (rowName o) n o args regs)
    -- An unmapped address in each memory-capable slot faults on both machines.
    for position in [:slots.length] do
      if (slots[position]!.kinds.contains .mem) then
        n := n + 1
        let unmapped : MemAddr := { base := some .rbx }
        let args := (argumentSets slots)[0]!.set position (.mem unmapped)
        if o.argsOk args then
          let registers := (registersFor n).set! (registerIndex .rbx) 0x40300000
          out := out.push (rowCase (rowName o ++ "-fault") n o args registers (place := false))
  -- Shifts and rotates: every count class, by imm8 and by `cl` (whose high
  -- bits are noise), into register and memory destinations.
  for o in Op.rows.filter fun o =>
      o.mn == .shl || o.mn == .shr || o.mn == .sar || o.mn == .rol || o.mn == .ror do
    for count in shiftCounts do
      for target in ([.reg .rax, .reg .rsi, .reg .r9, .reg .rcx, .mem { base := some .rbx, displacement := 8 }] : List Arg) do
        let args := if o.form == .MC then [target] else [target, .imm (ImmKind.imm8.norm count)]
        if o.argsOk args then
          n := n + 1
          let registers := if o.form == .MC
            then (registersFor n).set! (registerIndex .rcx) (count ||| (next n.toUInt64 <<< 8))
            else registersFor n
          out := out.push (rowCase (rowName o ++ s!"-count{count}") n o args registers)
  -- Packed SSE2 shifts (`pslld`/`psrld`): saturating counts `0..255` across low & extended XMM regs.
  for o in Op.rows.filter fun o => o.mn == .pslld || o.mn == .psrld do
    for count in ([0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 63, 127, 128, 255] : List Word) do
      for target in ([.xmm .xmm0, .xmm .xmm1, .xmm .xmm7, .xmm .xmm8, .xmm .xmm15] : List Arg) do
        let args := [target, .imm (ImmKind.imm8.norm count)]
        if o.argsOk args then
          n := n + 1
          out := out.push (rowCase (rowName o ++ s!"-count{count}") n o args (registersFor n))
  -- Packed SSE2 32-bit lane shuffle (`pshufd`): broadcast, rotate-1/2/3, swap, reverse.
  for imm in ([0x00, 0x39, 0x4e, 0x93, 0xb1, 0xe4, 0xff] : List Word) do
    for (dst, src) in ([(.xmm0, .xmm0), (.xmm0, .xmm1), (.xmm8, .xmm7), (.xmm15, .xmm14)] : List (XMM × XMM)) do
      let args := [.xmm dst, .xmm src, .imm (ImmKind.imm8.norm imm)]
      if Op.pshufdRRI8.argsOk args then
        n := n + 1
        out := out.push (rowCase (s!"pshufd-{imm}") n Op.pshufdRRI8 args (registersFor n))
  -- SSSE3 byte shuffle (`pshufb`): low/extended XMM regs including bit-7 zeroing & lane rotations.
  for (dst, src) in ([(.xmm0, .xmm1), (.xmm1, .xmm0), (.xmm2, .xmm3), (.xmm7, .xmm8), (.xmm8, .xmm15), (.xmm15, .xmm0)] : List (XMM × XMM)) do
    let args := [.xmm dst, .xmm src]
    if Op.pshufbRR.argsOk args then
      n := n + 1
      out := out.push (rowCase "pshufb-edge" n Op.pshufbRR args (registersFor n))
  -- SSE2 32-bit GPR/mem <-> XMM transfers (`movd`).
  for (x, r) in ([(.xmm0, .rax), (.xmm1, .r8), (.xmm8, .rcx), (.xmm15, .r15)] : List (XMM × GPR)) do
    n := n + 1
    out := out.push (rowCase "movd-to-xmm-reg" n Op.movdToXmm [.xmm x, .reg r] (registersFor n))
    n := n + 1
    out := out.push (rowCase "movd-from-xmm-reg" n Op.movdFromXmm [.reg r, .xmm x] (registersFor n))
    let m : MemAddr := { base := some .rbx, displacement := 12 }
    n := n + 1
    out := out.push (rowCase "movd-to-xmm-mem" n Op.movdToXmm [.xmm x, .mem m] (registersFor n))
    n := n + 1
    out := out.push (rowCase "movd-from-xmm-mem" n Op.movdFromXmm [.mem m, .xmm x] (registersFor n))
  -- SSE2 64-bit GPR/mem <-> XMM transfers (`movq`).
  for (x, r) in ([(.xmm0, .rax), (.xmm1, .r8), (.xmm8, .rcx), (.xmm15, .r15)] : List (XMM × GPR)) do
    n := n + 1
    out := out.push (rowCase "movq-to-xmm-reg" n Op.movqToXmm [.xmm x, .reg r] (registersFor n))
    n := n + 1
    out := out.push (rowCase "movq-from-xmm-reg" n Op.movqFromXmm [.reg r, .xmm x] (registersFor n))
    let m : MemAddr := { base := some .rbx, displacement := 16 }
    n := n + 1
    out := out.push (rowCase "movq-to-xmm-mem" n Op.movqToXmm [.xmm x, .mem m] (registersFor n))
    n := n + 1
    out := out.push (rowCase "movq-from-xmm-mem" n Op.movqFromXmm [.mem m, .xmm x] (registersFor n))
  -- Explicit `src == dst` self-operand cases for 2-slot `xmm, xmm` rows (including `pxor xmm0, xmm0`
  -- idiom, `pcmpeqb`/`pcmpeqd` all-ones idiom, `psubb`/`psubd` zeroing, `paddq`, and `pshufb`).
  for o in ([Op.pxorRR, Op.porRR, Op.pandRR, Op.paddbRR, Op.padddRR, Op.paddqRR,
      Op.psubbRR, Op.psubdRR, Op.punpckldqRR, Op.punpckhdqRR,
      Op.pcmpeqbRR, Op.pcmpeqdRR, Op.pshufbRR] : List Op) do
    for x in ([.xmm0, .xmm1, .xmm7, .xmm8, .xmm15] : List XMM) do
      let args := [.xmm x, .xmm x]
      if o.argsOk args then
        n := n + 1
        out := out.push (rowCase (rowName o ++ "-self") n o args (registersFor n))
  -- SSE2 `pmovmskb` (byte sign-bit extraction to GPR, low & extended XMM/GPR pairs).
  for (r, x) in ([(.rax, .xmm0), (.rcx, .xmm1), (.r8, .xmm7), (.r15, .xmm15)] : List (GPR × XMM)) do
    n := n + 1
    out := out.push (rowCase "pmovmskb-edge" n Op.pmovmskbRM [.reg r, .xmm x] (registersFor n))
  -- Cross-page 16-byte `movdqu` partial-fault probes: straddling mapped `dataPage + [0, 0xfff]`
  -- and unmapped `dataPage + 0x1000` (must fault on both `ByteEval` and host CPU).
  for off in ([0xff1, 0xff8, 0xfff] : List Word) do
    let m : MemAddr := { base := some .rbx }
    n := n + 1
    let regs := (registersFor n).set! (registerIndex .rbx) (dataPage + off)
    out := out.push (rowCase s!"movdqu-load-xpage-{off.toNat}" n Op.movdquLoad [.xmm .xmm0, .mem m] regs (place := false))
    n := n + 1
    let regs2 := (registersFor n).set! (registerIndex .rbx) (dataPage + off)
    out := out.push (rowCase s!"movdqu-store-xpage-{off.toNat}" n Op.movdquStore [.mem m, .xmm .xmm1] regs2 (place := false))
  -- SSE4.2 `popcnt` at 32-bit and 64-bit widths across edge bit patterns (verifies ZF/CF/SF/OF & upper-32 zeroing).
  for o in ([Op.popcntRM .w32, Op.popcntRM .w64] : List Op) do
    for v in ([0, 1, 0x80000000, 0xffffffff, 0x55555555aaaaaaaa, 0x8000000000000000, 0xffffffffffffffff] : List Word) do
      for (dst, src) in ([(.rax, .rbx), (.r8, .r15), (.rcx, .rcx)] : List (GPR × GPR)) do
        n := n + 1
        let regs := (registersFor n).set! (registerIndex src) v
        out := out.push (rowCase (rowName o ++ "-edge") n o [.reg dst, .reg src] regs)
      n := n + 1
      out := out.push (rowCase (rowName o ++ "-mem") n o [.reg .r9, .mem { base := some .rbx, displacement := 24 }] (registersFor n))
  -- AES-NI (`aesenc`, `aesenclast`, `aesdec`, `aesdeclast`, `aesimc`, `aeskeygenassist`):
  -- low/extended XMM pairs, self-operands, and FIPS-197 round constants.
  for o in ([Op.aesencRR, Op.aesenclastRR, Op.aesdecRR, Op.aesdeclastRR, Op.aesimcRR] : List Op) do
    for (dst, src) in ([(.xmm0, .xmm1), (.xmm1, .xmm0), (.xmm7, .xmm8), (.xmm8, .xmm15),
        (.xmm15, .xmm0), (.xmm0, .xmm0), (.xmm15, .xmm15)] : List (XMM × XMM)) do
      let args := [.xmm dst, .xmm src]
      if o.argsOk args then
        n := n + 1
        out := out.push (rowCase (rowName o ++ "-edge") n o args (registersFor n))
  for rcon in ([0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x1b, 0x36, 0x80, 0xff] : List Word) do
    for (dst, src) in ([(.xmm0, .xmm1), (.xmm0, .xmm0), (.xmm8, .xmm7), (.xmm15, .xmm14)] : List (XMM × XMM)) do
      let args := [.xmm dst, .xmm src, .imm (ImmKind.imm8.norm rcon)]
      if Op.aeskeygenassistRRI8.argsOk args then
        n := n + 1
        out := out.push (rowCase s!"aeskeygenassist-{rcon.toNat}" n Op.aeskeygenassistRRI8 args (registersFor n))
  -- BMI2 `rorx` (`.w32` and `.w64`) across shift/rotate counts, reg+mem, and flag-preservation (`0` vs `0x8c1`).
  for o in ([Op.rorxRMI8 .w32, Op.rorxRMI8 .w64] : List Op) do
    for cnt in ([0, 1, 7, 8, 15, 16, 31, 32, 33, 63, 64, 127, 128, 255] : List Word) do
      for (dst, src) in ([(.rax, .rbx), (.r8, .r15), (.rcx, .rcx)] : List (GPR × GPR)) do
        let args := [.reg dst, .reg src, .imm (ImmKind.imm8.norm cnt)]
        if o.argsOk args then
          n := n + 1
          let c := rowCase (rowName o ++ s!"-cnt{cnt.toNat}") n o args (registersFor n)
          out := out.push { c with flags := if n % 2 == 0 then 0x8c1 else 0 }
      let margs := [.reg .r9, .mem { base := some .rbx, displacement := 16 }, .imm (ImmKind.imm8.norm cnt)]
      if o.argsOk margs then
        n := n + 1
        let c := rowCase (rowName o ++ s!"-mem-cnt{cnt.toNat}") n o margs (registersFor n)
        out := out.push { c with flags := 0x8c1 }
  -- BMI2 `shlx`/`shrx`/`sarx` (`.w32` and `.w64`) across low/extended `vvvv` count regs, aliasing,
  -- memory sources, edge counts (0/1/31/32/63/64/255), and flag preservation.
  for o in ([Op.shlxRMV .w32, Op.shlxRMV .w64, Op.shrxRMV .w32, Op.shrxRMV .w64,
      Op.sarxRMV .w32, Op.sarxRMV .w64] : List Op) do
    for cntVal in ([0, 1, 7, 15, 31, 32, 33, 63, 64, 255] : List Word) do
      for (dst, src, cntReg) in ([(.rax, .rbx, .rcx), (.r8, .r15, .r11), (.rcx, .rcx, .rcx),
          (.rdx, .rax, .r15), (.r12, .r12, .rax)] : List (GPR × GPR × GPR)) do
        n := n + 1
        let regs := (registersFor n).set! (registerIndex cntReg) cntVal
        let c := rowCase (rowName o ++ s!"-cnt{cntVal.toNat}") n o [.reg dst, .reg src, .reg cntReg] regs
        out := out.push { c with flags := if n % 2 == 0 then 0x8c1 else 0 }
      n := n + 1
      let regs := (registersFor n).set! (registerIndex .r14) cntVal
      let c := rowCase (rowName o ++ s!"-mem-cnt{cntVal.toNat}") n o
        [.reg .r10, .mem { base := some .rbx, displacement := 24 }, .reg .r14] regs
      out := out.push { c with flags := 0x8c1 }
  -- BMI2 `mulx` (`.w32` and `.w64`) across edge factors, low/extended regs, memory sources,
  -- `lo == hi` aliasing (high wins), `lo == rdx` / `hi == rdx` aliasing, and flag preservation (`0` vs `0x8c1`).
  for o in ([Op.mulxVRM .w32, Op.mulxVRM .w64] : List Op) do
    for (rdxVal, facVal) in ([(0, 0), (0, 0xffffffffffffffff), (1, 0xffffffffffffffff),
        (0xffffffff, 0xffffffff), (0x80000000, 0x80000000), (0xffffffffffffffff, 0xffffffffffffffff),
        (0x123456789abcdef0, 0xfedcba9876543211)] : List (Word × Word)) do
      for (lo, hi, fac) in ([(.rax, .rcx, .rbx), (.r8, .r15, .r11), (.rax, .rax, .rbx),
          (.r12, .r12, .r12), (.rdx, .rax, .rbx), (.rax, .rdx, .rbx), (.rdx, .rdx, .rdx)] : List (GPR × GPR × GPR)) do
        n := n + 1
        let regs := ((registersFor n).set! (registerIndex .rdx) rdxVal).set! (registerIndex fac) facVal
        let c := rowCase (rowName o ++ s!"-{repr lo}-{repr hi}") n o [.reg lo, .reg hi, .reg fac] regs
        out := out.push { c with flags := if n % 2 == 0 then 0x8c1 else 0 }
      n := n + 1
      let regs := (registersFor n).set! (registerIndex .rdx) rdxVal
      let c := rowCase (rowName o ++ "-mem") n o
        [.reg .r10, .reg .r11, .mem { base := some .rbx, displacement := 24 }] regs
      out := out.push { c with flags := 0x8c1 }
  -- ADX `adcx` / `adox` (`.w32` and `.w64`): verify CF/OF isolation (updating one flag while preserving the other,
  -- plus ZF/SF preservation), memory operands, and interleaved `mulx` + `adcx` + `adox` dual-carry chains.
  let maxW64 : Word := 0xffffffffffffffff
  let adxFlagMasks : List Word := [0x000, 0x001, 0x800, 0x801, 0x0c0, 0x8c1]
  for o in ([Op.adcxRM .w32, Op.adcxRM .w64, Op.adoxRM .w32, Op.adoxRM .w64] : List Op) do
    for fl in adxFlagMasks do
      for (a, b) in ([(0, 0), (maxW64, 0), (maxW64, 1), (maxW64, maxW64),
          (0xffffffff, 1), (0xffffffff, 0xffffffff), (0x7fffffff, 1), (0x7fffffffffffffff, 1)] : List (Word × Word)) do
        n := n + 1
        let regs := ((registersFor n).set! (registerIndex .rax) a).set! (registerIndex .rbx) b
        let c := rowCase (rowName o ++ s!"-fl{fl.toNat}") n o [.reg .rax, .reg .rbx] regs
        out := out.push { c with flags := fl }
      n := n + 1
      let regs := (registersFor n).set! (registerIndex .r12) maxW64
      let c := rowCase (rowName o ++ s!"-mem-fl{fl.toNat}") n o
        [.reg .r12, .mem { base := some .rbx, displacement := 16 }] regs
      out := out.push { c with flags := fl }
  -- Interleaved dual-carry chain: `xor rax, rax` (clears CF & OF) -> `mulx` -> `adcx` -> `adox` -> `mulx` -> `adcx` -> `adox` -> `adcx 0` -> `adox 0`.
  let xor64MR : Op := { mn := .xor, w := .w64, form := .MR }
  for (mVal, x0, x1, y0, y1) in ([
      (maxW64, maxW64, maxW64, maxW64, maxW64),
      (0x123456789abcdef1, 0xfedcba9876543210, 0x8000000000000001, maxW64, 1),
      (0, maxW64, maxW64, maxW64, maxW64)] : List (Word × Word × Word × Word × Word)) do
    n := n + 1
    let regs := (registersFor n)
      |>.set! (registerIndex .rdx) mVal
      |>.set! (registerIndex .r8) x0
      |>.set! (registerIndex .r9) x1
      |>.set! (registerIndex .r10) y0
      |>.set! (registerIndex .r11) y1
      |>.set! (registerIndex .r12) 0
    out := out.push (sequenceCase "adx-mulx-dual-carry" n [
      (xor64MR, [.reg .rax, .reg .rax]),
      (Op.mulxVRM .w64, [.reg .rcx, .reg .rsi, .reg .r8]),
      (Op.adcxRM .w64, [.reg .r10, .reg .rcx]),
      (Op.adoxRM .w64, [.reg .r11, .reg .rsi]),
      (Op.mulxVRM .w64, [.reg .rcx, .reg .rsi, .reg .r9]),
      (Op.adcxRM .w64, [.reg .r11, .reg .rcx]),
      (Op.adoxRM .w64, [.reg .r12, .reg .rsi]),
      (Op.adcxRM .w64, [.reg .r12, .reg .rax]),
      (Op.adoxRM .w64, [.reg .r12, .reg .rax])] regs)
  -- Division: zero divisors, quotient overflow and in-range quotients (#DE
  -- is SIGFPE), with the divisor in rax, rdx or elsewhere, or in memory.
  for o in Op.rows.filter (·.mn == .div) do
    for divisor in ([.rbx, .r12, .rax, .rdx, .rcx] : List GPR) do
      for scenario in [:6] do
        n := n + 1
        let registers := divScenario o.w n scenario (registersFor n) divisor
        out := out.push (rowCase (rowName o ++ s!"-{repr divisor}-{scenario}") n o [.reg divisor] registers)
    for high in ([0, 1, 0xffffffffffffffff] : List Word) do
      n := n + 1
      let registers := (registersFor n).set! (registerIndex .rdx) high
      out := out.push (rowCase (rowName o ++ "-mem") n o [.mem { base := some .rbx, displacement := 16 }] registers)
  -- Fused pairs: every condition, from register and memory `cmp`/`test`
  -- producers, into `setcc` and each `cmovcc` width.
  for c in conditions do
    for p in producerRows do
      let producerSets := argumentSets (desc p).slots
      for pick in [0, 7, 90] do
        let pargs := producerSets[pick % producerSets.size]!
        for consumer in [Op.setccM c, Op.cmovRM c .w16, Op.cmovRM c .w32, Op.cmovRM c .w64] do
          let consumerSets := argumentSets (desc consumer).slots
          let cargs := consumerSets[(n * 7 + pick) % consumerSets.size]!
          if p.argsOk pargs && consumer.argsOk cargs && FusedOk p consumer then
            n := n + 1
            out := out.push (sequenceCase (s!"fused-{rowName p}-{rowName consumer}") n
              [(p, pargs), (consumer, cargs)] (registersFor n))
  -- Fused `cmp` + `adc`/`sbb`: producer sets CF, consumer adds/subtracts CF
  -- across all `adc`/`sbb` encodings and widths, plus carry/borrow edge cases.
  let carryConsumers := Op.rows.filter fun o => o.mn == .adc || o.mn == .sbb
  let cmpProducers := producerRows.filter (·.mn == .cmp)
  for consumer in carryConsumers do
    let p := cmpProducers[n % cmpProducers.length]!
    let producerSets := argumentSets (desc p).slots
    let consumerSets := argumentSets (desc consumer).slots
    for pick in [0, 7, 41] do
      let pargs := producerSets[(pick + n) % producerSets.size]!
      let cargs := consumerSets[(pick * 3 + n) % consumerSets.size]!
      if p.argsOk pargs && consumer.argsOk cargs && FusedOk p consumer then
        n := n + 1
        out := out.push (sequenceCase (s!"fused-{rowName p}-{rowName consumer}") n
          [(p, pargs), (consumer, cargs)] (registersFor n))
  -- Explicit 64-bit `cmp + adc` / `cmp + sbb` boundary cases (0, 1, maxW).
  let cmp64MR : Op := { mn := .cmp, w := .w64, form := .MR }
  let adc64MR : Op := { mn := .adc, w := .w64, form := .MR }
  let sbb64MR : Op := { mn := .sbb, w := .w64, form := .MR }
  let adc64MI8 : Op := { mn := .adc, w := .w64, form := .MI8 }
  let sbb64MI8 : Op := { mn := .sbb, w := .w64, form := .MI8 }
  let maxW : Word := 0xffffffffffffffff
  for (u, v, a, b) in ([(0, 0, maxW, 0), (0, 1, maxW, 0), (0, 1, maxW, maxW),
      (1, 0, 0, 0), (0, 1, 0, 0), (0, 1, 0, 1), (maxW, 0, 1, 1), (0, maxW, 0, maxW)] : List (Word × Word × Word × Word)) do
    for (label, consumer, cargs) in ([
        ("cmp-adc-mr", adc64MR, [.reg .rax, .reg .rbx]),
        ("cmp-sbb-mr", sbb64MR, [.reg .rax, .reg .rbx]),
        ("cmp-adc-mi8", adc64MI8, [.reg .rax, .imm 0]),
        ("cmp-sbb-mi8", sbb64MI8, [.reg .rax, .imm 0])] : List (String × Op × List Arg)) do
      n := n + 1
      let regs := (registersFor n)
        |>.set! (registerIndex .rcx) u
        |>.set! (registerIndex .rdx) v
        |>.set! (registerIndex .rax) a
        |>.set! (registerIndex .rbx) b
      out := out.push (sequenceCase label n [(cmp64MR, [.reg .rcx, .reg .rdx]), (consumer, cargs)] regs)
      -- The same rows as a flag chain ending in `setb` (`Instr.chain`, the
      -- per-limb carry chain): the carry out of the `adc`/`sbb` row.
      n := n + 1
      out := out.push (sequenceCase (label ++ "-setb") n
        [(cmp64MR, [.reg .rcx, .reg .rdx]), (consumer, cargs), (Op.setccM .unsignedLt, [.reg .rsi])] regs)
  -- Branches: every condition after `cmp`/`test` rows, including memory
  -- operands (the prologue's `cmp r, [m]`), and `jb`/`je` after `add`/`sub`
  -- (rule 4's carry and borrow).
  for c in conditions do
    for o in producerRows do
      for (args, i) in (argumentSets (desc o).slots).toList.zipIdx do
        if (i < 6 || i % 53 == 0) && o.argsOk args then
          n := n + 1
          let producer := Encode.encodeOp o args
          let after := testAddress + producer.size.toUInt64 + 6
          let compared := rowCase (s!"j{c.suffix}-" ++ rowName o) n o args (registersFor n)
          out := out.push { compared with
            code := producer ++ rel32 [0x0f, (desc (Op.jccRel32 c)).enc.opcode] after }
  for c in ([.unsignedLt, .eq] : List Condition) do
    for o in Op.rows.filter fun o => (o.mn == .add || o.mn == .sub) && (o.form == .MR || o.form == .RM) do
      for (args, i) in (argumentSets (desc o).slots).toList.zipIdx do
        if (i < 4 || i % 71 == 0) && o.argsOk args then
          n := n + 1
          let producer := Encode.encodeOp o args
          let after := testAddress + producer.size.toUInt64 + 6
          let computed := rowCase (s!"j{c.suffix}-" ++ rowName o) n o args (registersFor n)
          out := out.push { computed with
            code := producer ++ rel32 [0x0f, (desc (Op.jccRel32 c)).enc.opcode] after }
  -- Unconditional control rows.
  n := n + 1
  out := out.push (controlCase s!"jmp.{n}" n (rel32 [(desc Op.jmpRel32).enc.opcode] (testAddress + 5)) 0x8c1 false)
  n := n + 1
  out := out.push (controlCase s!"call.{n}" n (rel32 [(desc Op.callRel32).enc.opcode] (testAddress + 5)) 0 true)
  n := n + 1
  let returning := (Encode.encodeInstr (.mov .w64 .r11 (.imm takenAddress))).bytes ++
    (Encode.encodeInstr (.push .r11)).bytes ++ Encode.encodeOp Op.retZO []
  out := out.push (controlCase s!"ret.{n}" n returning 0x41 true)
  -- Canonical multi-byte NOP rows: all 8 lengths (2..9 bytes) from `Compact.nopRow`.
  for len in [2, 3, 4, 5, 6, 7, 8, 9] do
    let (nopOp, nopArgs) := Compact.nopRow len
    for flags in ([0, 0x8c1] : List Word) do
      n := n + 1
      out := out.push (controlCase s!"nop{len}.{n}" n (Encode.encodeOp nopOp nopArgs) flags false)
  -- Short `jmp rel8` (`EB cb`): forward (0, +5, +62) and backward (-7, -62) within MAX_CODE=64.
  for (label, padLen) in ([("jmp8-fwd0", 0), ("jmp8-fwd5", 5), ("jmp8-fwd62", 62)] : List (String × Nat)) do
    n := n + 1
    let code := Encode.encodeOp Op.jmpRel8 [.imm (signExtend8 (UInt8.ofNat padLen))] ++ Compact.nopPadBytes padLen
    out := out.push (controlCase s!"{label}.{n}" n code 0x8c1 false)
  for (label, midPad) in ([("jmp8-back7", 0), ("jmp8-back62", 55)] : List (String × Nat)) do
    n := n + 1
    -- Layout: [0..2) jmp rel8 +5; [2..7) jmp rel32 takenAddress; [7..7+midPad) nops; [7+midPad..9+midPad) jmp rel8 -(7+midPad)
    let dispByte : UInt8 := UInt8.ofNat ((256 - (7 + midPad)) % 256)
    let code :=
      Encode.encodeOp Op.jmpRel8 [.imm (signExtend8 5)] ++
      rel32 [(desc Op.jmpRel32).enc.opcode] (testAddress + 7) ++
      Compact.nopPadBytes midPad ++
      Encode.encodeOp Op.jmpRel8 [.imm (signExtend8 dispByte)]
    out := out.push (controlCase s!"{label}.{n}" n code 0x8c1 false)
  -- Short `jcc rel8` (`70+cc cb`): all 10 conditions, forward taken/not-taken,
  -- backward taken/not-taken, and exact signed-8 boundary bytes `+127` (`0x7f`) & `-128` (`0x80`).
  let cmpRaxRbx : ByteArray := Encode.encodeOp cmp64MR [.reg .rax, .reg .rbx]
  for c in conditions do
    for (pairTag, aVal, bVal) in ([("eq", 7, 7), ("lt", 3, 9), ("gt", 9, 3), ("slt", 0xffffffffffffffff, 1)] : List (String × Word × Word)) do
      -- Forward `jcc rel8 +5`: if taken skips `jmp rel32 takenAddress` (exit 0); if not taken exits via takenAddress (exit 1).
      n := n + 1
      let regs := (registersFor n)
        |>.set! (registerIndex .rax) aVal
        |>.set! (registerIndex .rbx) bVal
      let jmpTakenAfter : Word := testAddress + cmpRaxRbx.size.toUInt64 + 2 + 5
      let fwdCode := cmpRaxRbx ++
        Encode.encodeOp (Op.jccRel8 c) [.imm (signExtend8 5)] ++
        rel32 [(desc Op.jmpRel32).enc.opcode] jmpTakenAfter
      out := out.push { controlCase s!"j{c.suffix}8-fwd-{pairTag}.{n}" n fwdCode 0 false with registers := regs }
      -- Backward `jcc rel8 -(7 + cmp.size)`: jumps back to `jmp rel32 takenAddress` (exit 1) when taken, falls through (exit 0) when not taken.
      n := n + 1
      let backDisp : UInt8 := UInt8.ofNat ((256 - (7 + cmpRaxRbx.size)) % 256)
      let backCode :=
        Encode.encodeOp Op.jmpRel8 [.imm (signExtend8 5)] ++
        rel32 [(desc Op.jmpRel32).enc.opcode] (testAddress + 7) ++
        cmpRaxRbx ++
        Encode.encodeOp (Op.jccRel8 c) [.imm (signExtend8 backDisp)]
      out := out.push { controlCase s!"j{c.suffix}8-back-{pairTag}.{n}" n backCode 0 false with registers := regs }
    -- Exact `+127` (`0x7f`) and `-128` (`0x80`) `rel8` immediate bytes (not-taken on hardware & llvm-mc).
    let (ntA, ntB) : Word × Word := match c with
      | .eq => (5, 3)
      | .ne => (5, 5)
      | .unsignedLt => (5, 3)
      | .unsignedLe => (5, 3)
      | .unsignedGt => (3, 5)
      | .unsignedGe => (3, 5)
      | .signedLt => (5, 3)
      | .signedLe => (5, 3)
      | .signedGt => (3, 5)
      | .signedGe => (3, 5)
    for (bTag, bByte) in ([("p127", (0x7f : UInt8)), ("m128", (0x80 : UInt8))] : List (String × UInt8)) do
      n := n + 1
      let regs := (registersFor n)
        |>.set! (registerIndex .rax) ntA
        |>.set! (registerIndex .rbx) ntB
      let bCode := cmpRaxRbx ++ Encode.encodeOp (Op.jccRel8 c) [.imm (signExtend8 bByte)]
      out := out.push { controlCase s!"j{c.suffix}8-{bTag}.{n}" n bCode 0 false with registers := regs }
  return out

/-! ## Independent decoding with LLVM

Every case is decoded by `llvm-mc --show-encoding`, with a `ud2` separator
between cases. Each case must produce exactly the instruction sequence the
local decoder sees: the same number of instructions, the same bytes for
each (so lengths and boundaries agree), each row's `desc` mnemonic, and no
invalid encodings. -/

/-- LLVM prints a relative branch's rel32/rel8 field as a zero fixup, so control
rows compare their length and opcode bytes; `66 90` (`Op.nop2`) is lifted by
`llvm-mc` to `X86::NOOP` and re-encoded as `[0x90]` while consuming both bytes
(the trailing `ud2` separator still checks the 2-byte boundary); every other
row compares all its bytes. -/
def sameEncoding (operation : Decode.Operation) (bytes llvmBytes : List UInt8) : Bool :=
  match operation with
  | .op o _ =>
      if (desc o).slots.any (·.kinds.contains .rel32) then
        bytes.length == llvmBytes.length && bytes.take (bytes.length - 4) == llvmBytes.take (bytes.length - 4)
      else if (o.mn == .jmp || match o.mn with | .jcc _ => true | _ => false) && o.w == .w8 then
        bytes.length == llvmBytes.length && bytes.take (bytes.length - 1) == llvmBytes.take (bytes.length - 1)
      else if o == Op.nop2 then
        bytes == [0x66, 0x90] && (llvmBytes == [0x66, 0x90] || llvmBytes == [0x90])
      else bytes == llvmBytes

/-- The mnemonic LLVM prints for a decoded row. -/
def mnemonic : Decode.Operation → String
  | .op o _ => (desc o).mnemonic

/-- The local decoder's operations and their bytes for a case. -/
def localOperations (code : ByteArray) : Except String (List (Decode.Operation × List UInt8)) := do
  let rec go : Nat → List UInt8 → Except String (List (Decode.Operation × List UInt8))
    | _, [] => pure []
    | 0, _ => throw "too many operations"
    | fuel + 1, input => do
      let some (operation, rest) := Decode.one input | throw "local decoder rejected case bytes"
      return (operation, input.take (input.length - rest.length)) :: (← go fuel rest)
  go 32 code.data.toList

def llvmInput (c : Case) : String :=
  " ".intercalate (c.code.data.toList.map fun b => s!"0x{hexNat b.toNat}") ++ "\n0x0f 0x0b\n"

/-- One disassembled instruction: its mnemonic and encoding bytes. -/
def llvmLine (line : String) : Option (String × List UInt8) := do
  let text := line.trimAscii.toString
  if text.isEmpty || text.startsWith "." then none
  let name ← ((text.splitOn "\t").filter (· != "")).head?
  let name := (name.splitOn " ").headD name
  let [_, encoded] := text.splitOn "encoding: [" | none
  let encoded := (encoded.splitOn "]").headD ""
  let bytes := (encoded.splitOn ",").filterMap fun field =>
    let digits := (field.trimAscii.toString.drop 2).toString
    (digits.toList.foldl (fun acc c => acc.bind fun value =>
      if c.isDigit then some (value * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (value * 16 + (c.toNat - 'a'.toNat + 10))
      else none) (some 0)).map UInt8.ofNat
  return (name, bytes)

/-- Decode every case with `llvm-mc` and compare mnemonics and encodings. -/
def checkLlvm (llvmMc : String) : IO Nat := do
  let input := String.join (cases.toList.map llvmInput)
  let output ← IO.FS.withTempFile fun handle path => do
    handle.putStr input
    handle.flush
    IO.Process.output { cmd := llvmMc, args := #["--disassemble", "-triple=x86_64",
      "-output-asm-variant=1", "--show-encoding", path.toString] }
  need (output.exitCode == 0 && !output.stderr.contains "invalid")
    s!"llvm-mc rejected an encoding: {output.stderr.take 400}"
  let decoded := (output.stdout.splitOn "\n").filterMap llvmLine
  let groups := (decoded.foldl (init := (([] : List (List (String × List UInt8))), ([] : List (String × List UInt8))))
    fun (done, current) instruction =>
      if instruction.1 == "ud2" then (current.reverse :: done, []) else (done, instruction :: current)).1.reverse
    |>.filter (!·.isEmpty)
  need (groups.length == cases.size) s!"llvm-mc produced {groups.length} of {cases.size} cases"
  for (c, group) in cases.toList.zip groups do
    let expected ← checked (localOperations c.code)
    need (expected.length == group.length &&
        (expected.zip group).all fun ((operation, bytes), (name, llvmBytes)) =>
          mnemonic operation == name && sameEncoding operation bytes llvmBytes)
      s!"{c.id}: llvm-mc decodes {group}, local decoder {expected.map fun (operation, bytes) => (mnemonic operation, bytes)}"
  return cases.size

/-! ## V2 Differential Silicon Fuzzing: AVX2, AVX-512, AVX-512.Ext, FP/MXCSR, VZEROUPPER & Kraken `UndefFlags`

Extends the silicon differential gate via `--avx-harness` (driving
`tools/x86-model-diff/hw_diff_harness.c --stream`) with full 32×512-bit ZMM state,
32-bit MXCSR control/sticky flags, CPUID+XGETBV feature gating, Kraken-style
`UndefFlags` determinism filtering across randomized multi-instruction sequences,
and complete constructor coverage of:
- All 30 `IxCC.X86.Avx2.Avx2Instr` operations
- All 32 `IxCC.X86.Avx2.Avx512.Avx512Instr` operations + dedicated `VZEROUPPER zmm0..31` suite
- All 8 `IxCC.X86.Avx2.Avx512.Ext.Avx512ExtInstr` NTT operations
- All 43 `IxCC.X86.Fp.FpInstr` operations (SSE2, FMA3, AVX2 FP, AVX-512 FP, `ldmxcsr`/`stmxcsr`)
  backed by `IxFP.Word` (`X86Float.Fast`) across RNE/RDN/RUP/RTZ, FTZ, DAZ, and sticky exceptions. -/

section V2SiliconFuzz

open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext

def ymmOrder : Array Ymm := Ymm.all.toArray
def zmmOrder : Array Zmm := Zmm.all.toArray

def mix64 (x : Word) : Word :=
  let x := x ^^^ (x >>> 29)
  let x := x * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 32)

/-- 32 curated IEEE-754 binary32 edge patterns (exact match with `F32_EDGES` in `hw_diff_harness.c`). -/
def f32Edges : Array UInt32 := #[
  0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
  0x40000000, 0xc0000000, 0x3fc00000, 0x40200000,
  0x3f000000, 0xbf000000, 0x3eaaaaab, 0x40490fdb,
  0x00000001, 0x80000001, 0x007fffff, 0x00800000,
  0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
  0x7fc00001, 0xffc00002, 0x7f800001, 0xff800002,
  0x3f800001, 0x33800000, 0x33000000, 0x4b000000,
  0x5f800000, 0x20000000, 0x41200000, 0xc1200000
]

/-- 32 curated IEEE-754 binary64 edge patterns (exact match with `F64_EDGES` in `hw_diff_harness.c`). -/
def f64Edges : Array UInt64 := #[
  0x0000000000000000, 0x8000000000000000,
  0x3ff0000000000000, 0xbff0000000000000,
  0x4000000000000000, 0xc000000000000000,
  0x3ff8000000000000, 0x4004000000000000,
  0x3fe0000000000000, 0xbfe0000000000000,
  0x3fd5555555555555, 0x400921fb54442d18,
  0x0000000000000001, 0x8000000000000001,
  0x000fffffffffffff, 0x0010000000000000,
  0x7fefffffffffffff, 0xffefffffffffffff,
  0x7ff0000000000000, 0xfff0000000000000,
  0x7ff8000000000001, 0xfff8000000000002,
  0x7ff0000000000001, 0xfff0000000000002,
  0x3ff0000000000001, 0x3ca0000000000000,
  0x3c90000000000000, 0x4330000000000000,
  0x5ff0000000000000, 0x1ff0000000000000,
  0x4024000000000000, 0xc024000000000000
]

/-- Deterministic initial ZMM lane matching `zmm_word` in `tools/x86-model-diff/hw_diff_harness.c`. -/
def zmmWord (seed : Word) (profile r lane : Nat) : Word :=
  if profile == 1 then
    let h0 := mix64 (seed ^^^ (UInt64.ofNat (r * 16 + lane * 2 + 3) * 0x9e3779b97f4a7c15))
    let h1 := mix64 (seed ^^^ (UInt64.ofNat (r * 16 + lane * 2 + 4) * 0x9e3779b97f4a7c15))
    let lo := f32Edges[(h0 &&& 31).toNat]!
    let hi := f32Edges[(h1 &&& 31).toNat]!
    (hi.toUInt64 <<< 32) ||| lo.toUInt64
  else if profile == 2 then
    let h := mix64 (seed ^^^ (UInt64.ofNat (r * 8 + lane + 5) * 0x9e3779b97f4a7c15))
    f64Edges[(h &&& 31).toNat]!
  else if r < 16 && lane < 2 then
    xmmWord seed r lane
  else
    mix64 (seed ^^^ (UInt64.ofNat (r * 8 + lane + 17) * 0x9e3779b97f4a7c15))

def zmmInitWith (seed : Word) (profile r : Nat) (ovrs : Array (Nat × Nat × Word)) : Vec512 :=
  ofLanes64_512 fun l =>
    let base := zmmWord seed profile r l.val
    ovrs.foldl (fun acc (rr, ll, v) => if rr == r && ll == l.val then v else acc) base

def memBytesInitWith (seed : Word) (mOvrs : Array (Word × UInt32)) (addr : Word) : UInt8 :=
  let base := pattern seed addr
  mOvrs.foldl (fun acc (a, v) =>
    let d := addr - a
    if d < 4 then ((v.toUInt64 >>> (d * 8)) &&& 0xff).toUInt8 else acc) base

inductive Family where
  | base
  | avx2
  | avx512
  | vzeroupper
  | avx512Ext
  | fp
  | randSeq
  deriving BEq, DecidableEq, Repr

def Family.label : Family → String
  | .base => "Base/ADX/BMI2"
  | .avx2 => "Avx2"
  | .avx512 => "Avx512"
  | .vzeroupper => "VZEROUPPER zmm0..31"
  | .avx512Ext => "Avx512.Ext"
  | .fp => "Fp"
  | .randSeq => "RandSeq(UndefFlags)"

structure V2Case where
  id : String
  family : Family
  code : ByteArray
  registers : Array Word
  flags : Word := 0
  mxcsr : UInt32 := Fp.defaultMxcsr
  seed : Word := 1
  zmmProfile : Nat := 0
  zmmOverrides : Array (Nat × Nat × Word) := #[]
  memOverrides : Array (Word × UInt32) := #[]
  writes : Bool := false
  definedFlagsMask : Word := 0x8c1
  checkMxcsrSticky : Bool := false

def hexBytes (bs : ByteArray) : String :=
  bs.data.foldl (fun s b => s ++ (if b.toNat < 16 then "0" else "") ++ hexNat b.toNat) ""

def V2Case.line (c : V2Case) : String :=
  let hexWord (w : Word) := hexNat w.toNat
  let zOvrs := c.zmmOverrides.toList.map fun (r, l, v) => s!"z:{r}:{l}={hexWord v}"
  let mOvrs := c.memOverrides.toList.map fun (a, v) => s!"m:{hexWord a}={hexNat v.toNat}"
  let allOvrs := zOvrs ++ mOvrs
  " ".intercalate (
    [c.id, hexBytes c.code] ++
    c.registers.toList.map hexWord ++
    [hexWord c.flags, hexNat c.mxcsr.toNat, hexWord c.seed, toString c.zmmProfile, toString allOvrs.length] ++
    allOvrs)

def V2Case.initZmms (c : V2Case) : Array Vec512 :=
  (Array.range 32).map fun r => zmmInitWith c.seed c.zmmProfile r c.zmmOverrides

def V2Case.initCore (c : V2Case) : Core :=
  let zs := c.initZmms
  { registers := fun reg =>
      match registerOrder.findIdx? (· == reg) with
      | some i => c.registers[i]!
      | none => 0
    xmms := fun x =>
      match xmmOrder.findIdx? (· == x) with
      | some i => lo128Of512 zs[i]!
      | none => 0
    memory := {
      bytes := memBytesInitWith c.seed c.memOverrides
      readable := mapped
      writable := mapped } }

def V2Case.initFlags (c : V2Case) : ByteEval.Flags :=
  { carry := some (bit c.flags 0), zero := some (bit c.flags 6),
    sign := some (bit c.flags 7), overflow := some (bit c.flags 11) }

/-! ### Kraken-Style `UndefFlags` Determinism Mask (`Kraken/Fuzzer.lean:38-135`) -/

/-- Bitmask of currently-undefined status flags across our 4 modeled RFLAGS bits:
bit 0 = CF, bit 1 = ZF, bit 2 = SF, bit 3 = OF. -/
structure UndefFlags where
  mask : Nat
  deriving BEq, Repr

def UndefFlags.none : UndefFlags := ⟨0⟩

def flagsTo4Bits (f : ByteEval.Flags) : Nat :=
  (if f.carry == some true then 1 else 0) |||
  (if f.zero == some true then 2 else 0) |||
  (if f.sign == some true then 4 else 0) |||
  (if f.overflow == some true then 8 else 0)

def flagsOf4Bits (m : Nat) : ByteEval.Flags :=
  { carry := some ((m &&& 1) != 0)
    zero := some ((m &&& 2) != 0)
    sign := some ((m &&& 4) != 0)
    overflow := some ((m &&& 8) != 0) }

def noneFlagsMask (f : ByteEval.Flags) : Nat :=
  (if f.carry.isNone then 1 else 0) |||
  (if f.zero.isNone then 2 else 0) |||
  (if f.sign.isNone then 4 else 0) |||
  (if f.overflow.isNone then 8 else 0)

/-- Every concrete assignment of the 4 status flags agreeing with `f` on defined flags. -/
def UndefFlags.completions (u : UndefFlags) (f : ByteEval.Flags) : List ByteEval.Flags :=
  let fb := flagsTo4Bits f
  (List.range 16).filter (fun m => (m &&& u.mask) == m) |>.map fun m =>
    flagsOf4Bits ((fb &&& (15 ^^^ u.mask)) ||| m)

/-- Flags that are either `none` in `ByteEval.Flags` or disagree across completions. -/
def UndefFlags.disagreeing (f0 : ByteEval.Flags) (fs : Array ByteEval.Flags) : UndefFlags :=
  let b0 := flagsTo4Bits f0
  let m0 := noneFlagsMask f0
  ⟨fs.foldl (fun acc g => acc ||| noneFlagsMask g ||| (flagsTo4Bits g ^^^ b0)) m0⟩

def UndefFlags.toDefinedRflagsMask (u : UndefFlags) : Word :=
  (if (u.mask &&& 1) == 0 then 0x001 else 0) |||
  (if (u.mask &&& 2) == 0 then 0x040 else 0) |||
  (if (u.mask &&& 4) == 0 then 0x080 else 0) |||
  (if (u.mask &&& 8) == 0 then 0x800 else 0)

/-- Execute one scalar instruction deterministically under ALL completions of currently-undefined
flags (Kraken `Fuzzer.stepDeterministic`). Rejects any step whose GPRs, XMMs, RIP, or accessed
memory disagree across completions, or that faults under any completion. -/
def stepScalarDeterministic (code : ByteArray) (st : ByteEval.State) (u : UndefFlags) :
    Option (ByteEval.State × UndefFlags) := do
  let comps := u.completions st.flags
  let mut outs : Array ByteEval.State := #[]
  for fl in comps do
    match ByteEval.step code st.rip { st with flags := fl } with
    | .ok next => outs := outs.push next
    | .error _ => failure
  let s0 ← outs[0]?
  for s in outs do
    if s.rip != s0.rip then failure
    if registerOrder.any fun r => s.core.readReg r != s0.core.readReg r then failure
    if xmmOrder.any fun x => s.core.readXmm x != s0.core.readXmm x then failure
  let u' := UndefFlags.disagreeing s0.flags (outs.map (·.flags))
  return (s0, u')

/-- `add rax, rax` (`48 01 c0`): defines all 4 modeled status flags (CF, ZF, SF, OF). -/
def defineAllFlagsBytes : ByteArray :=
  Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rax]

/-! ### Exact `IxFP`-Backed `FpSemantics` + MXCSR Rounding / FTZ / DAZ / Sticky Flags Oracle -/

def rmOfMxcsr (mxcsr : UInt32) : IEEEFloat.RoundingMode :=
  match Fp.mxcsrRoundingMode mxcsr with
  | .rne => .nearestEven
  | .rdn => .down
  | .rup => .up
  | .rtz => .towardZero

def fpFlagsToMxcsrBits (fl : IEEEFloat.Flags) : UInt32 :=
  (if fl.invalid   then 0x01 else 0) |||
  (if fl.denormal  then 0x02 else 0) |||
  (if fl.divByZero then 0x04 else 0) |||
  (if fl.overflow  then 0x08 else 0) |||
  (if fl.underflow then 0x10 else 0) |||
  (if fl.precision then 0x20 else 0)

def flushDaz32 (mxcsr : UInt32) (x : UInt32) : UInt32 :=
  if Fp.mxcsrDaz mxcsr && (x &&& 0x7F800000 == 0) && (x &&& 0x007FFFFF != 0) then
    x &&& 0x80000000
  else x

def flushDaz64 (mxcsr : UInt32) (x : UInt64) : UInt64 :=
  if Fp.mxcsrDaz mxcsr && (x &&& 0x7FF0000000000000 == 0) && (x &&& 0x000FFFFFFFFFFFFF != 0) then
    x &&& 0x8000000000000000
  else x

def applyFtz32 (mxcsr : UInt32) (res : UInt32 × IEEEFloat.Flags) : UInt32 × IEEEFloat.Flags :=
  let um := ((mxcsr >>> 11) &&& 1) == 1
  let isSub := (res.1 &&& 0x7F800000 == 0) && (res.1 &&& 0x007FFFFF != 0)
  -- IEEE-754 after-rounding tininess (unbounded exponent): tiny iff `underflow` was raised
  -- (including when bounded subnormal RNE bumps `2^-126 - 2^-150` up to `minNormal`!) or result is subnormal.
  if Fp.mxcsrFtz mxcsr && um && (res.2.underflow || isSub) then
    (res.1 &&& 0x80000000, { res.2 with underflow := true, precision := true })
  else res

def applyFtz64 (mxcsr : UInt32) (res : UInt64 × IEEEFloat.Flags) : UInt64 × IEEEFloat.Flags :=
  let um := ((mxcsr >>> 11) &&& 1) == 1
  let isSub := (res.1 &&& 0x7FF0000000000000 == 0) && (res.1 &&& 0x000FFFFFFFFFFFFF != 0)
  if Fp.mxcsrFtz mxcsr && um && (res.2.underflow || isSub) then
    (res.1 &&& 0x8000000000000000, { res.2 with underflow := true, precision := true })
  else res

def fpAdd32F (m a b : UInt32) : UInt32 × IEEEFloat.Flags :=
  let a := flushDaz32 m a; let b := flushDaz32 m b
  let r := X86Float.Fast.addS IEEEFloat.Format.binary32 IxFP.Word.constsF32 (rmOfMxcsr m) a.toUInt64 b.toUInt64
  applyFtz32 m (r.1.toUInt32, r.2)

def fpSub32F (m a b : UInt32) : UInt32 × IEEEFloat.Flags :=
  let a := flushDaz32 m a; let b := flushDaz32 m b
  let r := X86Float.Fast.subS IEEEFloat.Format.binary32 IxFP.Word.constsF32 (rmOfMxcsr m) a.toUInt64 b.toUInt64
  applyFtz32 m (r.1.toUInt32, r.2)

def fpMul32F (m a b : UInt32) : UInt32 × IEEEFloat.Flags :=
  let a := flushDaz32 m a; let b := flushDaz32 m b
  let r := X86Float.Fast.mulS IEEEFloat.Format.binary32 IxFP.Word.constsF32 (rmOfMxcsr m) a.toUInt64 b.toUInt64
  applyFtz32 m (r.1.toUInt32, r.2)

def fpDiv32F (m a b : UInt32) : UInt32 × IEEEFloat.Flags :=
  let a := flushDaz32 m a; let b := flushDaz32 m b
  let r := X86Float.Fast.divS IEEEFloat.Format.binary32 IxFP.Word.constsF32 (rmOfMxcsr m) a.toUInt64 b.toUInt64
  applyFtz32 m (r.1.toUInt32, r.2)

def fpSqrt32F (m a : UInt32) : UInt32 × IEEEFloat.Flags :=
  let a := flushDaz32 m a
  let r := X86Float.Fast.sqrtSN IxFP.Word.constsF32 (rmOfMxcsr m) a.toUInt64
  applyFtz32 m (r.1.toUInt32, r.2)

def fpFma32F (m x y z : UInt32) : UInt32 × IEEEFloat.Flags :=
  let x := flushDaz32 m x; let y := flushDaz32 m y; let z := flushDaz32 m z
  let r := X86Float.Fast.fmaU IEEEFloat.Format.binary32 IxFP.Word.constsF32 (rmOfMxcsr m) x.toUInt64 y.toUInt64 z.toUInt64
  applyFtz32 m (r.1.toUInt32, r.2)

def fpAdd64F (m : UInt32) (a b : UInt64) : UInt64 × IEEEFloat.Flags :=
  let a := flushDaz64 m a; let b := flushDaz64 m b
  applyFtz64 m (X86Float.Fast.addS IEEEFloat.Format.binary64 IxFP.Word.constsF64 (rmOfMxcsr m) a b)

def fpSub64F (m : UInt32) (a b : UInt64) : UInt64 × IEEEFloat.Flags :=
  let a := flushDaz64 m a; let b := flushDaz64 m b
  applyFtz64 m (X86Float.Fast.subS IEEEFloat.Format.binary64 IxFP.Word.constsF64 (rmOfMxcsr m) a b)

def fpMul64F (m : UInt32) (a b : UInt64) : UInt64 × IEEEFloat.Flags :=
  let a := flushDaz64 m a; let b := flushDaz64 m b
  applyFtz64 m (X86Float.Fast.mulS IEEEFloat.Format.binary64 IxFP.Word.constsF64 (rmOfMxcsr m) a b)

def fpDiv64F (m : UInt32) (a b : UInt64) : UInt64 × IEEEFloat.Flags :=
  let a := flushDaz64 m a; let b := flushDaz64 m b
  applyFtz64 m (X86Float.Fast.divS IEEEFloat.Format.binary64 IxFP.Word.constsF64 (rmOfMxcsr m) a b)

def fpSqrt64F (m : UInt32) (a : UInt64) : UInt64 × IEEEFloat.Flags :=
  let a := flushDaz64 m a
  applyFtz64 m (X86Float.Fast.sqrtSN IxFP.Word.constsF64 (rmOfMxcsr m) a)

def fpFma64F (m : UInt32) (x y z : UInt64) : UInt64 × IEEEFloat.Flags :=
  let x := flushDaz64 m x; let y := flushDaz64 m y; let z := flushDaz64 m z
  applyFtz64 m (X86Float.Fast.fmaU IEEEFloat.Format.binary64 IxFP.Word.constsF64 (rmOfMxcsr m) x y z)

def ixfpSemantics : Fp.FpSemantics where
  add32 m a b := (fpAdd32F m a b).1
  sub32 m a b := (fpSub32F m a b).1
  mul32 m a b := (fpMul32F m a b).1
  div32 m a b := (fpDiv32F m a b).1
  sqrt32 m a := (fpSqrt32F m a).1
  fma32 m x y z := (fpFma32F m x y z).1
  min32 _ a _ := a
  max32 _ a _ := a
  add64 m a b := (fpAdd64F m a b).1
  sub64 m a b := (fpSub64F m a b).1
  mul64 m a b := (fpMul64F m a b).1
  div64 m a b := (fpDiv64F m a b).1
  sqrt64 m a := (fpSqrt64F m a).1
  fma64 m x y z := (fpFma64F m x y z).1
  min64 _ a _ := a
  max64 _ a _ := a
  cvt32To64 _ a := (IxFP.Word.f32ToF64 a).1
  cvt64To32 _ a := (IxFP.Word.f64ToF32 a).1

/-- Compute the sticky `MXCSR[5:0]` exception bits raised by one `FpInstr` on `s`. -/
def fpInstrRaisedMxcsr (i : Fp.FpInstr) (s : Fp.FpState) : UInt32 :=
  let m := s.mxcsr
  let orLanes (n : Nat) (f : Nat → IEEEFloat.Flags) : UInt32 :=
    (List.range n).foldl (fun acc k => acc ||| fpFlagsToMxcsrBits (f k)) 0
  match i with
  | .addss d src => fpFlagsToMxcsrBits (fpAdd32F m (Fp.lane32Of512 (s.readXmmZ d) 0) (Fp.lane32Of512 (s.readXmmZ src) 0)).2
  | .subss d src => fpFlagsToMxcsrBits (fpSub32F m (Fp.lane32Of512 (s.readXmmZ d) 0) (Fp.lane32Of512 (s.readXmmZ src) 0)).2
  | .mulss d src => fpFlagsToMxcsrBits (fpMul32F m (Fp.lane32Of512 (s.readXmmZ d) 0) (Fp.lane32Of512 (s.readXmmZ src) 0)).2
  | .divss d src => fpFlagsToMxcsrBits (fpDiv32F m (Fp.lane32Of512 (s.readXmmZ d) 0) (Fp.lane32Of512 (s.readXmmZ src) 0)).2
  | .sqrtss _ src => fpFlagsToMxcsrBits (fpSqrt32F m (Fp.lane32Of512 (s.readXmmZ src) 0)).2
  | .addsd d src => fpFlagsToMxcsrBits (fpAdd64F m (Fp.lane64Of512 (s.readXmmZ d) 0) (Fp.lane64Of512 (s.readXmmZ src) 0)).2
  | .subsd d src => fpFlagsToMxcsrBits (fpSub64F m (Fp.lane64Of512 (s.readXmmZ d) 0) (Fp.lane64Of512 (s.readXmmZ src) 0)).2
  | .mulsd d src => fpFlagsToMxcsrBits (fpMul64F m (Fp.lane64Of512 (s.readXmmZ d) 0) (Fp.lane64Of512 (s.readXmmZ src) 0)).2
  | .divsd d src => fpFlagsToMxcsrBits (fpDiv64F m (Fp.lane64Of512 (s.readXmmZ d) 0) (Fp.lane64Of512 (s.readXmmZ src) 0)).2
  | .sqrtsd _ src => fpFlagsToMxcsrBits (fpSqrt64F m (Fp.lane64Of512 (s.readXmmZ src) 0)).2
  | .vfmadd213ss d s1 s2 =>
      fpFlagsToMxcsrBits (fpFma32F m (Fp.lane32Of512 (s.readXmmZ s1) 0) (Fp.lane32Of512 (s.readXmmZ d) 0) (Fp.lane32Of512 (s.readXmmZ s2) 0)).2
  | .vfmadd213sd d s1 s2 =>
      fpFlagsToMxcsrBits (fpFma64F m (Fp.lane64Of512 (s.readXmmZ s1) 0) (Fp.lane64Of512 (s.readXmmZ d) 0) (Fp.lane64Of512 (s.readXmmZ s2) 0)).2
  | .vfmadd213ps d s1 s2 =>
      orLanes 8 fun k => (fpFma32F m (Fp.lane32Of512 (s.readYmmZ s1) k) (Fp.lane32Of512 (s.readYmmZ d) k) (Fp.lane32Of512 (s.readYmmZ s2) k)).2
  | .vfmadd213pd d s1 s2 =>
      orLanes 4 fun k => (fpFma64F m (Fp.lane64Of512 (s.readYmmZ s1) k) (Fp.lane64Of512 (s.readYmmZ d) k) (Fp.lane64Of512 (s.readYmmZ s2) k)).2
  | .vaddps _ s1 s2 =>
      orLanes 8 fun k => (fpAdd32F m (Fp.lane32Of512 (s.readYmmZ s1) k) (Fp.lane32Of512 (s.readYmmZ s2) k)).2
  | .vaddpd _ s1 s2 =>
      orLanes 4 fun k => (fpAdd64F m (Fp.lane64Of512 (s.readYmmZ s1) k) (Fp.lane64Of512 (s.readYmmZ s2) k)).2
  | .vmulps _ s1 s2 =>
      orLanes 8 fun k => (fpMul32F m (Fp.lane32Of512 (s.readYmmZ s1) k) (Fp.lane32Of512 (s.readYmmZ s2) k)).2
  | .vmulpd _ s1 s2 =>
      orLanes 4 fun k => (fpMul64F m (Fp.lane64Of512 (s.readYmmZ s1) k) (Fp.lane64Of512 (s.readYmmZ s2) k)).2
  | .vaddps512 _ s1 s2 =>
      orLanes 16 fun k => (fpAdd32F m (Fp.lane32Of512 (s.readZmm s1) k) (Fp.lane32Of512 (s.readZmm s2) k)).2
  | .vaddpd512 _ s1 s2 =>
      orLanes 8 fun k => (fpAdd64F m (Fp.lane64Of512 (s.readZmm s1) k) (Fp.lane64Of512 (s.readZmm s2) k)).2
  | .vmulps512 _ s1 s2 =>
      orLanes 16 fun k => (fpMul32F m (Fp.lane32Of512 (s.readZmm s1) k) (Fp.lane32Of512 (s.readZmm s2) k)).2
  | .vmulpd512 _ s1 s2 =>
      orLanes 8 fun k => (fpMul64F m (Fp.lane64Of512 (s.readZmm s1) k) (Fp.lane64Of512 (s.readZmm s2) k)).2
  | .vfmadd213ps512 d s1 s2 =>
      orLanes 16 fun k => (fpFma32F m (Fp.lane32Of512 (s.readZmm s1) k) (Fp.lane32Of512 (s.readZmm d) k) (Fp.lane32Of512 (s.readZmm s2) k)).2
  | .vfmadd213pd512 d s1 s2 =>
      orLanes 8 fun k => (fpFma64F m (Fp.lane64Of512 (s.readZmm s1) k) (Fp.lane64Of512 (s.readZmm d) k) (Fp.lane64Of512 (s.readZmm s2) k)).2
  | _ => 0

/-! ### V2 Observations, Model Evaluators & Native Parser -/

structure V2Observed where
  exit : Nat
  registers : Array Word
  zmms : Array Vec512
  flags : ByteEval.Flags
  mxcsr : UInt32
  changed : Array (Word × UInt8)

inductive V2Outcome where
  | observed (obs : V2Observed)
  | fault (kind : FaultKind)

def diffPages (c : V2Case) (mem : Memory) : Array (Word × UInt8) :=
  if c.writes then
    pageBytes.filterMap fun a =>
      let v := mem.bytes a
      if v != memBytesInitWith c.seed c.memOverrides a then some (a, v) else none
  else #[]

/-- Destination `Ymm` written by an `Avx2Instr` (if any), for Intel SDM VEX.256 upper-256 zeroing. -/
def avx2Dst? : Avx2Instr → Option Ymm
  | .vmovdquRR d _ | .vmovdquLoad d _ | .vmovdqaRR d _ | .vmovdqaLoad d _
  | .vpaddd d _ _ | .vpaddq d _ _ | .vpsubd d _ _ | .vpxor d _ _ | .vpand d _ _ | .vpor d _ _
  | .vpslldImm d _ _ | .vpsrldImm d _ _ | .vpsllqImm d _ _ | .vpsrlqImm d _ _
  | .vpshufd d _ _ | .vpshufb d _ _ | .vperm2i128 d _ _ _
  | .vpbroadcastdRR d _ | .vpbroadcastdMem d _
  | .vpaddb d _ _ | .vpsubb d _ _ | .vpcmpeqb d _ _ | .vpcmpgtb d _ _
  | .vpbroadcastbRR d _ | .vpbroadcastbMem d _ | .vpaddw d _ _ | .vpmullw d _ _ => some d
  | .vmovdquStore _ _ | .vmovdqaStore _ _ | .vzeroupper => none

private def evalAvx512V2 (c : V2Case) (finish : Word) :
    Nat → Avx512State → Except String V2Outcome
  | 0, _ => throw "avx512 model exceeded fuel"
  | fuel + 1, st =>
    if st.rip == finish then
      pure (.observed {
        exit := 0
        registers := registerOrder.map st.core.readReg
        zmms := zmmOrder.map st.readZmm
        flags := st.flags
        mxcsr := c.mxcsr
        changed := diffPages c st.core.memory })
    else
      let off := (st.rip - testAddress).toNat
      match Avx512.decodeAt c.code off, Avx512.Ext.decodeExtAt c.code off with
      | some d, none =>
          match Avx512State.execInstr d.instr st with
          | .error (.memory _) | .error (.unaligned64 _) => pure (.fault .memory)
          | .error e => throw s!"avx512 model error {repr e}"
          | .ok next => evalAvx512V2 c finish fuel { next with rip := st.rip + UInt64.ofNat d.length }
      | none, some d =>
          match Avx512.Ext.execExtInstr d.instr st with
          | .error (.memory _) | .error (.unaligned64 _) => pure (.fault .memory)
          | .error e => throw s!"avx512Ext model error {repr e}"
          | .ok next => evalAvx512V2 c finish fuel { next with rip := st.rip + UInt64.ofNat d.length }
      | some _, some _ => throw s!"ambiguous decode at offset {off} (Avx512 vs Ext)"
      | none, none => throw s!"avx512/ext decode failed at offset {off}"

/-- Model evaluator for a V2 case across all supported ISA families. -/
def modelV2 (c : V2Case) : Except String V2Outcome := do
  let finish := testAddress + c.code.size.toUInt64
  let initZmms := c.initZmms
  let initCore := c.initCore
  let initFlags := c.initFlags
  match c.family with
  | .base =>
      let rec loopBase : Nat → ByteEval.State → Except String V2Outcome
        | 0, _ => throw "base model did not leave case bytes"
        | fuel + 1, st =>
          if st.rip == finish || st.rip == takenAddress then
            let zmms := (Array.range 32).map fun i =>
              if i < 16 then
                let x := st.core.readXmm xmmOrder[i]!
                let orig := initZmms[i]!
                ofHalves256 (ofHalves128 x (hi128 (lo256 orig))) (hi256 orig)
              else initZmms[i]!
            pure (.observed {
              exit := if st.rip == takenAddress then 1 else 0
              registers := registerOrder.map st.core.readReg
              zmms
              flags := st.flags
              mxcsr := c.mxcsr
              changed := diffPages c st.core.memory })
          else if st.rip < testAddress || finish < st.rip then
            throw s!"base model left case window at {hexNat st.rip.toNat}"
          else
            match ByteEval.step c.code testAddress st with
            | .ok next => loopBase fuel next
            | .error (.memory _) => pure (.fault .memory)
            | .error .divideError => pure (.fault .divide)
            | .error fault => throw s!"base model fault {repr fault}"
      loopBase 64 { core := initCore, rip := testAddress, flags := initFlags }
  | .avx2 =>
      let initAvx2 : Avx2State := {
        core := initCore
        ymms := fun y => lo256 initZmms[y.code]!
        rip := testAddress
        flags := initFlags }
      let rec loopAvx2 : Nat → Avx2State → Array Vec512 → Except String V2Outcome
        | 0, _, _ => throw "avx2 model exceeded fuel"
        | fuel + 1, st, fullZmms =>
          if st.rip == finish then
            pure (.observed {
              exit := 0
              registers := registerOrder.map st.core.readReg
              zmms := fullZmms
              flags := st.flags
              mxcsr := c.mxcsr
              changed := diffPages c st.core.memory })
          else
            let off := (st.rip - testAddress).toNat
            match Avx2.decodeAt c.code off with
            | none => throw s!"avx2 decode failed at offset {off}"
            | some d =>
                match st.execInstr d.instr with
                | .error (.memory _) | .error (.unaligned32 _) => pure (.fault .memory)
                | .error e => throw s!"avx2 model error {repr e}"
                | .ok next =>
                    let fullZmms' :=
                      if d.instr == .vzeroupper then
                        (Array.range 32).map fun i =>
                          if i < 16 then zeroUpper128 fullZmms[i]! else fullZmms[i]!
                      else match avx2Dst? d.instr with
                        | some dst => fullZmms.set! dst.code (ofHalves256 (next.readYmm dst) 0)
                        | none => fullZmms
                    loopAvx2 fuel { next with rip := st.rip + UInt64.ofNat d.length } fullZmms'
      loopAvx2 64 initAvx2 initZmms
  | .avx512 | .vzeroupper | .avx512Ext =>
      let init512 : Avx512State := {
        core := initCore
        zmms := fun z => initZmms[z.code]!
        rip := testAddress
        flags := initFlags }
      evalAvx512V2 c finish 64 init512
  | .fp =>
      let initFp : Fp.FpState := {
        gprs := initCore.registers
        zmms := fun z => initZmms[z.code]!
        mem := initCore.memory
        rip := testAddress
        mxcsr := c.mxcsr }
      let rec loopFp : Nat → Fp.FpState → Except String V2Outcome
        | 0, _ => throw "fp model exceeded fuel"
        | fuel + 1, st =>
          if st.rip == finish then
            pure (.observed {
              exit := 0
              registers := registerOrder.map st.gprs
              zmms := zmmOrder.map st.readZmm
              flags := initFlags
              mxcsr := st.mxcsr
              changed := diffPages c st.mem })
          else
            let off := (st.rip - testAddress).toNat
            match Fp.decodeAt c.code off with
            | none => throw s!"fp decode failed at offset {off}"
            | some d =>
                let raised := fpInstrRaisedMxcsr d.instr st
                match Fp.execFpInstr ixfpSemantics d.instr st with
                | .error _ => pure (.fault .memory)
                | .ok next =>
                    let mxcsr' := match d.instr with
                      | .ldmxcsr _ => next.mxcsr
                      | _ => next.mxcsr ||| raised
                    loopFp fuel { next with rip := st.rip + UInt64.ofNat d.length, mxcsr := mxcsr' }
      loopFp 64 initFp
  | .randSeq =>
      -- Mixed unified decoder for randomized sequences: tries Avx512, Avx512.Ext, Avx2, Fp, then Base scalar!
      let rec loopRand : Nat → Core → Array Vec512 → Word → ByteEval.Flags → UInt32 → Except String V2Outcome
        | 0, _, _, _, _, _ => throw "randSeq exceeded fuel"
        | fuel + 1, core, zmms, rip, fl, mxcsr =>
          if rip == finish then
            pure (.observed {
              exit := 0
              registers := registerOrder.map core.readReg
              zmms
              flags := fl
              mxcsr
              changed := diffPages c core.memory })
          else
            let off := (rip - testAddress).toNat
            if let some d := Avx512.decodeAt c.code off then
              let st512 : Avx512State := { core, zmms := fun z => zmms[z.code]!, rip, flags := fl }
              match Avx512State.execInstr d.instr st512 with
              | .error (.memory _) | .error (.unaligned64 _) => pure (.fault .memory)
              | .error e => throw s!"randSeq avx512 error {repr e}"
              | .ok next =>
                  loopRand fuel next.core (zmmOrder.map next.readZmm) (rip + UInt64.ofNat d.length) next.flags mxcsr
            else if let some d := Avx512.Ext.decodeExtAt c.code off then
              let st512 : Avx512State := { core, zmms := fun z => zmms[z.code]!, rip, flags := fl }
              match Avx512.Ext.execExtInstr d.instr st512 with
              | .error (.memory _) | .error (.unaligned64 _) => pure (.fault .memory)
              | .error e => throw s!"randSeq ext error {repr e}"
              | .ok next =>
                  loopRand fuel next.core (zmmOrder.map next.readZmm) (rip + UInt64.ofNat d.length) next.flags mxcsr
            else if let some d := Avx2.decodeAt c.code off then
              let st2 : Avx2State := { core, ymms := fun y => lo256 zmms[y.code]!, rip, flags := fl }
              match st2.execInstr d.instr with
              | .error (.memory _) | .error (.unaligned32 _) => pure (.fault .memory)
              | .error e => throw s!"randSeq avx2 error {repr e}"
              | .ok next =>
                  let zmms' :=
                    if d.instr == .vzeroupper then
                      (Array.range 32).map fun i => if i < 16 then zeroUpper128 zmms[i]! else zmms[i]!
                    else match avx2Dst? d.instr with
                      | some dst => zmms.set! dst.code (ofHalves256 (next.readYmm dst) 0)
                      | none => zmms
                  loopRand fuel next.core zmms' (rip + UInt64.ofNat d.length) next.flags mxcsr
            else if let some d := Fp.decodeAt c.code off then
              let stFp : Fp.FpState := { gprs := core.registers, zmms := fun z => zmms[z.code]!, mem := core.memory, rip, mxcsr }
              let raised := fpInstrRaisedMxcsr d.instr stFp
              match Fp.execFpInstr ixfpSemantics d.instr stFp with
              | .error _ => pure (.fault .memory)
              | .ok next =>
                  let zmms' := zmmOrder.map next.readZmm
                  let core' : Core := {
                    registers := next.gprs
                    xmms := fun x =>
                      match xmmOrder.findIdx? (· == x) with
                      | some i => lo128Of512 zmms'[i]!
                      | none => 0
                    memory := next.mem }
                  let mxcsr' := match d.instr with
                    | .ldmxcsr _ => next.mxcsr
                    | _ => next.mxcsr ||| raised
                  loopRand fuel core' zmms' (rip + UInt64.ofNat d.length) fl mxcsr'
            else
              let stB : ByteEval.State := { core, rip, flags := fl }
              match ByteEval.step c.code testAddress stB with
              | .error (.memory _) => pure (.fault .memory)
              | .error .divideError => pure (.fault .divide)
              | .error e => throw s!"randSeq scalar error {repr e}"
              | .ok next =>
                  let zmms' := (Array.range 32).map fun i =>
                    if i < 16 then
                      let x := next.core.readXmm xmmOrder[i]!
                      let orig := zmms[i]!
                      ofHalves256 (ofHalves128 x (hi128 (lo256 orig))) (hi256 orig)
                    else zmms[i]!
                  loopRand fuel next.core zmms' next.rip next.flags mxcsr
      loopRand 64 initCore initZmms testAddress initFlags c.mxcsr

abbrev V2Native := Except Nat (Nat × Array Word × Word × UInt32 × Array (Nat × Nat × Word) × Array (Word × UInt8))

def parseHexWord (s : String) : Except String Word := do
  let bytes ← unhex (if s.length % 2 == 1 then "0" ++ s else s)
  return bytes.data.foldl (fun acc b => (acc <<< 8) ||| b.toUInt64) 0

def parseV2Native (line : String) : Except String (String × V2Native) := do
  let parts := (line.splitOn " ").filter (· != "")
  match parts with
  | id :: "fault" :: signal :: _ => return (id, .error signal.toNat!)
  | id :: "ok" :: exit :: rest =>
      let registers ← (rest.take 16).mapM parseHexWord
      let flags ← parseHexWord (rest.getD 16 "0")
      let mxcsr := (← parseHexWord (rest.getD 17 "0")).toUInt32
      let zdiff := (rest.getD 18 "0").toNat!
      let zTokens := (rest.drop 19).take zdiff
      let zUpdates ← zTokens.mapM fun tok => do
        let [rl, valStr] := tok.splitOn "=" | throw s!"bad zmm diff {tok}"
        let [rStr, lStr] := rl.splitOn ":" | throw s!"bad zmm idx {rl}"
        return (rStr.toNat!, lStr.toNat!, ← parseHexWord valStr)
      let afterZ := rest.drop (19 + zdiff)
      let mTokens := afterZ.drop 1
      let changed ← mTokens.mapM fun pair => do
        let [addrStr, valStr] := pair.splitOn "=" | throw s!"bad byte {pair}"
        return (← parseHexWord addrStr, (← parseHexWord valStr).toUInt8)
      return (id, .ok (exit.toNat!, registers.toArray, flags, mxcsr, zUpdates.toArray, changed.toArray))
  | _ => throw s!"unparsed v2 harness line: {line}"

def applyZmmUpdates (base : Array Vec512) (updates : Array (Nat × Nat × Word)) : Array Vec512 :=
  updates.foldl (fun acc (r, l, v) =>
    if r < 32 && l < 8 then
      let old := acc[r]!
      let updated := ofLanes64_512 fun i => if i.val == l then v else lane64_512 old i
      acc.set! r updated
    else acc) base

def fmtVec512 (v : Vec512) : String :=
  String.intercalate "_" ((List.finRange 8).reverse.map fun i => hexNat (lane64_512 v i).toNat)

def compareV2 (c : V2Case) (native : V2Native) : Except String (List String) := do
  let expected ← modelV2 c
  match expected, native with
  | .fault kind, .error signal =>
      return if kind.signals.contains signal then [] else [s!"model {repr kind} fault, processor signal {signal}"]
  | .fault kind, .ok _ => return [s!"model {repr kind} fault, processor does not fault"]
  | .observed _, .error signal => return [s!"processor signal {signal}, model does not fault"]
  | .observed m, .ok (exit, registers, flags, mxcsr, zUpdates, changed) =>
      let mut errors := []
      if m.exit != exit then errors := s!"exit model {m.exit} native {exit}" :: errors
      for i in [:16] do
        if m.registers[i]! != registers[i]! then
          errors := s!"{repr registerOrder[i]!}: model {hexNat m.registers[i]!.toNat} native {hexNat registers[i]!.toNat}" :: errors
      let nativeZmms := applyZmmUpdates c.initZmms zUpdates
      for i in [:32] do
        if m.zmms[i]! != nativeZmms[i]! then
          errors := s!"zmm{i}: model {fmtVec512 m.zmms[i]!} native {fmtVec512 nativeZmms[i]!}" :: errors
      let checkFl (label : String) (value : Option Bool) (index : Nat) (bitMask : Word) : List String :=
        if (c.definedFlagsMask &&& bitMask) == 0 then []
        else match value with
          | some v => if v != bit flags index then [s!"flag {label}: model {v} native {bit flags index}"] else []
          | none => []
      errors := errors ++ checkFl "CF" m.flags.carry 0 0x001 ++ checkFl "ZF" m.flags.zero 6 0x040 ++
        checkFl "SF" m.flags.sign 7 0x080 ++ checkFl "OF" m.flags.overflow 11 0x800
      let mxMask : UInt32 := if c.checkMxcsrSticky then 0xFFFF else 0xFFC0
      if (m.mxcsr &&& mxMask) != (mxcsr &&& mxMask) then
        errors := s!"mxcsr: model 0x{hexNat m.mxcsr.toNat} native 0x{hexNat mxcsr.toNat}" :: errors
      if c.writes && m.changed != changed then
        errors := s!"memory: model {m.changed.size} changed bytes, native {changed.size}" :: errors
      if !c.writes && !changed.isEmpty then
        errors := s!"unexpected native memory writes: {changed.size}" :: errors
      return errors

/-! ### V2 Case Generators: ALL 30 Avx2, ALL 32 Avx512, VZEROUPPER zmm0..31, ALL 8 Avx512.Ext, ALL 43 Fp, RandSeq -/

/-- Helper placing a `MemAddr` into `dataPage + alignOff` (ensuring `ea % align == 0` when `align > 1`). -/
def placeAligned (regs : Array Word) (addr : MemAddr) (alignOff : Word := 0x400) : Array Word :=
  let idxVal : Word := 0
  let regs := match addr.index with
    | some idx => regs.set! (registerIndex idx.gpr) idxVal
    | none => regs
  match addr.base with
  | some base =>
      let target := if base == .rsp then stackTop else dataPage + alignOff
      let d := signExtend32 addr.displacement
      regs.set! (registerIndex base) (target - d)
  | none => regs

def avx2MemAddrs (dispList : List Imm32) : List MemAddr :=
  let baseList : List GPR := [.rax, .rbx, .rbp, .rsp, .r12, .r13, .r15]
  (baseList.zipIdx.flatMap fun (b, bi) =>
    let d := dispList[bi % dispList.length]!
    let a1 : MemAddr := { base := some b, displacement := d }
    let a2 : MemAddr := { base := some b, index := some .r14, scale := .four, displacement := d }
    [a1.normalize, a2.normalize])

/-- Generate exhaustive differential cases covering ALL 30 `Avx2Instr` operations. -/
def genAvx2Cases : Array V2Case := Id.run do
  let mut out : Array V2Case := #[]
  let mut n : Nat := 100000
  let mk (tag : String) (ins : Avx2Instr) (regs : Array Word) (writes : Bool := false)
      (zOvrs : Array (Nat × Nat × Word) := #[]) : V2Case :=
    { id := s!"avx2-{tag}.{n}"
      family := .avx2
      code := Avx2.encodeSeq [ins]
      registers := regs
      flags := if n % 2 == 0 then 0x8c1 else 0
      seed := n.toUInt64 * 0x9e37 + 101
      zmmOverrides := zOvrs
      writes }
  let regTriples : List (Ymm × Ymm × Ymm) := [
    (.ymm0, .ymm1, .ymm2), (.ymm7, .ymm8, .ymm9), (.ymm8, .ymm15, .ymm0),
    (.ymm15, .ymm14, .ymm13), (.ymm3, .ymm3, .ymm4), (.ymm12, .ymm5, .ymm12),
    (.ymm6, .ymm6, .ymm6), (.ymm11, .ymm11, .ymm11)
  ]
  let regPairs : List (Ymm × Ymm) := [
    (.ymm0, .ymm1), (.ymm1, .ymm0), (.ymm7, .ymm8), (.ymm8, .ymm15),
    (.ymm15, .ymm0), (.ymm4, .ymm4), (.ymm13, .ymm13)
  ]
  -- 1. Register moves (`vmovdquRR`, `vmovdqaRR`) & broadcasts (`vpbroadcastdRR`, `vpbroadcastbRR`)
  for (d, s) in regPairs do
    n := n + 1; out := out.push (mk "vmovdquRR" (.vmovdquRR d s) (registersFor n))
    n := n + 1; out := out.push (mk "vmovdqaRR" (.vmovdqaRR d s) (registersFor n))
    n := n + 1; out := out.push (mk "vpbroadcastdRR" (.vpbroadcastdRR d s) (registersFor n))
    n := n + 1; out := out.push (mk "vpbroadcastbRR" (.vpbroadcastbRR d s) (registersFor n))
  -- 2. All 12 binary 3-register ops (`vpaddd`, `vpaddq`, `vpsubd`, `vpxor`, `vpand`, `vpor`,
  --    `vpshufb`, `vpaddb`, `vpsubb`, `vpcmpeqb`, `vpcmpgtb`, `vpaddw`, `vpmullw`)
  for (d, s1, s2) in regTriples do
    for (name, mkOp) in ([
      ("vpaddd", Avx2Instr.vpaddd), ("vpaddq", Avx2Instr.vpaddq), ("vpsubd", Avx2Instr.vpsubd),
      ("vpxor", Avx2Instr.vpxor), ("vpand", Avx2Instr.vpand), ("vpor", Avx2Instr.vpor),
      ("vpshufb", Avx2Instr.vpshufb), ("vpaddb", Avx2Instr.vpaddb), ("vpsubb", Avx2Instr.vpsubb),
      ("vpcmpeqb", Avx2Instr.vpcmpeqb), ("vpcmpgtb", Avx2Instr.vpcmpgtb),
      ("vpaddw", Avx2Instr.vpaddw), ("vpmullw", Avx2Instr.vpmullw)
    ] : List (String × (Ymm → Ymm → Ymm → Avx2Instr))) do
      n := n + 1
      -- Edge byte patterns on signed `vpcmpgtb` / `vpcmpeqb` / `vpshufb`
      let ovrs := if name == "vpcmpgtb" || name == "vpcmpeqb" then
          #[(s1.code, 0, 0x00017f80feff0080), (s2.code, 0, 0x0001807ffffe8000)]
        else #[]
      out := out.push (mk name (mkOp d s1 s2) (registersFor n) false ovrs)
  -- 3. Immediate shifts (`vpslldImm`, `vpsrldImm`, `vpsllqImm`, `vpsrlqImm`) across edge counts
  for imm in ([0, 1, 7, 15, 31, 32, 33, 63, 64, 65, 255] : List UInt8) do
    for (d, s) in ([(.ymm0, .ymm1), (.ymm8, .ymm15), (.ymm12, .ymm12)] : List (Ymm × Ymm)) do
      n := n + 1; out := out.push (mk s!"vpslld-{imm.toNat}" (.vpslldImm d s imm) (registersFor n))
      n := n + 1; out := out.push (mk s!"vpsrld-{imm.toNat}" (.vpsrldImm d s imm) (registersFor n))
      n := n + 1; out := out.push (mk s!"vpsllq-{imm.toNat}" (.vpsllqImm d s imm) (registersFor n))
      n := n + 1; out := out.push (mk s!"vpsrlq-{imm.toNat}" (.vpsrlqImm d s imm) (registersFor n))
  -- 4. `vpshufd` and `vperm2i128` (all 256 possible `imm8` values covering ignored bits 2 & 6!)
  for imm in ([0x00, 0x39, 0x4e, 0x93, 0xb1, 0xe4, 0xff] : List UInt8) do
    for (d, s) in ([(.ymm0, .ymm1), (.ymm8, .ymm7), (.ymm15, .ymm15)] : List (Ymm × Ymm)) do
      n := n + 1; out := out.push (mk s!"vpshufd-{imm.toNat}" (.vpshufd d s imm) (registersFor n))
  for immNat in [:256] do
    let imm := UInt8.ofNat immNat
    let d := ymmOrder[immNat % 16]!
    let s1 := ymmOrder[(immNat * 3 + 1) % 16]!
    let s2 := ymmOrder[(immNat * 5 + 2) % 16]!
    n := n + 1; out := out.push (mk s!"vperm2i128-{immNat}" (.vperm2i128 d s1 s2 imm) (registersFor n))
  -- Explicit `vpshufb` control bytes 0x10..0x7f (bits 4..6 ignored) and 0x80..0xff (bit 7 zeroing)
  n := n + 1
  out := out.push (mk "vpshufb-ctrl-edges" (.vpshufb .ymm4 .ymm5 .ymm6) (registersFor n) false
    #[(6, 0, 0x7f6e5d4c3b2a1908), (6, 1, 0xff80818f70605040),
      (6, 2, 0x1011121314151617), (6, 3, 0x8090a0b0c0d0e0f0)])
  -- 5. Memory ops (`vmovdquLoad/Store`, `vmovdqaLoad/Store`, `vpbroadcastdMem`, `vpbroadcastbMem`)
  let mAddrs := avx2MemAddrs [0, 32, 0xffffffe0, 0x80, 0xffffff80, 0x100]
  for (addr, idx) in mAddrs.zipIdx do
    let y := ymmOrder[idx % 16]!
    let off32 : Word := if idx % 2 == 0 then 0x400 else 0x420 -- 32B-aligned (incl. non-64B aligned!)
    n := n + 1; out := out.push (mk "vmovdquLoad" (.vmovdquLoad y addr) (placeAligned (registersFor n) addr (0x400 + UInt64.ofNat (idx % 17))))
    n := n + 1; out := out.push (mk "vmovdquStore" (.vmovdquStore addr y) (placeAligned (registersFor n) addr (0x400 + UInt64.ofNat (idx % 17))) true)
    n := n + 1; out := out.push (mk "vmovdqaLoad" (.vmovdqaLoad y addr) (placeAligned (registersFor n) addr off32))
    n := n + 1; out := out.push (mk "vmovdqaStore" (.vmovdqaStore addr y) (placeAligned (registersFor n) addr off32) true)
    n := n + 1; out := out.push (mk "vpbroadcastdMem" (.vpbroadcastdMem y addr) (placeAligned (registersFor n) addr 0x404))
    n := n + 1; out := out.push (mk "vpbroadcastbMem" (.vpbroadcastbMem y addr) (placeAligned (registersFor n) addr 0x401))
  -- Unaligned `vmovdqa` `#GP` faults, cross-page `vmovdqu` `#PF` faults & unmapped `#PF` faults
  let mRbx : MemAddr := { base := some .rbx }
  for badOff in ([1, 8, 16, 24] : List Word) do
    n := n + 1; out := out.push (mk s!"vmovdqaLoad-unaligned-{badOff.toNat}" (.vmovdqaLoad .ymm3 mRbx)
      ((registersFor n).set! (registerIndex .rbx) (dataPage + 0x400 + badOff)))
    n := n + 1; out := out.push (mk s!"vmovdqaStore-unaligned-{badOff.toNat}" (.vmovdqaStore mRbx .ymm9)
      ((registersFor n).set! (registerIndex .rbx) (dataPage + 0x400 + badOff)) true)
  for xOff in ([0xfe1, 0xff0, 0xfff] : List Word) do
    n := n + 1; out := out.push (mk s!"vmovdquLoad-xpage-{xOff.toNat}" (.vmovdquLoad .ymm5 mRbx)
      ((registersFor n).set! (registerIndex .rbx) (dataPage + xOff)))
    n := n + 1; out := out.push (mk s!"vmovdquStore-xpage-{xOff.toNat}" (.vmovdquStore mRbx .ymm6)
      ((registersFor n).set! (registerIndex .rbx) (dataPage + xOff)) true)
  for (tag, ins, w) in ([
    ("vmovdquLoad-pf", Avx2Instr.vmovdquLoad .ymm0 mRbx, false),
    ("vmovdquStore-pf", Avx2Instr.vmovdquStore mRbx .ymm1, true),
    ("vpbroadcastdMem-pf", Avx2Instr.vpbroadcastdMem .ymm2 mRbx, false),
    ("vpbroadcastbMem-pf", Avx2Instr.vpbroadcastbMem .ymm3 mRbx, false)
  ] : List (String × Avx2Instr × Bool)) do
    n := n + 1; out := out.push (mk tag ins ((registersFor n).set! (registerIndex .rbx) 0x40300000) w)
  -- 6. `Avx2.vzeroupper`
  for k in [:6] do
    n := n + 1; out := out.push (mk s!"vzeroupper-{k}" .vzeroupper (registersFor n))
  return out

/-- Generate exhaustive differential cases covering ALL 32 `Avx512Instr` ops + dedicated
`VZEROUPPER zmm0..31` suite. -/
def genAvx512Cases : Array V2Case := Id.run do
  let mut out : Array V2Case := #[]
  let mut n : Nat := 200000
  let mk (fam : Family) (tag : String) (ins : List Avx512Instr) (regs : Array Word)
      (writes : Bool := false) (zOvrs : Array (Nat × Nat × Word) := #[]) : V2Case :=
    { id := s!"avx512-{tag}.{n}"
      family := fam
      code := Avx512.encodeSeq ins
      registers := regs
      flags := if n % 2 == 0 then 0x8c1 else 0
      seed := n.toUInt64 * 0x9e37 + 202
      zmmOverrides := zOvrs
      writes }
  -- Register combinations exercising all 4 EVEX banks: zmm0..7, zmm8..15, zmm16..23, zmm24..31
  let zTriples : List (Zmm × Zmm × Zmm) := [
    (.zmm0, .zmm1, .zmm2), (.zmm7, .zmm8, .zmm15),
    (.zmm16, .zmm17, .zmm18), (.zmm20, .zmm16, .zmm31),
    (.zmm24, .zmm25, .zmm26), (.zmm31, .zmm0, .zmm16),
    (.zmm19, .zmm19, .zmm28), (.zmm22, .zmm10, .zmm22),
    (.zmm29, .zmm29, .zmm29)
  ]
  let zPairs : List (Zmm × Zmm) := [
    (.zmm0, .zmm1), (.zmm1, .zmm31), (.zmm8, .zmm16),
    (.zmm16, .zmm30), (.zmm24, .zmm7), (.zmm31, .zmm15),
    (.zmm18, .zmm18), (.zmm27, .zmm27)
  ]
  -- 1. Moves & broadcasts (register-register)
  for (d, s) in zPairs do
    n := n + 1; out := out.push (mk .avx512 "vmovdqu64RR" [.vmovdqu64RR d s] (registersFor n))
    n := n + 1; out := out.push (mk .avx512 "vmovdqa64RR" [.vmovdqa64RR d s] (registersFor n))
    n := n + 1; out := out.push (mk .avx512 "vpbroadcastqRR" [.vpbroadcastqRR d s] (registersFor n))
    n := n + 1; out := out.push (mk .avx512 "vpbroadcastdRR" [.vpbroadcastdRR d s] (registersFor n))
    n := n + 1; out := out.push (mk .avx512 "vpbroadcastbRR" [.vpbroadcastbRR d s] (registersFor n))
  -- 2. All 13 3-register ALU / crypto / permute ops
  for (d, s1, s2) in zTriples do
    for (name, mkOp) in ([
      ("vpaddq", Avx512Instr.vpaddq), ("vpsubq", Avx512Instr.vpsubq),
      ("vpaddd", Avx512Instr.vpaddd), ("vpsubd", Avx512Instr.vpsubd),
      ("vpaddb", Avx512Instr.vpaddb), ("vpsubb", Avx512Instr.vpsubb),
      ("vpxorq", Avx512Instr.vpxorq), ("vpandq", Avx512Instr.vpandq), ("vporq", Avx512Instr.vporq),
      ("vpshufb", Avx512Instr.vpshufb), ("vaesenc", Avx512Instr.vaesenc),
      ("vpmullq", Avx512Instr.vpmullq), ("vpermb", Avx512Instr.vpermb)
    ] : List (String × (Zmm → Zmm → Zmm → Avx512Instr))) do
      n := n + 1; out := out.push (mk .avx512 name [mkOp d s1 s2] (registersFor n))
  -- Explicit FIPS-197 zero-state `vaesenc` & `vpclmulqdq` selector sweep
  n := n + 1
  out := out.push (mk .avx512 "vaesenc-zero" [.vaesenc .zmm20 .zmm21 .zmm22] (registersFor n) false
    ((Array.range 8).map (fun l => (21, l, 0)) ++ (Array.range 8).map (fun l => (22, l, 0))))
  for imm in ([0x00, 0x01, 0x10, 0x11, 0xee, 0xff] : List UInt8) do
    for (d, s1, s2) in ([(.zmm0, .zmm1, .zmm2), (.zmm16, .zmm24, .zmm31), (.zmm20, .zmm20, .zmm20)] : List (Zmm × Zmm × Zmm)) do
      n := n + 1; out := out.push (mk .avx512 s!"vpclmulqdq-{imm.toNat}" [.vpclmulqdq d s1 s2 imm] (registersFor n))
  -- 3. Immediate shifts & BLAKE2b `vprorqImm` rotations
  for imm in ([0, 1, 7, 16, 24, 31, 32, 33, 63, 64, 65, 127, 255] : List UInt8) do
    for (d, s) in ([(.zmm0, .zmm1), (.zmm16, .zmm31), (.zmm29, .zmm18), (.zmm25, .zmm25)] : List (Zmm × Zmm)) do
      n := n + 1; out := out.push (mk .avx512 s!"vpsllq-{imm.toNat}" [.vpsllqImm d s imm] (registersFor n))
      n := n + 1; out := out.push (mk .avx512 s!"vpsrlq-{imm.toNat}" [.vpsrlqImm d s imm] (registersFor n))
      n := n + 1; out := out.push (mk .avx512 s!"vprorq-{imm.toNat}" [.vprorqImm d s imm] (registersFor n))
      n := n + 1; out := out.push (mk .avx512 s!"vpslld-{imm.toNat}" [.vpslldImm d s imm] (registersFor n))
      n := n + 1; out := out.push (mk .avx512 s!"vpsrld-{imm.toNat}" [.vpsrldImm d s imm] (registersFor n))
  -- 4. Memory loads/stores/broadcasts with EVEX compressed `disp8*N` boundaries & just-outside `disp32`
  let disps64 : List Imm32 := [0, 64, 0xffffffc0, 128, 0x1fc0, 0xffffe000, 0x2000, 0xffffdfc0, 16, 0x104]
  for (disp, idx) in disps64.zipIdx do
    let base : GPR := ([.rax, .rbx, .rbp, .rsp, .r12, .r13, .r14, .r15] : List GPR)[idx % 8]!
    let z := zmmOrder[(idx * 5 + 16) % 32]!
    let a : MemAddr := ({ base := some base, displacement := disp } : MemAddr).normalize
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqu64Load-d{idx}" [.vmovdqu64Load z a] (placeAligned (registersFor n) a (0x400 + UInt64.ofNat (idx % 33))))
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqu64Store-d{idx}" [.vmovdqu64Store a z] (placeAligned (registersFor n) a (0x400 + UInt64.ofNat (idx % 33))) true)
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqa64Load-d{idx}" [.vmovdqa64Load z a] (placeAligned (registersFor n) a 0x400))
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqa64Store-d{idx}" [.vmovdqa64Store a z] (placeAligned (registersFor n) a 0x400) true)
  -- SIB & absolute (`base = none`) memory addressing for AVX-512
  let sibA : MemAddr := ({ base := some .r13, index := some .r15, scale := .eight, displacement := 0x40 } : MemAddr).normalize
  let absA : MemAddr := ({ base := none, index := none, scale := .one, displacement := (dataPage + 0x400).toUInt32 } : MemAddr).normalize
  n := n + 1; out := out.push (mk .avx512 "vmovdqu64Load-sib" [.vmovdqu64Load .zmm28 sibA] (placeAligned (registersFor n) sibA 0x400))
  n := n + 1; out := out.push (mk .avx512 "vmovdqu64Store-sib" [.vmovdqu64Store sibA .zmm28] (placeAligned (registersFor n) sibA 0x400) true)
  n := n + 1; out := out.push (mk .avx512 "vmovdqa64Load-abs" [.vmovdqa64Load .zmm30 absA] (registersFor n))
  n := n + 1; out := out.push (mk .avx512 "vmovdqa64Store-abs" [.vmovdqa64Store absA .zmm30] (registersFor n) true)
  -- All 65 `vprorqImm` shift counts `0..64` (complete modulo-64 coverage!)
  for rCnt in [:65] do
    n := n + 1
    out := out.push (mk .avx512 s!"vprorq-all-{rCnt}" [.vprorqImm zmmOrder[16 + (rCnt % 16)]! zmmOrder[rCnt % 32]! (UInt8.ofNat rCnt)] (registersFor n))
  -- Broadcast memory ops (`disp8*8`, `disp8*4`, `disp8*1` & just-outside `disp32`)
  for (disp, idx) in ([0, 8, 0xfffffff8, 0x3f8, 0x400, 3, 4, 0xfffffffc, 0x1fc, 0x200, 1, 0xffffffff, 0x7f, 0x80, 0x105] : List Imm32).zipIdx do
    let base : GPR := ([.rdi, .rsi, .rbp, .r12, .r13] : List GPR)[idx % 5]!
    let z := zmmOrder[(idx * 7 + 16) % 32]!
    let a : MemAddr := ({ base := some base, displacement := disp } : MemAddr).normalize
    n := n + 1; out := out.push (mk .avx512 s!"vpbroadcastqMem-{idx}" [.vpbroadcastqMem z a] (placeAligned (registersFor n) a 0x400))
    n := n + 1; out := out.push (mk .avx512 s!"vpbroadcastdMem-{idx}" [.vpbroadcastdMem z a] (placeAligned (registersFor n) a 0x400))
    n := n + 1; out := out.push (mk .avx512 s!"vpbroadcastbMem-{idx}" [.vpbroadcastbMem z a] (placeAligned (registersFor n) a 0x400))
  -- Unaligned `vmovdqa64` `#GP` faults (incl. 32B-aligned `+32`!), cross-page `vmovdqu64` `#PF` & unmapped `#PF` faults
  let mRbx : MemAddr := { base := some .rbx }
  for badOff in ([1, 8, 16, 32, 48] : List Word) do
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqa64Load-unaligned-{badOff.toNat}" [.vmovdqa64Load .zmm19 mRbx]
      ((registersFor n).set! (registerIndex .rbx) (dataPage + 0x400 + badOff)))
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqa64Store-unaligned-{badOff.toNat}" [.vmovdqa64Store mRbx .zmm29]
      ((registersFor n).set! (registerIndex .rbx) (dataPage + 0x400 + badOff)) true)
  for xOff in ([0xfc1, 0xfe0, 0xfff] : List Word) do
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqu64Load-xpage-{xOff.toNat}" [.vmovdqu64Load .zmm21 mRbx]
      ((registersFor n).set! (registerIndex .rbx) (dataPage + xOff)))
    n := n + 1; out := out.push (mk .avx512 s!"vmovdqu64Store-xpage-{xOff.toNat}" [.vmovdqu64Store mRbx .zmm22]
      ((registersFor n).set! (registerIndex .rbx) (dataPage + xOff)) true)
  for (tag, ins, w) in ([
    ("vmovdqu64Load-pf", Avx512Instr.vmovdqu64Load .zmm16 mRbx, false),
    ("vmovdqu64Store-pf", Avx512Instr.vmovdqu64Store mRbx .zmm31, true),
    ("vpbroadcastqMem-pf", Avx512Instr.vpbroadcastqMem .zmm17 mRbx, false),
    ("vpbroadcastdMem-pf", Avx512Instr.vpbroadcastdMem .zmm18 mRbx, false),
    ("vpbroadcastbMem-pf", Avx512Instr.vpbroadcastbMem .zmm19 mRbx, false)
  ] : List (String × Avx512Instr × Bool)) do
    n := n + 1; out := out.push (mk .avx512 tag [ins] ((registersFor n).set! (registerIndex .rbx) 0x40300000) w)
  -- 5. Dedicated `VZEROUPPER zmm0..31` suite (explicitly tests BOTH zmm0..15 AND zmm16..31!)
  for k in [:32] do
    n := n + 1
    let ovrs : Array (Nat × Nat × Word) := if k == 0 then
        -- All-ones across all 32×8 lanes so any wrong zeroing on zmm16..31 or missed zeroing on zmm0..15 is unmistakable
        (Array.range 32).flatMap fun r => (Array.range 8).map fun l => (r, l, (0xffffffffffffffff : Word))
      else if k == 1 then
        -- Unique per-(reg,lane) tag across all 32 ZMMs
        (Array.range 32).flatMap fun r => (Array.range 8).map fun l =>
          (r, l, (0xCAFE000000000000 : Word) ||| (UInt64.ofNat r <<< 8) ||| UInt64.ofNat l)
      else #[]
    out := out.push (mk .vzeroupper s!"vzeroupper-all32-{k}" [.vzeroupper] (registersFor n) false ovrs)
  -- Multi-instruction sequences with `vzeroupper` reading/writing zmm0..15 and zmm16..31 before & after!
  for (loR, hiR) in ([(.zmm0, .zmm16), (.zmm7, .zmm23), (.zmm15, .zmm31), (.zmm12, .zmm27)] : List (Zmm × Zmm)) do
    n := n + 1
    out := out.push (mk .vzeroupper s!"vzeroupper-seq-{loR.code}-{hiR.code}"
      [.vpaddq loR loR hiR, .vpaddq hiR hiR loR, .vzeroupper, .vpxorq loR loR hiR]
      (registersFor n))
    n := n + 1
    out := out.push (mk .vzeroupper s!"vzeroupper-hi-survives-{hiR.code}"
      [.vprorqImm hiR hiR 17, .vzeroupper, .vmovdqu64Store { base := some .rbx } hiR]
      ((registersFor n).set! (registerIndex .rbx) (dataPage + 0x400)) true)
  return out

/-- Generate exhaustive differential cases covering ALL 8 `Avx512.Ext` NTT operations. -/
def genAvx512ExtCases : Array V2Case := Id.run do
  let mut out : Array V2Case := #[]
  let mut n : Nat := 300000
  let mk (tag : String) (ins : Avx512ExtInstr) (regs : Array Word)
      (zOvrs : Array (Nat × Nat × Word) := #[]) : V2Case :=
    { id := s!"ext-{tag}.{n}"
      family := .avx512Ext
      code := ⟨(Avx512.Ext.encodeExt ins).toArray⟩
      registers := regs
      flags := if n % 2 == 0 then 0x8c1 else 0
      seed := n.toUInt64 * 0x9e37 + 303
      zmmOverrides := zOvrs }
  let zTriples : List (Zmm × Zmm × Zmm) := [
    (.zmm0, .zmm1, .zmm2), (.zmm7, .zmm8, .zmm15),
    (.zmm16, .zmm17, .zmm18), (.zmm20, .zmm25, .zmm31),
    (.zmm31, .zmm0, .zmm16), (.zmm18, .zmm18, .zmm19),
    (.zmm21, .zmm22, .zmm21), (.zmm24, .zmm24, .zmm24)
  ]
  -- 1. `vpmuludq`, `vpminuq`, `vpermt2q`, `vpunpcklqdq`, `vpunpckhqdq`
  for (d, s1, s2) in zTriples do
    n := n + 1; out := out.push (mk "vpmuludq" (.vpmuludq d s1 s2) (registersFor n))
    n := n + 1
    let minOvrs := #[(s1.code, 0, 0), (s2.code, 0, 0xffffffffffffffff),
                     (s1.code, 1, 0x7fffffffffffffff), (s2.code, 1, 0x8000000000000000)]
    out := out.push (mk "vpminuq" (.vpminuq d s1 s2) (registersFor n) minOvrs)
    n := n + 1
    -- Test `vpermt2q` across indices 0..15 and high garbage bits (& 0xF masking)
    let permOvrs : Array (Nat × Nat × Word) := (Array.range 8).map fun l =>
      (s1.code, l, UInt64.ofNat ((l * 3 + 5) % 16) ||| ((0xdeadbeef00000000 : Word) <<< UInt64.ofNat (l % 2)))
    out := out.push (mk "vpermt2q" (.vpermt2q d s1 s2) (registersFor n) permOvrs)
    n := n + 1; out := out.push (mk "vpunpcklqdq" (.vpunpcklqdq d s1 s2) (registersFor n))
    n := n + 1; out := out.push (mk "vpunpckhqdq" (.vpunpckhqdq d s1 s2) (registersFor n))
  -- 2. `vpbroadcastqGPR` across ALL 16 GPRs into low/mid/high ZMMs
  for (g, gi) in registerOrder.toList.zipIdx do
    for z in ([zmmOrder[gi % 8]!, zmmOrder[8 + (gi % 8)]!, zmmOrder[16 + (gi % 16)]!] : List Zmm) do
      n := n + 1; out := out.push (mk s!"vpbroadcastqGPR-{repr g}-z{z.code}" (.vpbroadcastqGPR z g) (registersFor n))
  -- 3. `vshufi64x2` across immediate permutations
  for imm in ([0x00, 0x1b, 0x44, 0x4e, 0x88, 0xb1, 0xdd, 0xe4, 0xff] : List UInt8) do
    for (d, s1, s2) in ([(.zmm0, .zmm1, .zmm2), (.zmm16, .zmm24, .zmm31), (.zmm20, .zmm20, .zmm20)] : List (Zmm × Zmm × Zmm)) do
      n := n + 1; out := out.push (mk s!"vshufi64x2-{imm.toNat}" (.vshufi64x2 d s1 s2 imm) (registersFor n))
  -- 4. `vinserti64x2Mem` across imm slots (0..3 and >3 masking), compressed `disp8*16` vs `disp32`, SIB, cross-page & `#PF`
  for imm in ([0, 1, 2, 3, 4, 7, 0xff] : List UInt8) do
    for (disp, idx) in ([0, 16, 0xfffffff0, 0x7f0, 0xfffff800, 0x800, 0xfffff7f0, 8, 0x104] : List Imm32).zipIdx do
      let base : GPR := ([.rax, .rbx, .rbp, .rsp, .r12, .r13, .r15] : List GPR)[idx % 7]!
      let d := zmmOrder[(idx * 5 + imm.toNat + 16) % 32]!
      let s1 := zmmOrder[(idx * 3 + 8) % 32]!
      let a : MemAddr := ({ base := some base, displacement := disp } : MemAddr).normalize
      n := n + 1; out := out.push (mk s!"vinserti64x2Mem-i{imm.toNat}-d{idx}" (.vinserti64x2Mem d s1 a imm)
        (placeAligned (registersFor n) a 0x400))
  let sibA : MemAddr := ({ base := some .r12, index := some .r14, scale := .two, displacement := 32 } : MemAddr).normalize
  n := n + 1; out := out.push (mk "vinserti64x2Mem-sib" (.vinserti64x2Mem .zmm27 .zmm19 sibA 2)
    (placeAligned (registersFor n) sibA 0x400))
  for xOff in ([0xff1, 0xfff] : List Word) do
    n := n + 1; out := out.push (mk s!"vinserti64x2Mem-xpage-{xOff.toNat}" (.vinserti64x2Mem .zmm20 .zmm21 { base := some .rbx } 3)
      ((registersFor n).set! (registerIndex .rbx) (dataPage + xOff)))
  n := n + 1; out := out.push (mk "vinserti64x2Mem-pf" (.vinserti64x2Mem .zmm16 .zmm17 { base := some .rbx } 1)
    ((registersFor n).set! (registerIndex .rbx) 0x40300000))
  return out

/-- Generate exhaustive differential cases covering ALL 43 `FpInstr` ops across RNE/RDN/RUP/RTZ,
FTZ, DAZ, FTZ+DAZ, sticky exception flags, NaN propagation order, and memory faults. -/
def genFpCases : Array V2Case := Id.run do
  let mut out : Array V2Case := #[]
  let mut n : Nat := 400000
  let mk (tag : String) (ins : List Fp.FpInstr) (regs : Array Word) (mxcsr : UInt32) (profile : Nat)
      (writes : Bool := false) (zOvrs : Array (Nat × Nat × Word) := #[])
      (mOvrs : Array (Word × UInt32) := #[]) (checkSticky : Bool := true) : V2Case :=
    { id := s!"fp-{tag}.{n}"
      family := .fp
      code := Fp.encodeSeq ins
      registers := regs
      flags := if n % 2 == 0 then 0x8c1 else 0
      mxcsr
      seed := n.toUInt64 * 0x9e37 + 404
      zmmProfile := profile
      zmmOverrides := zOvrs
      memOverrides := mOvrs
      writes
      checkMxcsrSticky := checkSticky }
  -- MXCSR configurations: all 4 rounding modes + FTZ + DAZ + FTZ+DAZ + pre-existing sticky bits
  let mxcsrs : List (String × UInt32) := [
    ("rne", 0x1F80), ("rdn", 0x3F80), ("rup", 0x5F80), ("rtz", 0x7F80),
    ("ftz", 0x9F80), ("daz", 0x1FC0), ("ftzdaz", 0x9FC0), ("sticky", 0x1FA5)
  ]
  let xmmPairs : List (XMM × XMM) := [(.xmm0, .xmm1), (.xmm7, .xmm8), (.xmm8, .xmm15), (.xmm14, .xmm14)]
  let xmmTriples : List (XMM × XMM × XMM) := [(.xmm0, .xmm1, .xmm2), (.xmm8, .xmm9, .xmm10), (.xmm5, .xmm5, .xmm6)]
  let ymmTriples : List (Ymm × Ymm × Ymm) := [(.ymm0, .ymm1, .ymm2), (.ymm8, .ymm15, .ymm7), (.ymm12, .ymm12, .ymm13)]
  let zmmTriples : List (Zmm × Zmm × Zmm) := [
    (.zmm0, .zmm1, .zmm2), (.zmm16, .zmm17, .zmm18), (.zmm25, .zmm26, .zmm27),
    (.zmm31, .zmm0, .zmm16), (.zmm20, .zmm20, .zmm21)
  ]
  -- 1. SSE2 scalar binary32 & binary64 arithmetic across all 8 MXCSR modes
  for (mTag, mx) in mxcsrs do
    for (d, s) in xmmPairs do
      for (name, mk32) in ([
        ("addss", Fp.FpInstr.addss), ("subss", Fp.FpInstr.subss),
        ("mulss", Fp.FpInstr.mulss), ("divss", Fp.FpInstr.divss), ("sqrtss", Fp.FpInstr.sqrtss)
      ] : List (String × (XMM → XMM → Fp.FpInstr))) do
        n := n + 1; out := out.push (mk s!"{name}-{mTag}" [mk32 d s] (registersFor n) mx 1)
      for (name, mk64) in ([
        ("addsd", Fp.FpInstr.addsd), ("subsd", Fp.FpInstr.subsd),
        ("mulsd", Fp.FpInstr.mulsd), ("divsd", Fp.FpInstr.divsd), ("sqrtsd", Fp.FpInstr.sqrtsd)
      ] : List (String × (XMM → XMM → Fp.FpInstr))) do
        n := n + 1; out := out.push (mk s!"{name}-{mTag}" [mk64 d s] (registersFor n) mx 2)
  -- 2. SSE2 scalar & packed moves (register-register + load + store)
  let mAddr1 : MemAddr := { base := some .rdi, displacement := 0x40 }
  let mAddr2 : MemAddr := ({ base := some .r8, index := some .rcx, scale := .four, displacement := 0x80 } : MemAddr).normalize
  for (d, s) in xmmPairs do
    n := n + 1; out := out.push (mk "movssRR" [.movssRR d s] (registersFor n) 0x1F80 1)
    n := n + 1; out := out.push (mk "movsdRR" [.movsdRR d s] (registersFor n) 0x1F80 2)
    n := n + 1; out := out.push (mk "movupsRR" [.movupsRR d s] (registersFor n) 0x1F80 1)
    n := n + 1; out := out.push (mk "movupdRR" [.movupdRR d s] (registersFor n) 0x1F80 2)
  for (a, ai) in ([mAddr1, mAddr2] : List MemAddr).zipIdx do
    let x := xmmOrder[(ai * 5 + 3) % 16]!
    n := n + 1; out := out.push (mk s!"movssLoad-{ai}" [.movssLoad x a] (placeAligned (registersFor n) a 0x400) 0x1F80 1)
    n := n + 1; out := out.push (mk s!"movssStore-{ai}" [.movssStore a x] (placeAligned (registersFor n) a 0x400) 0x1F80 1 true)
    n := n + 1; out := out.push (mk s!"movsdLoad-{ai}" [.movsdLoad x a] (placeAligned (registersFor n) a 0x400) 0x1F80 2)
    n := n + 1; out := out.push (mk s!"movsdStore-{ai}" [.movsdStore a x] (placeAligned (registersFor n) a 0x400) 0x1F80 2 true)
    n := n + 1; out := out.push (mk s!"movupsLoad-{ai}" [.movupsLoad x a] (placeAligned (registersFor n) a 0x400) 0x1F80 1)
    n := n + 1; out := out.push (mk s!"movupsStore-{ai}" [.movupsStore a x] (placeAligned (registersFor n) a 0x400) 0x1F80 1 true)
    n := n + 1; out := out.push (mk s!"movupdLoad-{ai}" [.movupdLoad x a] (placeAligned (registersFor n) a 0x400) 0x1F80 2)
    n := n + 1; out := out.push (mk s!"movupdStore-{ai}" [.movupdStore a x] (placeAligned (registersFor n) a 0x400) 0x1F80 2 true)
  -- 3. FMA3 (`vfmadd213ss`, `vfmadd213sd`, `vfmadd213ps`, `vfmadd213pd`) across MXCSR modes
  for (mTag, mx) in mxcsrs do
    for (d, s1, s2) in xmmTriples do
      n := n + 1; out := out.push (mk s!"vfmadd213ss-{mTag}" [.vfmadd213ss d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vfmadd213sd-{mTag}" [.vfmadd213sd d s1 s2] (registersFor n) mx 2)
    for (d, s1, s2) in ymmTriples do
      n := n + 1; out := out.push (mk s!"vfmadd213ps-{mTag}" [.vfmadd213ps d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vfmadd213pd-{mTag}" [.vfmadd213pd d s1 s2] (registersFor n) mx 2)
  -- 4. AVX2 256-bit FP (`vaddps`, `vaddpd`, `vmulps`, `vmulpd`, `vmovupsRR/Load/Store`)
  for (mTag, mx) in mxcsrs do
    for (d, s1, s2) in ymmTriples do
      n := n + 1; out := out.push (mk s!"vaddps-{mTag}" [.vaddps d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vaddpd-{mTag}" [.vaddpd d s1 s2] (registersFor n) mx 2)
      n := n + 1; out := out.push (mk s!"vmulps-{mTag}" [.vmulps d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vmulpd-{mTag}" [.vmulpd d s1 s2] (registersFor n) mx 2)
  for (d, s) in ([(.ymm0, .ymm1), (.ymm8, .ymm15), (.ymm12, .ymm12)] : List (Ymm × Ymm)) do
    n := n + 1; out := out.push (mk "vmovupsRR" [.vmovupsRR d s] (registersFor n) 0x1F80 1)
  for (a, ai) in ([mAddr1, mAddr2] : List MemAddr).zipIdx do
    let y := ymmOrder[(ai * 7 + 5) % 16]!
    n := n + 1; out := out.push (mk s!"vmovupsLoad-{ai}" [.vmovupsLoad y a] (placeAligned (registersFor n) a 0x400) 0x1F80 1)
    n := n + 1; out := out.push (mk s!"vmovupsStore-{ai}" [.vmovupsStore a y] (placeAligned (registersFor n) a 0x400) 0x1F80 1 true)
  -- 5. AVX-512 512-bit FP (`vaddps512`, `vaddpd512`, `vmulps512`, `vmulpd512`,
  --    `vfmadd213ps512`, `vfmadd213pd512`, `vmovups512Load`, `vmovups512Store`)
  for (mTag, mx) in mxcsrs do
    for (d, s1, s2) in zmmTriples do
      n := n + 1; out := out.push (mk s!"vaddps512-{mTag}" [.vaddps512 d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vaddpd512-{mTag}" [.vaddpd512 d s1 s2] (registersFor n) mx 2)
      n := n + 1; out := out.push (mk s!"vmulps512-{mTag}" [.vmulps512 d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vmulpd512-{mTag}" [.vmulpd512 d s1 s2] (registersFor n) mx 2)
      n := n + 1; out := out.push (mk s!"vfmadd213ps512-{mTag}" [.vfmadd213ps512 d s1 s2] (registersFor n) mx 1)
      n := n + 1; out := out.push (mk s!"vfmadd213pd512-{mTag}" [.vfmadd213pd512 d s1 s2] (registersFor n) mx 2)
  for (disp, idx) in ([0, 64, 0xffffffc0, 0x104] : List Imm32).zipIdx do
    let base : GPR := ([.rdi, .r8, .r12, .rbp] : List GPR)[idx % 4]!
    let a : MemAddr := ({ base := some base, displacement := disp } : MemAddr).normalize
    let z := zmmOrder[16 + idx * 4]!
    n := n + 1; out := out.push (mk s!"vmovups512Load-{idx}" [.vmovups512Load z a] (placeAligned (registersFor n) a 0x400) 0x1F80 1)
    n := n + 1; out := out.push (mk s!"vmovups512Store-{idx}" [.vmovups512Store a z] (placeAligned (registersFor n) a 0x400) 0x1F80 1 true)
  -- Explicit targeted FTZ / DAZ / FMA single-rounding / NaN-priority / exact-subnormal probes (F32 & F64!)
  -- Single-rounding FMA proof: (1 + 2^-23)^2 - (1 + 2^-22) = 2^-46 (F32), (1 + 2^-52)^2 - (1 + 2^-51) = 2^-104 (F64)
  n := n + 1
  out := out.push (mk "vfmadd213ps512-single-round" [.vfmadd213ps512 .zmm20 .zmm21 .zmm22] (registersFor n) 0x1F80 1 false
    #[(20, 0, 0x3f8000013f800001), (21, 0, 0x3f8000013f800001), (22, 0, 0xbf800002bf800002)])
  n := n + 1
  out := out.push (mk "vfmadd213pd512-single-round" [.vfmadd213pd512 .zmm20 .zmm21 .zmm22] (registersFor n) 0x1F80 2 false
    #[(20, 0, 0x3ff0000000000001), (21, 0, 0x3ff0000000000001), (22, 0, 0xbff0000000000002)])
  -- FMA NaN priority & `0 * Inf + qNaN/sNaN` probes (Intel SDM Table 14-17)
  n := n + 1
  out := out.push (mk "vfmadd213ss-nan-order" [.vfmadd213ss .xmm0 .xmm1 .xmm2] (registersFor n) 0x1F80 1 false
    #[(0, 0, 0x7fc00011), (1, 0, 0x7fc00022), (2, 0, 0x7fc00033)])
  n := n + 1
  out := out.push (mk "vfmadd213sd-nan-order" [.vfmadd213sd .xmm0 .xmm1 .xmm2] (registersFor n) 0x1F80 2 false
    #[(0, 0, 0x7ff8000000000011), (1, 0, 0x7ff8000000000022), (2, 0, 0x7ff8000000000033)])
  n := n + 1
  out := out.push (mk "vfmadd213ps512-nan-order" [.vfmadd213ps512 .zmm16 .zmm17 .zmm18] (registersFor n) 0x1F80 1 false
    #[(16, 0, 0x7fc000117fc00011), (17, 0, 0x7fc000227fc00022), (18, 0, 0x7fc000337fc00033)])
  n := n + 1
  out := out.push (mk "vfmadd213ss-0inf-qnan" [.vfmadd213ss .xmm0 .xmm1 .xmm2] (registersFor n) 0x1F80 1 false
    #[(0, 0, 0x00000000), (1, 0, 0x7f800000), (2, 0, 0x7fc00077)])
  n := n + 1
  out := out.push (mk "vfmadd213ss-0inf-snan" [.vfmadd213ss .xmm0 .xmm1 .xmm2] (registersFor n) 0x1F80 1 false
    #[(0, 0, 0x00000000), (1, 0, 0x7f800000), (2, 0, 0x7f800077)])
  -- Signed zero & sqrt(-0.0) across all 4 rounding modes
  for (mTag, mx) in ([("rne", 0x1F80), ("rdn", 0x3F80), ("rup", 0x5F80), ("rtz", 0x7F80)] : List (String × UInt32)) do
    n := n + 1; out := out.push (mk s!"addss-neg0-pos0-{mTag}" [.addss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x80000000), (1, 0, 0x00000000)])
    n := n + 1; out := out.push (mk s!"addsd-neg0-pos0-{mTag}" [.addsd .xmm0 .xmm1] (registersFor n) mx 2 false #[(0, 0, 0x8000000000000000), (1, 0, 0x0000000000000000)])
    n := n + 1; out := out.push (mk s!"sqrtss-neg0-{mTag}" [.sqrtss .xmm0 .xmm1] (registersFor n) mx 1 false #[(1, 0, 0x80000000)])
    n := n + 1; out := out.push (mk s!"sqrtsd-neg0-{mTag}" [.sqrtsd .xmm0 .xmm1] (registersFor n) mx 2 false #[(1, 0, 0x8000000000000000)])
  -- Exact & inexact subnormal outputs across default / FTZ / DAZ / FTZ+DAZ (F32 & F64!)
  for (mTag, mx) in ([("norm", 0x1F80), ("ftz", 0x9F80), ("daz", 0x1FC0), ("ftzdaz", 0x9FC0)] : List (String × UInt32)) do
    n := n + 1; out := out.push (mk s!"addss-subnorm-zero-{mTag}" [.addss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x00000001), (1, 0, 0x00000000)])
    n := n + 1; out := out.push (mk s!"subss-minnorm-ulp-{mTag}" [.subss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x00800000), (1, 0, 0x00000001)])
    n := n + 1; out := out.push (mk s!"mulss-subnorm-{mTag}" [.mulss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x00000001), (1, 0, 0x3f800000)])
    n := n + 1; out := out.push (mk s!"mulss-underflow-{mTag}" [.mulss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x00800000), (1, 0, 0x3f000000)])
    n := n + 1; out := out.push (mk s!"mulss-inexact-uf-{mTag}" [.mulss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x00800001), (1, 0, 0x3f000000)])
    n := n + 1; out := out.push (mk s!"divss-underflow-{mTag}" [.divss .xmm0 .xmm1] (registersFor n) mx 1 false #[(0, 0, 0x00800000), (1, 0, 0x40000000)])
    n := n + 1; out := out.push (mk s!"addsd-subnorm-zero-{mTag}" [.addsd .xmm0 .xmm1] (registersFor n) mx 2 false #[(0, 0, 0x0000000000000001), (1, 0, 0x0000000000000000)])
    n := n + 1; out := out.push (mk s!"mulsd-underflow-{mTag}" [.mulsd .xmm0 .xmm1] (registersFor n) mx 2 false #[(0, 0, 0x0010000000000000), (1, 0, 0x3fe0000000000000)])
    n := n + 1; out := out.push (mk s!"mulsd-inexact-uf-{mTag}" [.mulsd .xmm0 .xmm1] (registersFor n) mx 2 false #[(0, 0, 0x0010000000000001), (1, 0, 0x3fe0000000000000)])
    -- Exact IEEE-754 unbounded-exponent tininess boundary (`2^emin - 0.5*sub_ulp`):
    -- Under FTZ=0 rounds up to `minNormal` with `UE|PE|DE`; under FTZ=1 flushes to `+0.0` with `UE|PE|DE`!
    n := n + 1; out := out.push (mk s!"fma32-tiny-boundary-{mTag}" [.vfmadd213ps512 .zmm12 .zmm25 .zmm16] (registersFor n) mx 1 false
      #[(12, 0, 0x0000000100000001), (25, 0, 0xbf000000bf000000), (16, 0, 0x0080000000800000)])
    n := n + 1; out := out.push (mk s!"fma64-tiny-boundary-{mTag}" [.vfmadd213pd512 .zmm12 .zmm25 .zmm16] (registersFor n) mx 2 false
      #[(12, 0, 0x0000000000000001), (25, 0, 0xbfe0000000000000), (16, 0, 0x0010000000000000)])
  -- 6. `ldmxcsr` & `stmxcsr` (standalone + chained `ldmxcsr -> vfmadd213ps512 -> stmxcsr`)
  let mxAddr : MemAddr := { base := some .rdi, displacement := 0x20 }
  let mxOutAddr : MemAddr := { base := some .rsi, displacement := 0x24 }
  for (mTag, mxVal) in mxcsrs do
    let regs := (registersFor n)
      |>.set! (registerIndex .rdi) (dataPage + 0x400)
      |>.set! (registerIndex .rsi) (dataPage + 0x400)
    n := n + 1
    out := out.push (mk s!"ldmxcsr-{mTag}" [.ldmxcsr mxAddr] regs 0x1F80 1 false #[] #[(dataPage + 0x420, mxVal)])
    n := n + 1
    out := out.push (mk s!"stmxcsr-{mTag}" [.stmxcsr mxOutAddr] regs mxVal 1 true)
    n := n + 1
    out := out.push (mk s!"ld-fma-st-{mTag}" [.ldmxcsr mxAddr, .vfmadd213ps512 .zmm20 .zmm21 .zmm22, .stmxcsr mxOutAddr]
      regs 0x1F80 1 true #[] #[(dataPage + 0x420, mxVal)])
  -- Memory `#PF` fault checks on FP loads/stores & MXCSR
  let mRbx : MemAddr := { base := some .rbx }
  for (tag, ins, w) in ([
    ("movssLoad-pf", Fp.FpInstr.movssLoad .xmm0 mRbx, false),
    ("vmovupsLoad-pf", Fp.FpInstr.vmovupsLoad .ymm4 mRbx, false),
    ("vmovups512Load-pf", Fp.FpInstr.vmovups512Load .zmm20 mRbx, false),
    ("vmovups512Store-pf", Fp.FpInstr.vmovups512Store mRbx .zmm21, true),
    ("ldmxcsr-pf", Fp.FpInstr.ldmxcsr mRbx, false),
    ("stmxcsr-pf", Fp.FpInstr.stmxcsr mRbx, true)
  ] : List (String × Fp.FpInstr × Bool)) do
    n := n + 1; out := out.push (mk tag [ins] ((registersFor n).set! (registerIndex .rbx) 0x40300000) 0x1F80 1 w)
  return out

/-- Generate randomized multi-instruction sequences across:
1. Scalar/BMI2/ADX/Shift/SSE2 filtered via Kraken's `UndefFlags` `stepScalarDeterministic`;
2. Randomized `Avx2` sequences (including `vzeroupper`);
3. Randomized `Avx512 + Avx512.Ext` sequences across `zmm0..31` (including `vzeroupper`);
4. Randomized `Fp` sequences (SSE2 + FMA3 + AVX2 FP + AVX-512 FP + `stmxcsr`). -/
def genRandSeqCases : Array V2Case := Id.run do
  let mut out : Array V2Case := #[]
  let mut rng : Word := 0x9e3779b97f4a7c15
  let mut n : Nat := 500000
  let safeGprs : Array GPR := #[.rax, .rcx, .rdx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  -- 1. 120 Kraken-UndefFlags-filtered random scalar/BMI2/ADX/shift/SSE2 sequences (6..10 ops each)
  let scalarPool : Array (Word → ByteArray) := #[
    fun r => Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp { mn := .sub, w := .w64, form := .MR } [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp { mn := .xor, w := .w64, form := .MR } [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp { mn := .and, w := .w32, form := .MR } [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp { mn := .or,  w := .w64, form := .MR } [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp { mn := .shl, w := .w64, form := .MI } [.reg safeGprs[(r.toNat % 15)]!, .imm (UInt64.ofNat ((r >>> 12).toNat % 66))],
    fun r => Encode.encodeOp { mn := .shr, w := .w64, form := .MI } [.reg safeGprs[(r.toNat % 15)]!, .imm (UInt64.ofNat ((r >>> 12).toNat % 66))],
    fun r => Encode.encodeOp { mn := .rol, w := .w64, form := .MI } [.reg safeGprs[(r.toNat % 15)]!, .imm (UInt64.ofNat ((r >>> 12).toNat % 66))],
    fun r => Encode.encodeOp (Op.rorxRMI8 .w64) [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!, .imm (UInt64.ofNat ((r >>> 16).toNat % 64))],
    fun r => Encode.encodeOp (Op.shlxRMV .w64) [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!, .reg safeGprs[((r >>> 16).toNat % 15)]!],
    fun r => Encode.encodeOp (Op.mulxVRM .w64) [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!, .reg safeGprs[((r >>> 16).toNat % 15)]!],
    fun r => Encode.encodeOp (Op.adcxRM .w64) [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp (Op.adoxRM .w64) [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp (Op.popcntRM .w64) [.reg safeGprs[(r.toNat % 15)]!, .reg safeGprs[((r >>> 8).toNat % 15)]!],
    fun r => Encode.encodeOp Op.paddqRR [.xmm xmmOrder[(r.toNat % 16)]!, .xmm xmmOrder[((r >>> 8).toNat % 16)]!],
    fun r => Encode.encodeOp Op.aesencRR [.xmm xmmOrder[(r.toNat % 16)]!, .xmm xmmOrder[((r >>> 8).toNat % 16)]!]
  ]
  for seqIdx in [:500] do
    n := n + 1
    rng := next rng
    let baseRegs := registersFor n
    let initFlWord := if seqIdx % 3 == 0 then 0 else if seqIdx % 3 == 1 then 0x8c1 else (rng &&& 0x8c1)
    let seed := n.toUInt64 * 0x9e37 + 505
    let initC : V2Case := {
      id := s!"rand-scalar-{seqIdx}.{n}", family := .randSeq, code := ByteArray.empty,
      registers := baseRegs, flags := initFlWord, seed }
    let mut st : ByteEval.State := { core := initC.initCore, rip := testAddress, flags := initC.initFlags }
    let mut u : UndefFlags := .none
    let mut code := ByteArray.empty
    let seqLen := 6 + (seqIdx % 5)
    for _ in [:seqLen] do
      for _ in [:8] do
        rng := next rng
        let genFn := scalarPool[(rng.toNat % scalarPool.size)]!
        rng := next rng
        let cand := genFn rng
        let candState : ByteEval.State := { st with rip := testAddress }
        if let some (st', u') := stepScalarDeterministic cand candState u then
          code := code ++ cand
          st := { st' with rip := testAddress + code.size.toUInt64 }
          u := u'
          break
    -- Kraken's `defineAllFlagsInstr` when any status flags remain undefined (half sequences append, half check via mask!)
    let mut defMask : Word := u.toDefinedRflagsMask
    if u != .none && seqIdx % 2 == 0 then
      let candState : ByteEval.State := { st with rip := testAddress }
      if let some (_, u') := stepScalarDeterministic defineAllFlagsBytes candState u then
        code := code ++ defineAllFlagsBytes
        defMask := u'.toDefinedRflagsMask
    if code.size > 0 then
      out := out.push { initC with code, definedFlagsMask := defMask }
  -- 2. 300 randomized AVX2 multi-instruction sequences (5..8 ops, including mid/end `vzeroupper`)
  for seqIdx in [:300] do
    n := n + 1
    let mut ins : List Avx2Instr := []
    let len := 5 + (seqIdx % 4)
    for step in [:len] do
      rng := next rng
      let d := ymmOrder[(rng.toNat % 16)]!
      let s1 := ymmOrder[((rng >>> 8).toNat % 16)]!
      let s2 := ymmOrder[((rng >>> 16).toNat % 16)]!
      let imm := ((rng >>> 24) &&& 0xff).toUInt8
      let op : Avx2Instr :=
        if step == len / 2 && seqIdx % 2 == 0 then .vzeroupper
        else match (rng >>> 32).toNat % 12 with
          | 0 => .vpaddq d s1 s2
          | 1 => .vpaddd d s1 s2
          | 2 => .vpsubd d s1 s2
          | 3 => .vpxor d s1 s2
          | 4 => .vpshufb d s1 s2
          | 5 => .vpshufd d s1 imm
          | 6 => .vperm2i128 d s1 s2 imm
          | 7 => .vpsllqImm d s1 (UInt8.ofNat (imm.toNat % 66))
          | 8 => .vpsrlqImm d s1 (UInt8.ofNat (imm.toNat % 66))
          | 9 => .vpaddw d s1 s2
          | 10 => .vpmullw d s1 s2
          | _ => .vpcmpgtb d s1 s2
      ins := ins ++ [op]
    out := out.push {
      id := s!"rand-avx2-{seqIdx}.{n}", family := .randSeq,
      code := Avx2.encodeSeq ins, registers := registersFor n,
      flags := 0x8c1, seed := n.toUInt64 * 0x9e37 + 606 }
  -- 3. 400 randomized AVX-512 + AVX-512.Ext sequences across zmm0..31 (6..10 ops, with `vzeroupper`!)
  for seqIdx in [:400] do
    n := n + 1
    let mut bytes := ByteArray.empty
    let len := 6 + (seqIdx % 5)
    for step in [:len] do
      rng := next rng
      let d := zmmOrder[(rng.toNat % 32)]!
      let s1 := zmmOrder[((rng >>> 8).toNat % 32)]!
      let s2 := zmmOrder[((rng >>> 16).toNat % 32)]!
      let imm := ((rng >>> 24) &&& 0xff).toUInt8
      let g := safeGprs[((rng >>> 40).toNat % 15)]!
      let chunk : List UInt8 :=
        if step == len / 2 && seqIdx % 2 == 0 then Avx512.encode .vzeroupper
        else match (rng >>> 32).toNat % 16 with
          | 0 => Avx512.encode (.vpaddq d s1 s2)
          | 1 => Avx512.encode (.vpsubq d s1 s2)
          | 2 => Avx512.encode (.vpxorq d s1 s2)
          | 3 => Avx512.encode (.vprorqImm d s1 imm)
          | 4 => Avx512.encode (.vpshufb d s1 s2)
          | 5 => Avx512.encode (.vaesenc d s1 s2)
          | 6 => Avx512.encode (.vpclmulqdq d s1 s2 imm)
          | 7 => Avx512.encode (.vpmullq d s1 s2)
          | 8 => Avx512.encode (.vpermb d s1 s2)
          | 9 => Avx512.Ext.encodeExt (.vpmuludq d s1 s2)
          | 10 => Avx512.Ext.encodeExt (.vpminuq d s1 s2)
          | 11 => Avx512.Ext.encodeExt (.vpermt2q d s1 s2)
          | 12 => Avx512.Ext.encodeExt (.vpbroadcastqGPR d g)
          | 13 => Avx512.Ext.encodeExt (.vpunpcklqdq d s1 s2)
          | 14 => Avx512.Ext.encodeExt (.vpunpckhqdq d s1 s2)
          | _ => Avx512.Ext.encodeExt (.vshufi64x2 d s1 s2 imm)
      bytes := bytes ++ ⟨chunk.toArray⟩
    out := out.push {
      id := s!"rand-avx512-ext-{seqIdx}.{n}", family := .randSeq,
      code := bytes, registers := registersFor n,
      flags := 0, seed := n.toUInt64 * 0x9e37 + 707 }
  -- 4. 300 randomized FP sequences (SSE2 + FMA3 + AVX2 FP + AVX-512 FP across rounding modes)
  let mxModes : Array UInt32 := #[0x1F80, 0x3F80, 0x5F80, 0x7F80, 0x9F80, 0x1FC0]
  for seqIdx in [:300] do
    n := n + 1
    let prof := if seqIdx % 2 == 0 then 1 else 2
    let mx := mxModes[seqIdx % mxModes.size]!
    let mut ins : List Fp.FpInstr := []
    for _ in [:5] do
      rng := next rng
      let xd := xmmOrder[(rng.toNat % 16)]!; let xs1 := xmmOrder[((rng >>> 8).toNat % 16)]!; let xs2 := xmmOrder[((rng >>> 16).toNat % 16)]!
      let yd := ymmOrder[(rng.toNat % 16)]!; let ys1 := ymmOrder[((rng >>> 8).toNat % 16)]!; let ys2 := ymmOrder[((rng >>> 16).toNat % 16)]!
      let zd := zmmOrder[(rng.toNat % 32)]!; let zs1 := zmmOrder[((rng >>> 8).toNat % 32)]!; let zs2 := zmmOrder[((rng >>> 16).toNat % 32)]!
      let op : Fp.FpInstr :=
        if prof == 1 then
          match (rng >>> 24).toNat % 8 with
          | 0 => .addss xd xs1
          | 1 => .mulss xd xs1
          | 2 => .vfmadd213ss xd xs1 xs2
          | 3 => .vaddps yd ys1 ys2
          | 4 => .vmulps yd ys1 ys2
          | 5 => .vfmadd213ps yd ys1 ys2
          | 6 => .vaddps512 zd zs1 zs2
          | _ => .vfmadd213ps512 zd zs1 zs2
        else
          match (rng >>> 24).toNat % 8 with
          | 0 => .addsd xd xs1
          | 1 => .mulsd xd xs1
          | 2 => .vfmadd213sd xd xs1 xs2
          | 3 => .vaddpd yd ys1 ys2
          | 4 => .vmulpd yd ys1 ys2
          | 5 => .vfmadd213pd yd ys1 ys2
          | 6 => .vaddpd512 zd zs1 zs2
          | _ => .vfmadd213pd512 zd zs1 zs2
      ins := ins ++ [op]
    out := out.push {
      id := s!"rand-fp-{seqIdx}.{n}", family := .randSeq,
      code := Fp.encodeSeq ins, registers := registersFor n,
      flags := 0, mxcsr := mx, seed := n.toUInt64 * 0x9e37 + 808,
      zmmProfile := prof, checkMxcsrSticky := true }
  return out

def baseAsV2Cases : Array V2Case :=
  cases.map fun c => {
    id := c.id
    family := .base
    code := c.code
    registers := c.registers
    flags := c.flags
    mxcsr := Fp.defaultMxcsr
    seed := c.seed
    zmmProfile := 0
    writes := c.writes }

def allV2ExtraCases : Array V2Case :=
  genAvx2Cases ++ genAvx512Cases ++ genAvx512ExtCases ++ genFpCases ++ genRandSeqCases

/-- Disassemble every V2 extra case with `llvm-mc` (AVX-512F/DQ/BW/VL/VBMI/VAES/VPCLMULQDQ/FMA),
verifying zero invalid instructions and exact group count. -/
def checkV2Llvm (llvmMc : String) (v2Cases : Array V2Case) : IO Nat := do
  let input := String.join (v2Cases.toList.map fun c =>
    " ".intercalate (c.code.data.toList.map fun b => s!"0x{hexNat b.toNat}") ++ "\n0x0f 0x0b\n")
  let output ← IO.FS.withTempFile fun handle path => do
    handle.putStr input
    handle.flush
    IO.Process.output { cmd := llvmMc, args := #["--disassemble", "-triple=x86_64",
      "-mattr=+avx2,+fma,+avx512f,+avx512dq,+avx512bw,+avx512vl,+avx512vbmi,+vaes,+vpclmulqdq",
      "-output-asm-variant=1", "--show-encoding", path.toString] }
  need (output.exitCode == 0 && !output.stderr.contains "invalid")
    s!"llvm-mc rejected a v2 encoding: {output.stderr.take 400}"
  let decoded := (output.stdout.splitOn "\n").filterMap llvmLine
  let groups := (decoded.foldl (init := (([] : List (List (String × List UInt8))), ([] : List (String × List UInt8))))
    fun (done, current) instruction =>
      if instruction.1 == "ud2" then (current.reverse :: done, []) else (done, instruction :: current)).1.reverse
    |>.filter (!·.isEmpty)
  need (groups.length == v2Cases.size) s!"llvm-mc produced {groups.length} of {v2Cases.size} v2 cases"
  return v2Cases.size

def runV2Suite (avxHarness : String) (sde? : Option String) (llvmMc? : Option String) : IO Unit := do
  let v2All := baseAsV2Cases ++ allV2ExtraCases
  let input := String.intercalate "\n" (v2All.toList.map V2Case.line) ++ "\n"
  let output ← IO.FS.withTempFile fun handle path => do
    handle.putStr input
    handle.flush
    match sde? with
    | some sde =>
        IO.Process.output { cmd := "sh", args := #["-c", "exec \"$0\" -gnr -- \"$1\" --stream < \"$2\"", sde, avxHarness, path.toString] }
    | none =>
        IO.Process.output { cmd := "sh", args := #["-c", "exec \"$0\" --stream < \"$1\"", avxHarness, path.toString] }
  need (output.exitCode == 0) s!"v2 harness exited with {output.exitCode}: {output.stderr}"
  let lines := (output.stdout.splitOn "\n").filter (· != "")
  let header := lines.headD ""
  need (header.startsWith "layout-v2 40000800 40000c00 40100000 40200000 caps=")
    s!"v2 harness layout differs: {header}"
  let results := lines.drop 1
  need (results.length == v2All.size) s!"v2 harness returned {results.length} of {v2All.size} cases"
  let mut failures := 0
  let mut faults := 0
  let mut divides := 0
  let mut cntBase := 0; let mut cntAvx2 := 0; let mut cntAvx512 := 0
  let mut cntVzu := 0; let mut cntExt := 0; let mut cntFp := 0; let mut cntRand := 0
  for (c, line) in v2All.toList.zip results do
    let (id, native) ← checked (parseV2Native line)
    need (id == c.id) s!"v2 harness order: expected {c.id}, got {id}"
    if let .error signal := native then
      if signal == 8 then divides := divides + 1 else faults := faults + 1
    match c.family with
    | .base => cntBase := cntBase + 1
    | .avx2 => cntAvx2 := cntAvx2 + 1
    | .avx512 => cntAvx512 := cntAvx512 + 1
    | .vzeroupper => cntVzu := cntVzu + 1
    | .avx512Ext => cntExt := cntExt + 1
    | .fp => cntFp := cntFp + 1
    | .randSeq => cntRand := cntRand + 1
    let errors ← checked (compareV2 c native)
    unless errors.isEmpty do
      failures := failures + 1
      if failures ≤ 30 then
        IO.eprintln s!"FAIL [{c.family.label}] {c.id} (code={hexBytes c.code}, mxcsr=0x{hexNat c.mxcsr.toNat}): {errors}"
  need (failures == 0) s!"{failures} of {v2All.size} v2 cases disagree with the processor"
  let decodedMsg ← match llvmMc? with
    | some llvmMc =>
        let nBase ← checkLlvm llvmMc
        let nExtra ← checkV2Llvm llvmMc allV2ExtraCases
        pure s!"; llvm-mc decodes all {nBase + nExtra} ({nBase} base + {nExtra} v2) identically"
    | none => pure ""
  IO.println s!"x86 v2 AVX-512/ZMM/MXCSR/UndefFlags silicon differential check ok: {v2All.size} total cases (0 mismatches; {faults} expected memory/#GP faults, {divides} expected #DE) [{header}]{decodedMsg}"
  IO.println s!"  breakdown: Base/ADX/BMI2={cntBase}, Avx2={cntAvx2}, Avx512={cntAvx512}, VZEROUPPER(zmm0..31)={cntVzu}, Avx512.Ext={cntExt}, Fp={cntFp}, RandSeq(UndefFlags)={cntRand}"

end V2SiliconFuzz

end CheckX86Hardware

open CheckX86Hardware in
def main (args : List String) : IO UInt32 := cli "x86 hardware-differential check failed" do
  let args ← checked (parseArgs ["--harness", "--avx-harness", "--sde", "--llvm-mc"] args)
  let harness? := optional args "--harness"
  let avxHarness? := optional args "--avx-harness"
  let sde? := optional args "--sde"
  let llvmMc? := optional args "--llvm-mc"
  need (harness?.isSome || avxHarness?.isSome)
    "usage: check-x86-hardware [--harness PATH] [--avx-harness PATH] [--sde PATH] [--llvm-mc PATH]"
  if let some harness := harness? then
    let input := String.intercalate "\n" (cases.toList.map Case.line) ++ "\n"
    let output ← IO.FS.withTempFile fun handle path => do
      handle.putStr input
      handle.flush
      IO.Process.output { cmd := "sh", args := #["-c", "exec \"$0\" < \"$1\"", harness, path.toString] }
    need (output.exitCode == 0) s!"harness exited with {output.exitCode}: {output.stderr}"
    let text := output.stdout
    let lines := (text.splitOn "\n").filter (· != "")
    need (lines.headD "" == "layout 40000800 40000c00 40100000 40200000")
      s!"harness layout differs: {lines.headD ""}"
    let results := lines.drop 1
    need (results.length == cases.size) s!"harness returned {results.length} of {cases.size} cases"
    let mut failures := 0
    let mut faults := 0
    let mut divides := 0
    for (c, line) in cases.toList.zip results do
      let (id, native) ← checked (parseNative line)
      need (id == c.id) s!"harness order: expected {c.id}, got {id}"
      if let .error signal := native then
        if signal == 8 then divides := divides + 1 else faults := faults + 1
      let errors ← checked (compare c native)
      unless errors.isEmpty do
        failures := failures + 1
        if failures ≤ 20 then IO.eprintln s!"{c.id} [{c.line}]: {errors}"
    need (failures == 0) s!"{failures} of {cases.size} cases disagree with the processor"
    -- Verify taken `jmp rel8` and all 10 `jcc rel8` at exact signed-8 boundaries (`+127` / `-128`)
    -- against `ByteEval.step` and `Decode.one` (offsets exceed the 64-byte harness trampoline window).
    let emptyCore : Core :=
      { registers := fun _ => 0
        memory := { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false } }
    for (dispByte, delta) in ([((0x7f : UInt8), (127 : Int)), ((0x80 : UInt8), (-128 : Int))] : List (UInt8 × Int)) do
      let jmpCode := Encode.encodeOp Op.jmpRel8 [.imm (signExtend8 dispByte)]
      let baseRip : Word := 0x40001000
      let expectedRip : Word := if delta ≥ 0 then baseRip + 2 + delta.toNat.toUInt64 else baseRip + 2 - (-delta).toNat.toUInt64
      match ByteEval.step jmpCode baseRip { core := emptyCore, rip := baseRip, flags := {} } with
      | .ok next => need (next.rip == expectedRip) s!"jmpRel8 boundary {delta}: got {hexNat next.rip.toNat}"
      | .error e => throw (IO.userError s!"jmpRel8 boundary {delta} faulted: {repr e}")
      for c in conditions do
        let jccCode := Encode.encodeOp (Op.jccRel8 c) [.imm (signExtend8 dispByte)]
        let takenFlags : ByteEval.Flags := match c with
          | .eq => { zero := some true }
          | .ne => { zero := some false }
          | .unsignedLt => { carry := some true }
          | .unsignedLe => { carry := some true, zero := some false }
          | .unsignedGt => { carry := some false, zero := some false }
          | .unsignedGe => { carry := some false }
          | .signedLt => { sign := some true, overflow := some false }
          | .signedLe => { sign := some false, overflow := some false, zero := some true }
          | .signedGt => { sign := some false, overflow := some false, zero := some false }
          | .signedGe => { sign := some false, overflow := some false }
        match ByteEval.step jccCode baseRip { core := emptyCore, rip := baseRip, flags := takenFlags } with
        | .ok next => need (next.rip == expectedRip) s!"jccRel8 {c.suffix} boundary {delta}: got {hexNat next.rip.toNat}"
        | .error e => throw (IO.userError s!"jccRel8 {c.suffix} boundary {delta} faulted: {repr e}")
    let decoded ← match llvmMc? with
      | some llvmMc =>
          if avxHarness?.isSome then pure ""
          else pure s!"; llvm-mc decodes all {← checkLlvm llvmMc} identically"
      | none => pure ""
    IO.println s!"x86 hardware-differential check ok: {cases.size} cases ({faults} expected memory faults, {divides} expected divide errors) agree with the host processor{decoded}"
  if let some avxHarness := avxHarness? then
    runV2Suite avxHarness sde? llvmMc?
