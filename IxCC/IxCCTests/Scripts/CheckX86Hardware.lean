import IxCC.Tools.Check
import IxCC.X86.ByteEval
import IxCC.X86.Encode
import IxCC.X86.Compact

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

end CheckX86Hardware

open CheckX86Hardware in
def main (args : List String) : IO UInt32 := cli "x86 hardware-differential check failed" do
  let args ← checked (parseArgs ["--harness", "--llvm-mc"] args)
  let some harness := optional args "--harness"
    | throw (IO.userError "usage: check-x86-hardware --harness PATH (a compiled hw_diff_harness)")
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
  let decoded ← match optional args "--llvm-mc" with
    | some llvmMc => pure s!"; llvm-mc decodes all {← checkLlvm llvmMc} identically"
    | none => pure ""
  IO.println s!"x86 hardware-differential check ok: {cases.size} cases ({faults} expected memory faults, {divides} expected divide errors) agree with the host processor{decoded}"
