import IxCC.Ring0

/-!
# Ring-0 Upper-Half Canonical Linux Layout, Fuel Metering & Strict Read+Write Confinement

Defines:
1. **Linux x86-64 Upper-Half Canonical Layout (`SipRegion`, `UpperCanonicalOk`,
   `checkUpperCanonical`)**:
   Enforces canonical upper-half kernel addresses `[0xFFFF800000000000, 2^64)`
   (high-16-bit sign extension `0xFFFF` and bit-47 sign bit `1`), zero `2^64`
   wraparound across `.text`, `.rodata`, stack (with guard slack), and SIP
   heap arena `D.mapped`, plus W^X disjointness of `.text` and `.rodata` from
   writable `D.mapped`.
2. **Decoded Per-Step Memory Footprint & Strict Read+Write Confinement
   (`StepRecord`, `RwConfined`, `MemAgreeOn`, `StateAgreeOn`)**:
   Records every read and write byte range of each executed instruction and
   constrains every memory read to `R.mapped ∪ R.inText ∪ R.inRodata` and every
   memory write strictly to `R.mapped`, while preserving `FramePreserved` and
   D20 (`isDirectControlOrData`).
3. **Certified Fuel-Metered Ring-0 Execution (`Ring0FuelOutcome`,
   `runFuelMetered`)**:
   Prologue (`.call`) and back-edge (`nextRip ≤ rip` within `.text`) fuel
   metering over `X86.ByteEval.step` with deterministic five-way outcomes
   (`.ok | .fuel | .heap | .stack | .cancelled`) and pure structural recursion
   over an exact step bound.
4. **Upper-Half Ring-0 SIP Admission (`UpperHalfSip`, `UpperHalfSip.verifyProgram`)**:
   Pairs `Ring0Sip` certificate replay (`verifyProgramWithTextSize?`) with
   `checkUpperCanonical` in a single pass.
-/

set_option autoImplicit false

namespace IxCC.Ring0

open IxCC.X86 (Word GPR Width Memory Core Registers Op Mnemonic Arg Slot Implicit Access)

/-! ## 1. Linux x86-64 Upper-Half Canonical Bounds & `SipRegion` -/

/-- Lower bound of the Linux x86-64 canonical upper half (`2^64 - 2^47`). -/
def upperHalfBaseNat : Nat := 0xFFFF800000000000

/-- Lower bound of the Linux x86-64 canonical upper half as a 64-bit word. -/
def upperHalfBase : Word := 0xFFFF800000000000

/-- Architectural 64-bit virtual address space modulus (`2^64`). -/
def wordModulus : Nat := 2 ^ 64

/-- Whether a 64-bit virtual address lies in the canonical x86-64 upper half
`[0xFFFF800000000000, 2^64)` (bits 47..63 all `1`). -/
def isUpperCanonical (a : Word) : Bool :=
  decide (upperHalfBaseNat ≤ a.toNat)

/-- A contiguous byte interval `[start, start + len)` lies entirely within the
canonical upper half `[0xFFFF800000000000, 2^64)` with zero `2^64` wraparound. -/
def UpperRangeOk (start : Word) (len : Nat) : Prop :=
  upperHalfBaseNat ≤ start.toNat ∧ start.toNat + len ≤ wordModulus

/-- Executable checker for `UpperRangeOk`. -/
def checkUpperRange (start : Word) (len : Nat) : Bool :=
  decide (upperHalfBaseNat ≤ start.toNat) && decide (start.toNat + len ≤ wordModulus)

/-- Disjointness of two non-wrapping half-open byte intervals `[a, a + la)` and
`[b, b + lb)`. -/
def RangeDisjoint (a la b lb : Nat) : Prop :=
  a + la ≤ b ∨ b + lb ≤ a

/-- Executable checker for `RangeDisjoint`. -/
def checkRangeDisjoint (a la b lb : Nat) : Bool :=
  decide (a + la ≤ b) || decide (b + lb ≤ a)

/-- A Ring-0 SIP virtual address layout in the Linux x86-64 upper half, pairing
its `X86.Driver` (`.text` base, heap `region`, `size`, stack `sp`, `budget`,
`ret`) with `.text` byte size and read-only `.rodata` segment. -/
structure SipRegion where
  driver     : X86.Driver
  textSize   : Nat
  rodataBase : Word
  rodataSize : Nat

namespace SipRegion

variable (R : SipRegion)

/-- Lowest byte offset of the SIP call stack `[sp - 56 - budget, sp + 8)`. -/
def stackLowNat : Nat :=
  R.driver.sp.toNat - 56 - R.driver.budget.toNat

/-- Byte length of the SIP call stack (`budget + 64`). -/
def stackLenNat : Nat :=
  R.driver.budget.toNat + 64

/-- Loaded `.text` bytes `[base, base + textSize)`. -/
def inText (a : Word) : Bool :=
  R.driver.inText R.textSize a

/-- Loaded `.rodata` bytes `[rodataBase, rodataBase + rodataSize)`. -/
def inRodata (a : Word) : Bool :=
  decide (R.rodataBase.toNat ≤ a.toNat) && decide (a.toNat < R.rodataBase.toNat + R.rodataSize)

/-- SIP heap region bytes `[region, region + size)`. -/
def inRegion (a : Word) : Bool :=
  R.driver.inRegion a

/-- SIP call stack bytes `[sp - 56 - budget, sp + 8)`. -/
def inStack (a : Word) : Bool :=
  R.driver.inStack a

/-- Writable SIP arena (`inRegion || inStack`), matching `X86.Driver.mapped`. -/
def mapped (a : Word) : Bool :=
  R.driver.mapped a

/-- Strict readable set for an upper-half Ring-0 SIP: `mapped ∪ text ∪ rodata`. -/
def allowedRead (a : Word) : Bool :=
  R.mapped a || R.inText a || R.inRodata a

/-- Strict writable set for an upper-half Ring-0 SIP (`mapped` only; W^X excludes
`.text` and `.rodata`). -/
def allowedWrite (a : Word) : Bool :=
  R.mapped a

/-- Unmapped stack guard zone `[stackLow - 2^20 - 64, stackLow)` directly below
the SIP call stack. Memory faults landing in this guard zone classify as `.stack`. -/
def isStackGuardAddr (a : Word) : Bool :=
  decide (R.stackLowNat - 2 ^ 20 - 64 ≤ a.toNat) && decide (a.toNat < R.stackLowNat)

/-- Call memory for an upper-half Ring-0 SIP: `allowedRead` permits reading
`mapped ∪ text ∪ rodata`, `allowedWrite` restricts writes strictly to `mapped`,
and the return address `driver.ret` is placed in `[sp, sp + 8)`. -/
def mem (bytes : Word → UInt8) : Memory :=
  (⟨bytes, R.allowedRead, R.allowedWrite⟩ : Memory).write .w64 R.driver.sp R.driver.ret

/-- Initial architectural core for an upper-half Ring-0 SIP call. -/
def core (args : List Word) (bytes : Word → UInt8) : Core :=
  { registers := R.driver.regs args
    memory := R.mem bytes
    xmms := R.driver.otherXmm
    zmms := R.driver.otherZmm }

/-- Initial `ByteEval.State` for an upper-half Ring-0 SIP call at `entry`. -/
def initState (entry : Word) (args : List Word) (bytes : Word → UInt8) : X86.ByteEval.State :=
  { core := R.core args bytes
    rip := entry
    flags := R.driver.flags }

end SipRegion

/-- **Upper-Half Canonical Linux Kernel Layout Contract (`UpperCanonicalOk`)**:
1. Alignment & minimum sizes (`region % 8 = 0`, `size ≥ 4096`, `sp % 16 = 8`,
   `budget ≥ 64`, stack guard slack `2^20 + 64` completely inside the upper half).
2. Canonical upper-half bounds `[0xFFFF800000000000, 2^64)` with zero `2^64`
   wraparound for `.text`, `.rodata`, `region`, `stack`, and `ret`.
3. Return address `ret` lies outside `.text`.
4. Pairwise W^X and arena separation: `stack` apart from `region`, and both
   `.text` and `.rodata` pairwise disjoint from `region`, `stack`, and each other. -/
structure UpperCanonicalOk (R : SipRegion) : Prop where
  aligned              : R.driver.region.toNat % 8 = 0
  minSize              : 4096 ≤ R.driver.size.toNat
  spAlign              : R.driver.sp.toNat % 16 = 8
  budgetMin            : 64 ≤ R.driver.budget.toNat
  spLow                : upperHalfBaseNat + 2 ^ 20 + 64 + R.driver.budget.toNat + 56 ≤ R.driver.sp.toNat
  textUpper            : upperHalfBaseNat ≤ R.driver.base.toNat
  textNoWrap           : R.driver.base.toNat + R.textSize ≤ wordModulus
  rodataUpper          : upperHalfBaseNat ≤ R.rodataBase.toNat
  rodataNoWrap         : R.rodataBase.toNat + R.rodataSize ≤ wordModulus
  regionUpper          : upperHalfBaseNat ≤ R.driver.region.toNat
  regionNoWrap         : R.driver.region.toNat + R.driver.size.toNat ≤ wordModulus
  stackNoWrap          : R.driver.sp.toNat + 8 ≤ wordModulus
  retUpper             : upperHalfBaseNat ≤ R.driver.ret.toNat
  retOut               : R.textSize ≤ (R.driver.ret - R.driver.base).toNat
  stackApartRegion     : RangeDisjoint R.driver.region.toNat R.driver.size.toNat R.stackLowNat R.stackLenNat
  textDisjointRegion   : RangeDisjoint R.driver.base.toNat R.textSize R.driver.region.toNat R.driver.size.toNat
  textDisjointStack    : RangeDisjoint R.driver.base.toNat R.textSize R.stackLowNat R.stackLenNat
  rodataDisjointRegion : RangeDisjoint R.rodataBase.toNat R.rodataSize R.driver.region.toNat R.driver.size.toNat
  rodataDisjointStack  : RangeDisjoint R.rodataBase.toNat R.rodataSize R.stackLowNat R.stackLenNat
  textDisjointRodata   : RangeDisjoint R.driver.base.toNat R.textSize R.rodataBase.toNat R.rodataSize

/-- Executable checker for `UpperCanonicalOk`. -/
def checkUpperCanonical (R : SipRegion) : Bool :=
  decide (R.driver.region.toNat % 8 = 0) &&
  decide (4096 ≤ R.driver.size.toNat) &&
  decide (R.driver.sp.toNat % 16 = 8) &&
  decide (64 ≤ R.driver.budget.toNat) &&
  decide (upperHalfBaseNat + 2 ^ 20 + 64 + R.driver.budget.toNat + 56 ≤ R.driver.sp.toNat) &&
  checkUpperRange R.driver.base R.textSize &&
  checkUpperRange R.rodataBase R.rodataSize &&
  checkUpperRange R.driver.region R.driver.size.toNat &&
  decide (R.driver.sp.toNat + 8 ≤ wordModulus) &&
  isUpperCanonical R.driver.ret &&
  decide (R.textSize ≤ (R.driver.ret - R.driver.base).toNat) &&
  checkRangeDisjoint R.driver.region.toNat R.driver.size.toNat R.stackLowNat R.stackLenNat &&
  checkRangeDisjoint R.driver.base.toNat R.textSize R.driver.region.toNat R.driver.size.toNat &&
  checkRangeDisjoint R.driver.base.toNat R.textSize R.stackLowNat R.stackLenNat &&
  checkRangeDisjoint R.rodataBase.toNat R.rodataSize R.driver.region.toNat R.driver.size.toNat &&
  checkRangeDisjoint R.rodataBase.toNat R.rodataSize R.stackLowNat R.stackLenNat &&
  checkRangeDisjoint R.driver.base.toNat R.textSize R.rodataBase.toNat R.rodataSize

theorem checkUpperRange_iff (start : Word) (len : Nat) :
    checkUpperRange start len = true ↔ UpperRangeOk start len := by
  simp [checkUpperRange, UpperRangeOk]

theorem checkRangeDisjoint_iff (a la b lb : Nat) :
    checkRangeDisjoint a la b lb = true ↔ RangeDisjoint a la b lb := by
  simp [checkRangeDisjoint, RangeDisjoint]

/-- Soundness and completeness of `checkUpperCanonical` with respect to `UpperCanonicalOk`. -/
theorem checkUpperCanonical_iff (R : SipRegion) :
    checkUpperCanonical R = true ↔ UpperCanonicalOk R := by
  constructor
  · intro h
    simp only [checkUpperCanonical, checkUpperRange, checkRangeDisjoint, isUpperCanonical,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ⟨h6, h7⟩⟩, ⟨h8, h9⟩⟩,
      ⟨h10, h11⟩⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · intro h
    simp only [checkUpperCanonical, checkUpperRange, checkRangeDisjoint, isUpperCanonical,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.aligned, h.minSize⟩, h.spAlign⟩, h.budgetMin⟩, h.spLow⟩,
      ⟨h.textUpper, h.textNoWrap⟩⟩, ⟨h.rodataUpper, h.rodataNoWrap⟩⟩,
      ⟨h.regionUpper, h.regionNoWrap⟩⟩, h.stackNoWrap⟩, h.retUpper⟩, h.retOut⟩,
      h.stackApartRegion⟩, h.textDisjointRegion⟩, h.textDisjointStack⟩,
      h.rodataDisjointRegion⟩, h.rodataDisjointStack⟩, h.textDisjointRodata⟩

/-! ## 2. Per-Step Read/Write Footprint & Strict Confinement Predicates -/

/-- Direct-control and unprivileged predicate lifted to `X86.Decode.Operation`. -/
def decodedOpDirectUnprivileged : X86.Decode.Operation → Bool
  | .op o _ => o.isDirectControlOrData

/-- Memory reads of scalar instruction slots using `slot.width.bytes` (matching `X86.readSlots`). -/
def slotWidthReads (core : Core) : List Slot → List Arg → List Access
  | slot :: slots, arg :: args =>
      (match slot.role with
        | .read | .readWrite => arg.accessBytes core slot.width.bytes
        | .write | .address => []) ++ slotWidthReads core slots args
  | _, _ => []

/-- Memory writes of scalar instruction slots using `slot.width.bytes` (matching `X86.writeSlots`). -/
def slotWidthWrites (core : Core) : List Slot → List Arg → List Access
  | slot :: slots, arg :: args =>
      (match slot.role with
        | .write | .readWrite => arg.accessBytes core slot.width.bytes
        | .read | .address => []) ++ slotWidthWrites core slots args
  | _, _ => []

/-- Memory reads of vector instruction slots (`slot.vec ? 16 : slot.width.bytes`,
matching `X86.readVecSlots`). -/
def slotVecReads (core : Core) : List Slot → List Arg → List Access
  | slot :: slots, arg :: args =>
      (match slot.role with
        | .read | .readWrite => arg.accessBytes core (if slot.vec then 16 else slot.width.bytes)
        | .write | .address => []) ++ slotVecReads core slots args
  | _, _ => []

/-- Memory writes of vector instruction slots (`slot.vec ? 16 : slot.width.bytes`,
matching `X86.writeVecSlots`). -/
def slotVecWrites (core : Core) : List Slot → List Arg → List Access
  | slot :: slots, arg :: args =>
      (match slot.role with
        | .write | .readWrite => arg.accessBytes core (if slot.vec then 16 else slot.width.bytes)
        | .read | .address => []) ++ slotVecWrites core slots args
  | _, _ => []

/-- Exact data memory read footprint of one decoded instruction executed at `core`. -/
def decodedReads (decoded : X86.Decode.Decoded) (core : Core) : List Access :=
  match decoded.operation with
  | .op o args =>
    match o.mn, args with
    | .call, [.imm _] => []
    | .jmp, [.imm _] => []
    | .jcc _, [.imm _] => []
    | .ret, [] => [⟨core.readReg .rsp, 8⟩]
    | _, _ =>
      match (X86.desc o).vecSem with
      | some _ => slotVecReads core (X86.desc o).slots args
      | none => slotWidthReads core (X86.desc o).slots args ++ o.pops core

/-- Exact data memory write footprint of one decoded instruction executed at `core`. -/
def decodedWrites (decoded : X86.Decode.Decoded) (core : Core) : List Access :=
  match decoded.operation with
  | .op o args =>
    match o.mn, args with
    | .call, [.imm _] => [⟨core.readReg .rsp - 8, 8⟩]
    | .jmp, [.imm _] => []
    | .jcc _, [.imm _] => []
    | .ret, [] => []
    | _, _ =>
      match (X86.desc o).vecSem with
      | some _ => slotVecWrites core (X86.desc o).slots args
      | none => o.pushes core ++ slotWidthWrites core (X86.desc o).slots args

/-- Record of a single committed `X86.ByteEval.step` transition, capturing its
instruction pointer, decoded operation, exact read/write memory footprints, and
pre/post memories. -/
structure StepRecord where
  rip       : Word
  decoded   : X86.Decode.Decoded
  reads     : List Access
  writes    : List Access
  memBefore : Memory
  memAfter  : Memory

/-- Finite trace of committed Ring-0 byte-machine steps. -/
abbrev ExecTrace := List StepRecord

/-- Every byte touched by `acc` satisfies `pred`. -/
def accessWithin (pred : Word → Bool) (acc : Access) : Prop :=
  ∀ i < acc.bytes, pred (acc.address + UInt64.ofNat i) = true

/-- Strict single-step read+write confinement for `R : SipRegion`:
- Instruction fetch lies inside `R.inText` and is upper-half canonical.
- Decoded opcode is unprivileged and direct-control-or-data (D20).
- Every data memory read lies inside `R.allowedRead` (`R.mapped ∪ R.inText ∪ R.inRodata`).
- Every data memory write lies strictly inside `R.mapped`.
- Permissions match `(R.allowedRead, R.mapped)` and `FramePreserved` holds. -/
structure StepRwConfined (R : SipRegion) (rec : StepRecord) : Prop where
  ripInText       : R.inText rec.rip = true
  ripUpper        : isUpperCanonical rec.rip = true
  opSafe          : decodedOpDirectUnprivileged rec.decoded.operation = true
  readsConfined   : ∀ acc ∈ rec.reads, accessWithin R.allowedRead acc
  writesConfined  : ∀ acc ∈ rec.writes, accessWithin R.mapped acc
  frame           : FramePreserved rec.memBefore rec.memAfter
  permReadable    : rec.memBefore.readable = R.allowedRead
  permWritable    : rec.memBefore.writable = R.mapped

/-- Strict trace-level read AND write confinement across every step of `trace`. -/
def RwConfined (R : SipRegion) (trace : ExecTrace) : Prop :=
  ∀ rec ∈ trace, StepRwConfined R rec

/-- Two memories share identical permission maps and agree bit-for-bit on every
byte satisfying `pred`. -/
structure MemAgreeOn (pred : Word → Bool) (m₁ m₂ : Memory) : Prop where
  readable : m₁.readable = m₂.readable
  writable : m₁.writable = m₂.writable
  bytes_eq : ∀ addr, pred addr = true → m₁.bytes addr = m₂.bytes addr

/-- Two byte-machine states have identical architectural registers, XMMs, RIP,
flags, and memories agreeing on `pred`. -/
structure StateAgreeOn (pred : Word → Bool) (s₁ s₂ : X86.ByteEval.State) : Prop where
  rip   : s₁.rip = s₂.rip
  flags : s₁.flags = s₂.flags
  regs  : s₁.core.registers = s₂.core.registers
  xmms  : s₁.core.xmms = s₂.core.xmms
  mem   : MemAgreeOn pred s₁.core.memory s₂.core.memory

/-! ## 3. Certified Fuel-Metered Ring-0 Execution -/

/-- Five-way deterministic termination outcome for fuel-metered Ring-0 SIP execution. -/
inductive Ring0FuelOutcome where
  | ok
  | fuel
  | heap
  | stack
  | cancelled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Classify a `ByteEval.Fault` into `.stack` (fault in the unmapped stack guard
zone below `R.stackLowNat`) or `.heap` (out-of-region memory/decode/semantic fault). -/
def classifyFault (R : SipRegion) : X86.ByteEval.Fault → Ring0FuelOutcome
  | .memory mf => if R.isStackGuardAddr mf.address then .stack else .heap
  | _ => .heap

/-- Whether a decoded instruction is a direct `call rel32` (prologue fuel charge). -/
def isCallDecoded (decoded : X86.Decode.Decoded) : Bool :=
  match decoded.operation with
  | .op o [.imm _] => o.mn == .call
  | _ => false

/-- Whether a transition `rip → nextRip` is a fuel-metered prologue (`.call`)
or back-edge (`(nextRip - base).toNat ≤ (rip - base).toNat`). -/
def isMeteredEdge (base : Word) (decoded : X86.Decode.Decoded) (rip nextRip : Word) : Bool :=
  isCallDecoded decoded || decide ((nextRip - base).toNat ≤ (rip - base).toNat)

/-- Result of a certified fuel-metered Ring-0 SIP run. -/
structure Ring0FuelResult where
  outcome       : Ring0FuelOutcome
  fault         : Option X86.ByteEval.Fault
  final         : X86.ByteEval.State
  trace         : ExecTrace
  stepsExecuted : Nat
  meteredEdges  : Nat
  fuelRemaining : Nat

/-- Exact upper bound on total byte steps for a `.text` segment of `textSize`
bytes and a prologue/back-edge fuel budget of `fuelBudget`. -/
def maxFuelSteps (textSize fuelBudget : Nat) : Nat :=
  fuelBudget * (textSize + 1) + textSize + 1

/-- Structurally-recursive fuel-metered Ring-0 executor over `X86.ByteEval.step`.
Charges 1 fuel unit on every `.call` prologue and every control-flow back-edge
(`(next.rip - base).toNat ≤ (state.rip - base).toNat`), checks cooperative
cancellation (`cancelAt stepIdx`), and stops cleanly on `stop`, fuel exhaustion,
or fault. When initialized with `steps ≥ maxFuelSteps text.size fuel`, the
`steps = 0` fallback branch is mathematically unreachable. -/
def runFuelBound (text : ByteArray) (R : SipRegion) (stop : Word) (cancelAt : Nat → Bool) :
    Nat → Nat → Nat → X86.ByteEval.State → Ring0FuelResult
  | 0, fuel, stepIdx, state =>
      { outcome := .fuel
        fault := none
        final := state
        trace := []
        stepsExecuted := stepIdx
        meteredEdges := 0
        fuelRemaining := fuel }
  | steps + 1, fuel, stepIdx, state =>
      if state.rip == stop then
        { outcome := .ok
          fault := none
          final := state
          trace := []
          stepsExecuted := stepIdx
          meteredEdges := 0
          fuelRemaining := fuel }
      else if cancelAt stepIdx then
        { outcome := .cancelled
          fault := none
          final := state
          trace := []
          stepsExecuted := stepIdx
          meteredEdges := 0
          fuelRemaining := fuel }
      else
        match X86.Decode.decodeAt text (state.rip - R.driver.base).toNat with
        | none =>
            let f := X86.ByteEval.Fault.decode state.rip
            { outcome := classifyFault R f
              fault := some f
              final := state
              trace := []
              stepsExecuted := stepIdx
              meteredEdges := 0
              fuelRemaining := fuel }
        | some decoded =>
            match X86.ByteEval.execute decoded state with
            | .error f =>
                { outcome := classifyFault R f
                  fault := some f
                  final := state
                  trace := []
                  stepsExecuted := stepIdx
                  meteredEdges := 0
                  fuelRemaining := fuel }
            | .ok next =>
                let stepRec : StepRecord :=
                  { rip := state.rip
                    decoded := decoded
                    reads := decodedReads decoded state.core
                    writes := decodedWrites decoded state.core
                    memBefore := state.core.memory
                    memAfter := next.core.memory }
                if next.rip == stop then
                  { outcome := .ok
                    fault := none
                    final := next
                    trace := [stepRec]
                    stepsExecuted := stepIdx + 1
                    meteredEdges := 0
                    fuelRemaining := fuel }
                else if isMeteredEdge R.driver.base decoded state.rip next.rip then
                  match fuel with
                  | 0 =>
                      { outcome := .fuel
                        fault := none
                        final := state
                        trace := []
                        stepsExecuted := stepIdx
                        meteredEdges := 0
                        fuelRemaining := 0 }
                  | fuel' + 1 =>
                      let rest := runFuelBound text R stop cancelAt steps fuel' (stepIdx + 1) next
                      { rest with
                        trace := stepRec :: rest.trace
                        meteredEdges := rest.meteredEdges + 1 }
                else
                  let rest := runFuelBound text R stop cancelAt steps fuel (stepIdx + 1) next
                  { rest with trace := stepRec :: rest.trace }

/-- Certified fuel-metered Ring-0 execution starting from `state` with prologue
and back-edge budget `fuelBudget`. -/
def runFuelMetered (text : ByteArray) (R : SipRegion) (stop : Word)
    (cancelAt : Nat → Bool) (fuelBudget : Nat) (state : X86.ByteEval.State) : Ring0FuelResult :=
  runFuelBound text R stop cancelAt (maxFuelSteps text.size fuelBudget) fuelBudget 0 state

/-- Observable summary of a step record (excluding raw infinite memory closures),
used to state exact trace equality under read non-interference. -/
def StepRecord.obs (rec : StepRecord) : Word × X86.Decode.Decoded × List Access × List Access :=
  (rec.rip, rec.decoded, rec.reads, rec.writes)

/-! ## 4. Upper-Half Ring-0 SIP Bundle & Executable Admission Checker -/

/-- A Ring-0 SIP bundle targeting the Linux x86-64 upper-half kernel address
space, adding `.rodata` segment bounds to `Ring0Sip`. -/
structure UpperHalfSip where
  cfg        : Recheck.Config
  claim      : CompileClaim
  rc         : Recheck.RouteCert
  driver     : X86.Driver
  rodataBase : Word
  rodataSize : Nat

namespace UpperHalfSip

/-- Underlying `Ring0Sip` carrying the compiler config, claim, certificate, and driver. -/
def toRing0Sip (u : UpperHalfSip) : Ring0Sip :=
  { cfg := u.cfg, claim := u.claim, rc := u.rc, driver := u.driver }

/-- The `SipRegion` induced by `u` for a verified `.text` size `textSize`. -/
def sipRegion (u : UpperHalfSip) (textSize : Nat) : SipRegion :=
  { driver := u.driver
    textSize := textSize
    rodataBase := u.rodataBase
    rodataSize := u.rodataSize }

/-- Single-pass upper-half Ring-0 SIP admission: replays the compilation claim
certificate (`verifyProgramWithTextSize?`) and verifies the Linux upper-half
canonical kernel layout (`checkUpperCanonical`) against the exact emitted
`.text` size. -/
def verifyProgram (u : UpperHalfSip) (P : Src.Program) : Bool :=
  match u.toRing0Sip.verifyProgramWithTextSize? P with
  | some textSize => checkUpperCanonical (u.sipRegion textSize)
  | none => false

end UpperHalfSip

end IxCC.Ring0
