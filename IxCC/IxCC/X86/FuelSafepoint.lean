import IxCC.Backend

/-!
# Compiler-Inserted Weighted Cooperative Fuel/Yield Safepoints (`IxCC.X86.FuelSafepoint`)

Instruments a checked, laid-out `IxCC.X86.Program` so every loop back-edge (`target ≤ blockIdx`),
every tail call (`Terminator.tailCall`), and every internal function call (`Instr.call`) outside
export wrappers and `cx_init` executes a zero-GPR-clobber, **op-weighted DAG-cost** cooperative
fuel check before its body:

```text
  ; Fast path at block entry (2 instructions, ZERO GPRs / XMMs clobbered; EFLAGS is dead at
  ; every X86.Block boundary by construction; 11 bytes when cost ≤ 127, 14 bytes when cost > 127):
  subq $cost, -16(%r15)           ; 49 83 6F F0 <imm8>  (5B for 1..127)
                                  ; 49 81 6F F0 <imm32> (8B for 128..2^31-1)
  jbe  .Lslow_yield_i             ; 0F 86 disp32        (6B: CF=1 || ZF=1 <=> unsigned fuel ≤ cost!)

  ; Cold out-of-line slow stub at end of `.text` (12 bytes):
.Lslow_yield_i:
  push rax                        ; 50                  (preserve live %rax across yield)
  call ixos_yield                 ; E8 00 00 00 00      + R_X86_64_PC32 reloc("ixos_yield", -4)
  pop rax                         ; 58                  (restore %rax)
  jmp .Lbody_i                    ; E9 disp32           (resume block `i` body after fast header)
```

**Weighted DAG cost (`regionCosts`):**
Because `meteredMask` cuts every cycle (`t ≤ i`, `call`, `tailCall`), unmetered forward edges
between safepoints form a DAG ordered by increasing block index. One `O(V + E)` reverse sweep
computes each block's worst-case static op-weighted path cost `cost ∈ [1, 2^31 - 1]` up to the
next safepoint or return (`div/idiv = 12`, crypto = `4`, `mul/imul = 3`, SIMD = `2`, memory `+1`,
scalar ALU = `1`). Unsigned `jbe` avoids all wraparound edge cases, while the runtime tender
carries any signed negative overshoot (`rem = fuel - cost ≤ 0`) forward as deficit round-robin
debt across subsequent quanta.
-/

set_option autoImplicit false

namespace IxCC.X86.FuelSafepoint

open IxCC.X86
open IxCC.X86.Encode

/-! ## Static Op-Weighted Cost Model -/

/-- Maximum single-safepoint cost fitting signed `imm32` (`2^31 - 1`). -/
def maxFuelCost : Nat := 0x7FFFFFFF

/-- Deterministic static weight for one x86-64 instruction row (always `≥ 1`). -/
def opWeight (o : Op) (args : List Arg) : Nat :=
  let memBonus := if args.any Arg.isMem then 1 else 0
  match o.mn with
  | .div | .idiv => 12 + memBonus
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc | .aeskeygenassist | .pclmulqdq =>
      4 + memBonus
  | .imul | .mul | .mulx => 3 + memBonus
  | .movdqu | .movdqa | .pxor | .por | .pand | .paddb | .paddd | .paddq | .psubb | .psubd
  | .pslld | .psrld | .punpckldq | .punpckhdq | .pshufd | .pcmpeqb | .pcmpeqd | .pmovmskb
  | .movd | .movq | .pshufb | .popcnt => 2 + memBonus
  | _ => 1 + memBonus

/-- Static weight of one typed x86-64 instruction. -/
def instrWeight : Instr → Nat
  | .op o args => opWeight o args
  | .fused p pa q qa => opWeight p pa + opWeight q qa
  | .chain first rest =>
      opWeight first.1 first.2 + rest.foldl (fun acc r => acc + opWeight r.1 r.2) 0
  | .call _ | .callRuntime _ | .unwind _ => 2

/-- Static weight of one block terminator (always `≥ 1`). -/
def termWeight : Terminator → Nat
  | .branch p args _ _ _ _ => opWeight p args + 1
  | .jump _ | .tailCall _ | .ret => 1

/-- Static weight of one basic block (always `≥ 1`). -/
def blockWeight (blk : Block) : Nat :=
  blk.instructions.foldl (fun acc i => acc + instrWeight i) 0 + termWeight blk.terminator

theorem termWeight_pos (t : Terminator) : 1 ≤ termWeight t := by
  cases t <;> simp [termWeight]

theorem blockWeight_pos (blk : Block) : 1 ≤ blockWeight blk := by
  unfold blockWeight
  have ht := termWeight_pos blk.terminator
  omega

/-- Clamp a positive static weight to `[1, maxFuelCost]`. -/
def clampCost (w : Nat) : Nat :=
  if w == 0 then 1 else min maxFuelCost w

theorem clampCost_bounds (w : Nat) : 1 ≤ clampCost w ∧ clampCost w ≤ maxFuelCost := by
  unfold clampCost maxFuelCost
  by_cases h : w = 0
  · simp [h]
  · have hpos : 1 ≤ w := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
    simp only [beq_iff_eq, h, ↓reduceIte]
    omega

theorem clampCost_ge_min {a b : Nat} (ha : 1 ≤ a) (hle : a ≤ b) :
    min maxFuelCost a ≤ clampCost b := by
  unfold clampCost
  have hb0 : b ≠ 0 := by omega
  simp only [beq_iff_eq, hb0, ↓reduceIte]
  omega

/-! ## Safepoint Instruction Templates -/

/-- Context-block fuel slot `[r15 - 16]` (first slot of `IxCC.Rt.reservedOffs = [-16, -8]`). -/
def fuelCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-16)).toUInt32 }

/-- Context-block extra-slab chain head `[r15 - 8]` (second slot of `IxCC.Rt.reservedOffs = [-16, -8]`,
zeroed by `cx_init` and untouched by all compiled IxCC code). -/
def slabChainCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-8)).toUInt32 }

/-- Context-block bump pointer `[r15 - 40]` (`IxCC.Rt.bumpOff`). -/
def bumpCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-40)).toUInt32 }

/-- Context-block arena limit `[r15 - 32]` (`IxCC.Rt.limitOff`). -/
def limitCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-32)).toUInt32 }

/-- Context-block `entrySp` `[r15 - 64]` (`IxCC.Rt.entrySpOff`). -/
def entrySpCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-64)).toUInt32 }

/-- Canonical IxOS slab size (`64 KiB`) and usable payload capacity (`65536 - 640 = 64896`). -/
def ixosSlabBytes : Nat := 65536
def ixosSlabObjectsStart : Nat := 640
def ixosSlabUsableBytes : Nat := ixosSlabBytes - ixosSlabObjectsStart

/-- Canonical IxOS dynamic slab-allocation runtime symbol (`StubId.slabAlloc = 1`). -/
def slabAllocSymbol : String := "ixos_slab_alloc"

/-- Encode `sub qword ptr [r15 - 16], cost` using compact 5-byte `MI8` for `cost ≤ 127`
and 8-byte `MI` (`imm32`) for `128 ≤ cost ≤ 2^31 - 1`. -/
def subFuelBytesFor (cost : Nat) : ByteArray :=
  let c := clampCost cost
  if c ≤ 127 then
    encodeOp { mn := .sub, w := .w64, form := .MI8 } [.mem fuelCell, .imm (UInt64.ofNat c)]
  else
    encodeOp { mn := .sub, w := .w64, form := .MI } [.mem fuelCell, .imm (UInt64.ofNat c)]

/-- `jbe rel32` placeholder (6 bytes, 4-byte displacement at offset +2):
branches on `CF = 1 || ZF = 1`, i.e., unsigned pre-subtraction `fuel ≤ cost`! -/
def jbeFuelOp : Op := Op.jccRel32 .unsignedLe
def jbeFuelBytes : ByteArray := encodeOp jbeFuelOp [.imm 0]

/-- `push rax` (1 byte). -/
def pushRaxOp : Op := { mn := .push, w := .w64, form := .O }
def pushRaxBytes : ByteArray := encodeOp pushRaxOp [.reg .rax]

/-- `call rel32` placeholder (5 bytes, 4-byte displacement at offset +1). -/
def callYieldBytes : ByteArray := encodeOp Op.callRel32 [.imm 0]

/-- `pop rax` (1 byte). -/
def popRaxOp : Op := { mn := .pop, w := .w64, form := .O }
def popRaxBytes : ByteArray := encodeOp popRaxOp [.reg .rax]

/-- `jmp rel32` placeholder (5 bytes, 4-byte displacement at offset +1). -/
def jmpBodyBytes : ByteArray := encodeOp Op.jmpRel32 [.imm 0]

/-- Fast-path header prepended to a metered block with static weight `cost`:
`subq $cost, -16(%r15); jbe rel32` (11 bytes for `cost ≤ 127`, 14 bytes for `cost > 127`). -/
def fastHeaderBytesFor (cost : Nat) : ByteArray :=
  subFuelBytesFor cost ++ jbeFuelBytes

/-- 12-byte cold slow-path stub template (`push rax; call ixos_yield; pop rax; jmp rel32`). -/
def slowStubTemplate : ByteArray :=
  pushRaxBytes ++ callYieldBytes ++ popRaxBytes ++ jmpBodyBytes

/-- Byte length of each cold slow-path stub (`12`). -/
def slowStubLen : Nat := slowStubTemplate.size

/-- Canonical IxOS cooperative yield runtime symbol (`StubId.yield = 0`). -/
def yieldSymbol : String := "ixos_yield"

/-! ## Multi-Slab Dynamic Refill Cold Stub (`ixos_slab_alloc`) -/

/-- Cold slab-refill stub template and internal patch offsets, built 100% via `Encode.encodeOp`:
1. Saves `%rax` and `%rdi` (all other GPRs + XMM0..15 are preserved by `ixos_trampoline_stub_1`).
2. Guards against single allocations `> 64896B`: if `limit - bump == 64896`, jumps straight to OOM.
3. Calls `ixos_slab_alloc(4)` (`StubId.slabAlloc = 1`); if `0`, jumps to OOM (`fail₁`).
4. Links the new 64 KiB slab onto `[r15 - 8]` (`*(u64*)(new_slab + 0) = old_head; [r15 - 8] = new_slab`).
5. Sets `bump = new_slab + 640`, `limit = new_slab + 65536`, restores `%rdi`/`%rax`, and jumps
   to `blockA` to retry the idempotent bump allocation! -/
structure SlabRefillTemplate where
  bytes         : ByteArray
  callRelocOff  : Nat
  retryJmpOff   : Nat
  oomJmpOff     : Nat
  deriving Inhabited

/-- Pure `List UInt8` segments of the cold `ixos_slab_alloc` refill stub, encoded 100% via
`IxCC.X86.Encode.encodeList` with exact static internal `je .Loom` displacements. -/
private def slabRefillSegments :
    List UInt8 × List UInt8 × List UInt8 × List UInt8 × List UInt8 ×
    List UInt8 × List UInt8 × List UInt8 × List UInt8 × List UInt8 :=
  let pushRax := encodeList { mn := .push, w := .w64, form := .O } [.reg .rax]
  let pushRdi := encodeList { mn := .push, w := .w64, form := .O } [.reg .rdi]
  let popRdi  := encodeList { mn := .pop, w := .w64, form := .O } [.reg .rdi]
  let popRax  := encodeList { mn := .pop, w := .w64, form := .O } [.reg .rax]
  let movLim  := encodeList { mn := .mov, w := .w64, form := .RM } [.reg .rax, .mem limitCell]
  let subBmp  := encodeList { mn := .sub, w := .w64, form := .RM } [.reg .rax, .mem bumpCell]
  let cmpRow  := aluImmRow .cmp .w64 (.reg .rax) (UInt64.ofNat ixosSlabUsableBytes)
  let cmpFull := encodeList cmpRow.1 cmpRow.2
  let movClsR := movImmRow .w64 .rdi 4
  let movCls  := encodeList movClsR.1 movClsR.2
  let callAl  := encodeList Op.callRel32 [.imm 0]
  let tstRax  := encodeList { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax]
  let ldChain := encodeList { mn := .mov, w := .w64, form := .RM } [.reg .rdi, .mem slabChainCell]
  let stNext  := encodeList { mn := .mov, w := .w64, form := .MR } [.mem { base := some .rax }, .reg .rdi]
  let stHead  := encodeList { mn := .mov, w := .w64, form := .MR } [.mem slabChainCell, .reg .rax]
  let leaObj  := encodeList { mn := .lea, w := .w64, form := .RM }
    [.reg .rdi, .mem { base := some .rax, displacement := UInt32.ofNat ixosSlabObjectsStart }]
  let stBump  := encodeList { mn := .mov, w := .w64, form := .MR } [.mem bumpCell, .reg .rdi]
  let addLimR := aluImmRow .add .w64 (.reg .rax) (UInt64.ofNat ixosSlabBytes)
  let addLim  := encodeList addLimR.1 addLimR.2
  let stLim   := encodeList { mn := .mov, w := .w64, form := .MR } [.mem limitCell, .reg .rax]
  let jmpRel  := encodeList Op.jmpRel32 [.imm 0]

  let part0   := pushRax ++ pushRdi ++ movLim ++ subBmp ++ cmpFull
  let part1a  := movCls
  let part2   := ldChain ++ stNext ++ stHead ++ leaObj ++ stBump ++ addLim ++ stLim ++ popRdi ++ popRax
  let part3   := popRdi ++ popRax
  let je2Disp := part2.length + jmpRel.length
  let jeNull  := encodeList (Op.jccRel32 .eq) [.imm (UInt64.ofNat je2Disp)]
  let je1Disp := part1a.length + callAl.length + tstRax.length + jeNull.length + part2.length + jmpRel.length
  let jeEmpty := encodeList (Op.jccRel32 .eq) [.imm (UInt64.ofNat je1Disp)]
  (part0, jeEmpty, part1a, callAl, tstRax, jeNull, part2, jmpRel, part3, jmpRel)

/-- Assembled byte list of the cold `ixos_slab_alloc` refill stub. -/
def slabRefillBytesList : List UInt8 :=
  let (p0, je1, p1a, cal, tst, je2, p2, jret, p3, joom) := slabRefillSegments
  p0 ++ je1 ++ p1a ++ cal ++ tst ++ je2 ++ p2 ++ jret ++ p3 ++ joom

def buildSlabRefillTemplate : SlabRefillTemplate :=
  let (p0, je1, p1a, cal, tst, je2, p2, jret, p3, _) := slabRefillSegments
  let callBase := p0.length + je1.length + p1a.length
  let retryBase := callBase + cal.length + tst.length + je2.length + p2.length
  let oomBase := retryBase + jret.length + p3.length
  { bytes := Encode.bytes slabRefillBytesList
    callRelocOff := callBase + 1
    retryJmpOff := retryBase + 1
    oomJmpOff := oomBase + 1 }

def slabRefillTemplate : SlabRefillTemplate := buildSlabRefillTemplate

theorem slabRefillTemplate_call_opcode :
    slabRefillBytesList[slabRefillTemplate.callRelocOff - 1]? = some 0xE8 := by
  decide

theorem slabRefillTemplate_retry_opcode :
    slabRefillBytesList[slabRefillTemplate.retryJmpOff - 1]? = some 0xE9 := by
  decide

theorem slabRefillTemplate_oom_opcode :
    slabRefillBytesList[slabRefillTemplate.oomJmpOff - 1]? = some 0xE9 := by
  decide

/-! ## Fail-Closed Identification of Idempotent Bump-Allocation Sites -/

/-- Locate the unique exit-group `fail₁` (`.heap`) block (`mov eax, 1; jmp failExit` where
`failExit` begins with `unwind [r15 - 64]`). -/
def failHeapBlock? (prog : Program) : Option BlockId :=
  (List.range prog.blocks.size).findSome? fun i =>
    match prog.blocks[i]? with
    | some blk =>
      if blk.instructions == #[Instr.mov .w32 .rax (.imm 1)] then
        match blk.terminator with
        | .jump exitBlk =>
          match prog.blocks[exitBlk.toNat]? with
          | some eblk =>
            if eblk.instructions[0]? == some (Instr.unwind entrySpCell) then
              some (UInt32.ofNat i)
            else none
          | none => none
        | _ => none
      else none
    | none => none

/-- Registers read by an addressing mode (`base` and optional `index`). -/
private def memAddrRegs (m : MemAddr) : List GPR :=
  (match m.base with | some r => [r] | none => []) ++
  (match m.index with | some ix => [ix.gpr] | none => [])

/-- Check one linear `(op, args)` step for idempotent retryability inside a bump-alloc block:
- Zero stack traffic, zero memory writes;
- Every memory read is `bumpCell`, `limitCell`, or a read-only `[rsp + disp]` frame slot;
- No register written by `op` was previously read as an external input (nor is `r15` or `rsp`). -/
private def checkIdempotentOp (o : Op) (args : List Arg)
    (defined extRead : List GPR) (sawBump sawLimit : Bool) :
    Option (List GPR × List GPR × Bool × Bool) :=
  let d := X86.desc o
  if d.stack != .none || d.vecSem.isSome then none
  else Id.run do
    let mut uses : List GPR := []
    let mut defs : List GPR := []
    let mut sb := sawBump
    let mut sl := sawLimit
    for (slot, arg) in d.slots.zip args do
      let reads := slot.role == .read || slot.role == .readWrite
      let writes := slot.role == .write || slot.role == .readWrite
      match arg with
      | .mem m =>
        if writes then return none
        if slot.role != .address then
          if m == bumpCell then sb := true
          else if m == limitCell then sl := true
          else if m.base == some .rsp && m.index.isNone then pure ()
          else return none
        uses := uses ++ memAddrRegs m
      | .reg r =>
        if reads then uses := uses ++ [r]
        if writes then defs := defs ++ [r]
      | .xmm _ => return none
      | .imm _ => pure ()
    for imp in d.implicit do
      if imp.role == .read || imp.role == .readWrite then uses := uses ++ [imp.reg]
      if imp.role == .write || imp.role == .readWrite then defs := defs ++ [imp.reg]
    let mut ext := extRead
    for r in uses do
      if !defined.contains r && !ext.contains r then
        ext := r :: ext
    for r in defs do
      if ext.contains r || r == .r15 || r == .rsp then
        return none
    let mut def' := defined
    for r in defs do
      if !def'.contains r then def' := r :: def'
    return some (def', ext, sb, sl)

/-- Static, fail-closed predicate verifying that `blkA` is an idempotent bump-allocation block
(`load bump`, `load limit`, optional pure byte computation, `add; jb failHeap`) that can be
safely re-entered after `ixos_slab_alloc` refreshes `[r15 - 40]` and `[r15 - 32]`.
Returns `some blockB` (the limit-check successor block) when valid. -/
def matchIdempotentBumpBlock? (failHeap : BlockId) (blkA : Block) : Option Nat := do
  let mut defined : List GPR := []
  let mut extRead : List GPR := []
  let mut sawBump : Bool := false
  let mut sawLimit : Bool := false
  for ins in blkA.instructions do
    match ins with
    | .op o args =>
      let (d', e', sb', sl') ← checkIdempotentOp o args defined extRead sawBump sawLimit
      defined := d'; extRead := e'; sawBump := sb'; sawLimit := sl'
    | _ => none
  if !sawBump || !sawLimit then none
  match blkA.terminator with
  | .branch addOp addArgs cond tA fA _ =>
    if addOp.mn != .add then none
    let _ ← checkIdempotentOp addOp addArgs defined extRead sawBump sawLimit
    if cond == .unsignedLt && tA == failHeap then some fA.toNat
    else if cond == .unsignedGe && fA == failHeap then some tA.toNat
    else none
  | _ => none

/-- A verified multi-slab refill site: `blockB` (`cmp next, limit; ja failHeap`) has unique
idempotent bump predecessor `blockA`. -/
structure SlabRefillSite where
  blockA    : Nat
  blockB    : Nat
  trueIsOom : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Count incoming edges to each block in `prog` (used to guarantee `blockB` has unique
predecessor `blockA`, even after `BlockSharing`). -/
def blockInDegrees (prog : Program) : Array Nat := Id.run do
  let n := prog.blocks.size
  let mut deg := Array.replicate n 0
  let bump (arr : Array Nat) (t : BlockId) : Array Nat :=
    if h : t.toNat < arr.size then arr.set t.toNat (arr[t.toNat] + 1) h else arr
  for i in List.range n do
    let blk := prog.blocks[i]!
    for ins in blk.instructions do
      match ins with
      | .call t => deg := bump deg t
      | _ => pure ()
    match blk.terminator with
    | .jump t | .tailCall t => deg := bump deg t
    | .branch _ _ _ t f _ => deg := bump (bump deg t) f
    | .ret => pure ()
  return deg

/-- Discover all fail-closed verified bump-allocation slab-refill sites in `prog`. -/
def findSlabRefillSites (prog : Program) : Option (BlockId × List SlabRefillSite) :=
  match failHeapBlock? prog with
  | none => none
  | some failHeap =>
    let deg := blockInDegrees prog
    let sites := (List.range prog.blocks.size).filterMap fun aIdx =>
      match prog.blocks[aIdx]? with
      | none => none
      | some blkA =>
        match matchIdempotentBumpBlock? failHeap blkA with
        | none => none
        | some bIdx =>
          if bIdx == aIdx || deg[bIdx]?.getD 0 != 1 then none
          else match prog.blocks[bIdx]? with
          | none => none
          | some blkB =>
            if !blkB.instructions.isEmpty then none
            else match blkB.terminator with
            | .branch cmpOp _ condB tB fB _ =>
              if cmpOp.mn != .cmp then none
              else if condB == .unsignedGt && tB == failHeap then
                some { blockA := aIdx, blockB := bIdx, trueIsOom := true }
              else if condB == .unsignedLe && fB == failHeap then
                some { blockA := aIdx, blockB := bIdx, trueIsOom := false }
              else none
            | _ => none
    some (failHeap, sites)

theorem subFuelBytesFor_1_eq :
    (subFuelBytesFor 1).data.toList = [0x49, 0x83, 0x6F, 0xF0, 0x01] := by
  decide

theorem subFuelBytesFor_127_eq :
    (subFuelBytesFor 127).data.toList = [0x49, 0x83, 0x6F, 0xF0, 0x7F] := by
  decide

theorem subFuelBytesFor_128_eq :
    (subFuelBytesFor 128).data.toList = [0x49, 0x81, 0x6F, 0xF0, 0x80, 0x00, 0x00, 0x00] := by
  decide

theorem jbeFuelBytes_eq :
    jbeFuelBytes.data.toList = [0x0F, 0x86, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem slowStubTemplate_eq :
    slowStubTemplate.data.toList =
      [0x50, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x58, 0xE9, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem slowStubLen_eq : slowStubLen = 12 := by
  decide

/-! ## Safepoint Block Identification & Acyclic DAG Region Costing -/

/-- Find the wrapper block of `cx_init`, if exported by the object. -/
def initWrapperBlock? (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) : Option Nat :=
  if exportName == "cx_init" then some prog.entry.toNat
  else (exports.find? (fun e => e.1 == "cx_init")).map (fun e => e.2.toNat)

/-- Blocks excluded from safepoint insertion:
1. All SysV export wrappers (`prog.entry` and every `exports` entry), because they execute
   before `lea r15, [rdi + 64]` initializes `ctx`.
2. Direct `Instr.call` callees of `cx_init`, because `cx_init` zeroes `[r15 - 16]` before
   the runtime initializes the SIP's fuel quantum. -/
def excludedBlocks (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) : List Nat :=
  let wrappers := prog.entry.toNat :: exports.map (fun e => e.2.toNat)
  let initBodies :=
    match initWrapperBlock? prog exportName exports with
    | none => []
    | some w =>
      match prog.blocks[w]? with
      | none => []
      | some blk =>
        blk.instructions.toList.filterMap fun
          | .call t => some t.toNat
          | _ => none
  wrappers ++ initBodies

/-- Safepoint targets induced by block `i`:
- Every internal `Instr.call t` destination;
- Every `Terminator.tailCall t` destination (covering mutual tail recursion in any block order);
- Every backward (`t ≤ i`) `Terminator.jump` or `Terminator.branch` edge (covering every
  intraprocedural cycle / loop header). -/
def blockSafepointTargets (i : Nat) (blk : Block) : List Nat :=
  let callTargets := blk.instructions.toList.filterMap fun
    | .call t => some t.toNat
    | _ => none
  let termTargets :=
    match blk.terminator with
    | .jump t => if t.toNat ≤ i then [t.toNat] else []
    | .branch _ _ _ t f _ =>
      (if t.toNat ≤ i then [t.toNat] else []) ++
      (if f.toNat ≤ i then [f.toNat] else [])
    | .tailCall t => [t.toNat]
    | .ret => []
  callTargets ++ termTargets

/-- Set `arr[b] := v` when `b < arr.size`, leaving `arr` unchanged otherwise. -/
def setBoolInBounds (v : Bool) (arr : Array Bool) (b : Nat) : Array Bool :=
  if h : b < arr.size then arr.set b v h else arr

/-- Linear-time safepoint mask: `mask[b] = true` iff block `b` is targeted by an internal `call`,
`tailCall`, or backward `jump`/`branch` edge and is not in `excludedBlocks`. -/
def meteredMask (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) : Array Bool :=
  let n := prog.blocks.size
  let excl := excludedBlocks prog exportName exports
  let init : Array Bool := Array.replicate n false
  let marked := (List.range n).foldl (init := init) fun acc i =>
    match prog.blocks[i]? with
    | none => acc
    | some blk => (blockSafepointTargets i blk).foldl (setBoolInBounds true) acc
  excl.foldl (setBoolInBounds false) marked

/-- Follow one forward unmetered successor `t > i` with `mask[t] = false`, returning its
already-computed DP region cost (or `0` if `t` is a back-edge, out of bounds, or starts a new
metered safepoint). -/
def forwardUnmeteredCost (mask : Array Bool) (dp : Array Nat) (i : Nat) (t : BlockId) : Nat :=
  let tid := t.toNat
  if i < tid && tid < dp.size && !(mask[tid]?.getD false) then
    dp[tid]?.getD 0
  else
    0

/-- Compute the worst-case forward unmetered successor cost of `term` from block `i`. -/
def tailCostOf (mask : Array Bool) (dp : Array Nat) (i : Nat) : Terminator → Nat
  | .jump t => forwardUnmeteredCost mask dp i t
  | .branch _ _ _ t f _ =>
      max (forwardUnmeteredCost mask dp i t) (forwardUnmeteredCost mask dp i f)
  | .tailCall _ | .ret => 0

/-- Reverse-sweep DP step computing worst-case acyclic op-weighted cost from block `i` to the
next safepoint, `tailCall`, or `ret`. -/
def regionCostStep (prog : Program) (mask : Array Bool) (dp : Array Nat) (i : Nat) : Array Nat :=
  match prog.blocks[i]? with
  | none => dp
  | some blk =>
    let w := clampCost (blockWeight blk + tailCostOf mask dp i blk.terminator)
    if h : i < dp.size then dp.set i w h else dp

/-- Linear-time `O(V + E)` reverse DAG sweep computing the worst-case static op-weighted cost
for every block `i ∈ [0, prog.blocks.size)`. Every entry is guaranteed in `[1, maxFuelCost]`
and `≥ min maxFuelCost (blockWeight prog.blocks[i])`. -/
def regionCosts (prog : Program) (mask : Array Bool) : Array Nat :=
  let n := prog.blocks.size
  (List.range n).reverse.foldl (regionCostStep prog mask) (Array.replicate n 1)

/-! ## Encoding & Validated ELF64 Emission -/

/-- Instrumentation options for IxOS code generation. -/
structure IxosInstrumentOpts where
  enableFuel : Bool := true
  enableSlab : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Diagnostic summary of compiler-inserted weighted safepoints and dynamic slab refills. -/
structure FuelStats where
  safepoints : Nat
  minCost    : Nat
  maxCost    : Nat
  totalCost  : Nat
  slabSites  : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Encode block `blkB` when it is a verified `SlabRefillSite`, omitting the `failHeap`
fixup from the normal fixup list and returning `(chunk, refillDispOffsetInChunk)` so the
`failHeap` branch can be patched directly to the cold `ixos_slab_alloc` refill stub. -/
private def encodeRefillBranchBlock (blkB : Block) (trueIsOom : Bool) :
    Option (Chunk × Nat) :=
  match blkB.terminator with
  | .branch producer args cond tB fB reach =>
    let pBytes := encodeOp producer args
    if trueIsOom then
      let jccBytes := encodeOp (Op.jccRel32 cond) [.imm 0]
      let refillDispOff := pBytes.size + jccBytes.size - 4
      match reach with
      | .fall =>
        some ({ bytes := pBytes ++ jccBytes, fixups := #[] }, refillDispOff)
      | .rel32 =>
        let base := Chunk.raw (pBytes ++ jccBytes)
        some (base.append (rel32 Op.jmpRel32 (.block fB)), refillDispOff)
    else
      let c0 := (Chunk.raw pBytes).append (rel32 (Op.jccRel32 cond) (.block tB))
      let jmpBytes := encodeOp Op.jmpRel32 [.imm 0]
      let refillDispOff := c0.bytes.size + jmpBytes.size - 4
      some ({ bytes := c0.bytes ++ jmpBytes, fixups := c0.fixups }, refillDispOff)
  | _ => none

/-- Build per-block chunks, prepending each metered block's weighted `subq $cost, -16(%r15); jbe`
header and redirecting `SlabRefillSite` `blockB` OOM branches. Returns `(chunks, headerLens,
refillDispOffsets)` where `refillDispOffsets[i]` is `some (site, dispOffInBlock)` for each
refill `blockB`. -/
def buildBlockChunksFull (prog : Program) (mask : Array Bool) (costs : Array Nat)
    (refillSites : List SlabRefillSite) :
    Array Chunk × Array Nat × Array (Option (SlabRefillSite × Nat)) := Id.run do
  let n := prog.blocks.size
  let mut refillByBlock : Array (Option SlabRefillSite) := Array.replicate n none
  for s in refillSites do
    if h : s.blockB < refillByBlock.size then
      if refillByBlock[s.blockB].isNone then
        refillByBlock := refillByBlock.set s.blockB (some s) h
  let mut chunks : Array Chunk := Array.mkEmpty n
  let mut hdrLens : Array Nat := Array.mkEmpty n
  let mut refillPatches : Array (Option (SlabRefillSite × Nat)) := Array.mkEmpty n
  for i in [:n] do
    let blk := prog.blocks[i]!
    let hdr := if mask[i]?.getD false then fastHeaderBytesFor (costs[i]?.getD 1) else ByteArray.empty
    let hLen := hdr.size
    match refillByBlock[i]?.join with
    | some site =>
      match encodeRefillBranchBlock blk site.trueIsOom with
      | some (bChunk, dispInOrig) =>
        let full := if hLen > 0 then (Chunk.raw hdr).append bChunk else bChunk
        chunks := chunks.push full
        hdrLens := hdrLens.push hLen
        refillPatches := refillPatches.push (some (site, hLen + dispInOrig))
      | none =>
        let orig := encodeBlock blk
        chunks := chunks.push (if hLen > 0 then (Chunk.raw hdr).append orig else orig)
        hdrLens := hdrLens.push hLen
        refillPatches := refillPatches.push none
    | none =>
      let orig := encodeBlock blk
      chunks := chunks.push (if hLen > 0 then (Chunk.raw hdr).append orig else orig)
      hdrLens := hdrLens.push hLen
      refillPatches := refillPatches.push none
  return (chunks, hdrLens, refillPatches)

/-- Encode `prog` with optional op-weighted DAG fuel/yield safepoints and/or dynamic
`ixos_slab_alloc` multi-slab bump-allocation refill stubs, patching all `rel32` targets. -/
def encodeWithOptions (prog : Program) (mask : Array Bool) (costs : Array Nat)
    (failHeap? : Option BlockId) (refillSites : List SlabRefillSite) :
    Except Encode.Error (Encode.Output × FuelStats) := do
  let (chunks, hdrLens, refillPatches) := buildBlockChunksFull prog mask costs refillSites
  let offsets := layout chunks
  let mut text := concatenate chunks
  let mut relocations : Array Relocation := #[]

  -- 1. Resolve all original block and runtime-intrinsic fixups.
  for fixup in locatedFixups chunks offsets do
    match fixup.target with
    | .intrinsic intrinsic =>
      relocations := relocations.push
        { offset := fixup.offset, symbol := intrinsicSymbol intrinsic, addend := -4 }
    | .block target =>
      let some targetOffset := offsets[target.toNat]?
        | throw (.missingBlock target)
      let afterPatch := fixup.offset + 4
      let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
      if fitsSigned32 displacement then
        text ← patchSigned32 text fixup.offset displacement
      else
        throw (.displacementOutOfRange afterPatch targetOffset)

  -- 2. Append one 12-byte cold fuel-yield stub per metered block and patch its `jbe` + `jmp`.
  let mut safepoints : Nat := 0
  let mut minCost : Nat := 0
  let mut maxCost : Nat := 0
  let mut totalCost : Nat := 0
  for i in List.range prog.blocks.size do
    if mask[i]?.getD false then
      let cost := clampCost (costs[i]?.getD 1)
      let hdrLen := hdrLens[i]!
      let blockOff := offsets[i]!
      let bodyOff := blockOff + hdrLen
      let stubOff := text.size
      let jbeDelta := Int.ofNat stubOff - Int.ofNat bodyOff
      if !fitsSigned32 jbeDelta then
        throw (.displacementOutOfRange bodyOff stubOff)
      text ← patchSigned32 text (bodyOff - 4) jbeDelta
      text := text ++ slowStubTemplate
      let jmpDelta := Int.ofNat bodyOff - Int.ofNat (stubOff + slowStubLen)
      if !fitsSigned32 jmpDelta then
        throw (.displacementOutOfRange (stubOff + slowStubLen) bodyOff)
      text ← patchSigned32 text (stubOff + 8) jmpDelta
      relocations := relocations.push
        { offset := stubOff + 2, symbol := yieldSymbol, addend := -4 }
      if safepoints == 0 then
        minCost := cost
        maxCost := cost
      else
        minCost := min minCost cost
        maxCost := max maxCost cost
      totalCost := totalCost + cost
      safepoints := safepoints + 1

  -- 3. Append one cold `ixos_slab_alloc` refill stub per verified bump-alloc site!
  let mut slabSites : Nat := 0
  if let some failHeap := failHeap? then
    let some failHeapOff := offsets[failHeap.toNat]?
      | throw (.missingBlock failHeap)
    let tmpl := slabRefillTemplate
    for bIdx in List.range prog.blocks.size do
      if let some (site, dispInBlock) := refillPatches[bIdx]! then
        let stubOff := text.size
        let patchOff := offsets[bIdx]! + dispInBlock
        let brDelta := Int.ofNat stubOff - Int.ofNat (patchOff + 4)
        if !fitsSigned32 brDelta then
          throw (.displacementOutOfRange (patchOff + 4) stubOff)
        text ← patchSigned32 text patchOff brDelta
        text := text ++ tmpl.bytes
        -- Retry at `bodyOff[blockA]` (past any fuel header so retry doesn't double-charge fuel).
        let retryTarget := offsets[site.blockA]! + hdrLens[site.blockA]!
        let retryDispOff := stubOff + tmpl.retryJmpOff
        let retryDelta := Int.ofNat retryTarget - Int.ofNat (retryDispOff + 4)
        if !fitsSigned32 retryDelta then
          throw (.displacementOutOfRange (retryDispOff + 4) retryTarget)
        text ← patchSigned32 text retryDispOff retryDelta
        -- OOM fallback jumps to original `fail₁` (`.heap`, status 1).
        let oomDispOff := stubOff + tmpl.oomJmpOff
        let oomDelta := Int.ofNat failHeapOff - Int.ofNat (oomDispOff + 4)
        if !fitsSigned32 oomDelta then
          throw (.displacementOutOfRange (oomDispOff + 4) failHeapOff)
        text ← patchSigned32 text oomDispOff oomDelta
        relocations := relocations.push
          { offset := stubOff + tmpl.callRelocOff, symbol := slabAllocSymbol, addend := -4 }
        slabSites := slabSites + 1

  return ({ text, blockOffsets := offsets, relocations },
          { safepoints, minCost, maxCost, totalCost, slabSites })

/-- Instrument a compiled `Backend.Artifact` with IxOS weighted fuel/yield safepoints and/or
multi-slab dynamic heap growth (`ixos_slab_alloc`), emitting a fail-closed validated ELF64
relocatable object via `ELF.writeCheckedK`. -/
def instrumentObjectWith (opts : IxosInstrumentOpts) (art : Backend.Artifact)
    (provenance : ELF.Provenance) : Except String (ByteArray × FuelStats) := do
  let mask :=
    if opts.enableFuel then meteredMask art.program art.exportName art.exports
    else Array.replicate art.program.blocks.size false
  let costs :=
    if opts.enableFuel then regionCosts art.program mask
    else Array.replicate art.program.blocks.size 1
  let (failHeap?, sites) :=
    if opts.enableSlab then
      match findSlabRefillSites art.program with
      | some (fh, ss) => (some fh, ss)
      | none => (none, [])
    else (none, [])
  let (encoded, stats) ← (encodeWithOptions art.program mask costs failHeap? sites).mapError
    (fun e => s!"ixos instrument encode error: {repr e}")
  let elf ← (ELF.writeCheckedK
    { encoded
      entryBlock := art.program.entry
      exportName := art.exportName
      exports := art.exports.filter (·.1 != art.exportName)
      provenance }).mapError (fun e => s!"ixos instrument ELF error: {repr e}")
  pure (elf.bytes, stats)

/-- Backward-compatible fuel-only wrapper. -/
def instrumentObject (art : Backend.Artifact) (provenance : ELF.Provenance) :
    Except String (ByteArray × FuelStats) :=
  instrumentObjectWith { enableFuel := true, enableSlab := false } art provenance

/-! ## Machine-Checked Coverage, Exclusion & Cost-Bound Proofs -/

private theorem setBoolInBounds_size (v : Bool) (arr : Array Bool) (b : Nat) :
    (setBoolInBounds v arr b).size = arr.size := by
  unfold setBoolInBounds
  split <;> simp

private theorem setBoolInBounds_self (v : Bool) (arr : Array Bool) (b : Nat) (h : b < arr.size) :
    (setBoolInBounds v arr b)[b]? = some v := by
  unfold setBoolInBounds
  simp [h]

private theorem setBoolInBounds_ne (v : Bool) (arr : Array Bool) (b k : Nat) (hne : k ≠ b) :
    (setBoolInBounds v arr b)[k]? = arr[k]? := by
  unfold setBoolInBounds
  split
  · rename_i h
    by_cases hk : k < arr.size
    · rw [Array.getElem?_eq_getElem (by simpa using hk),
          Array.getElem?_eq_getElem hk, Array.getElem_set_ne h hk (Ne.symm hne)]
    · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk),
          Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  · rfl

private theorem foldl_setBool_size (v : Bool) (xs : List Nat) (arr : Array Bool) :
    (xs.foldl (setBoolInBounds v) arr).size = arr.size := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, ih, setBoolInBounds_size]

private theorem foldl_setBool_preserves (v : Bool) (xs : List Nat) (arr : Array Bool) (k : Nat)
    (h : arr[k]? = some v) : (xs.foldl (setBoolInBounds v) arr)[k]? = some v := by
  induction xs generalizing arr with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hkx : k = x
    · subst hkx
      have hk : k < arr.size := by
        cases hlt : decide (k < arr.size)
        · exfalso
          have hge : arr.size ≤ k := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [Array.getElem?_eq_none hge] at h
          cases h
        · exact of_decide_eq_true hlt
      exact setBoolInBounds_self v arr k hk
    · rw [setBoolInBounds_ne v arr x k hkx]; exact h

private theorem foldl_setBool_mem (v : Bool) (xs : List Nat) (arr : Array Bool) (k : Nat)
    (hmem : k ∈ xs) (hk : k < arr.size) : (xs.foldl (setBoolInBounds v) arr)[k]? = some v := by
  induction xs generalizing arr with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact foldl_setBool_preserves v xs _ k (setBoolInBounds_self v arr k hk)
    · exact ih (setBoolInBounds v arr x) htail (by rwa [setBoolInBounds_size])

private theorem foldl_setBool_not_mem (v : Bool) (xs : List Nat) (arr : Array Bool) (k : Nat)
    (hnot : k ∉ xs) : (xs.foldl (setBoolInBounds v) arr)[k]? = arr[k]? := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hne : k ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : k ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [ih (setBoolInBounds v arr x) hnot', setBoolInBounds_ne v arr x k hne]

private def markStep (prog : Program) (acc : Array Bool) (i : Nat) : Array Bool :=
  match prog.blocks[i]? with
  | none => acc
  | some blk => (blockSafepointTargets i blk).foldl (setBoolInBounds true) acc

private theorem markStep_size (prog : Program) (acc : Array Bool) (i : Nat) :
    (markStep prog acc i).size = acc.size := by
  unfold markStep
  split
  · rfl
  · exact foldl_setBool_size true _ acc

private theorem markStep_preserves_true (prog : Program) (acc : Array Bool) (i k : Nat)
    (h : acc[k]? = some true) : (markStep prog acc i)[k]? = some true := by
  unfold markStep
  split
  · exact h
  · exact foldl_setBool_preserves true _ acc k h

private theorem foldl_markStep_size (prog : Program) (idxs : List Nat) (acc : Array Bool) :
    (idxs.foldl (markStep prog) acc).size = acc.size := by
  induction idxs generalizing acc with
  | nil => rfl
  | cons i is ih => simp [List.foldl_cons, ih, markStep_size]

private theorem foldl_markStep_preserves_true (prog : Program) (idxs : List Nat)
    (acc : Array Bool) (k : Nat) (h : acc[k]? = some true) :
    (idxs.foldl (markStep prog) acc)[k]? = some true := by
  induction idxs generalizing acc with
  | nil => exact h
  | cons i is ih =>
    simp only [List.foldl_cons]
    exact ih (markStep prog acc i) (markStep_preserves_true prog acc i k h)

private theorem foldl_markStep_sets (prog : Program) (idxs : List Nat) (acc : Array Bool)
    (i k : Nat) (blk : Block) (hi : i ∈ idxs) (hblk : prog.blocks[i]? = some blk)
    (ht : k ∈ blockSafepointTargets i blk) (hk : k < acc.size) :
    (idxs.foldl (markStep prog) acc)[k]? = some true := by
  induction idxs generalizing acc with
  | nil => cases hi
  | cons j js ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | htail
    · apply foldl_markStep_preserves_true
      unfold markStep
      rw [hblk]
      exact foldl_setBool_mem true _ acc k ht hk
    · exact ih (markStep prog acc j) htail (by rwa [markStep_size])

/-- Exact size preservation of `meteredMask`. -/
theorem meteredMask_size (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) :
    (meteredMask prog exportName exports).size = prog.blocks.size := by
  unfold meteredMask
  dsimp only
  change ((excludedBlocks prog exportName exports).foldl (setBoolInBounds false)
    ((List.range prog.blocks.size).foldl (markStep prog)
      (Array.replicate prog.blocks.size false))).size = prog.blocks.size
  rw [foldl_setBool_size, foldl_markStep_size, Array.size_replicate]

/-- Every excluded block (export wrappers and `cx_init`'s body) is never instrumented before
`r15 = ctx` is initialized. -/
theorem meteredMask_excludes (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {b : Nat}
    (hb : b < prog.blocks.size) (hexcl : b ∈ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[b]? = some false := by
  unfold meteredMask
  dsimp only
  change ((excludedBlocks prog exportName exports).foldl (setBoolInBounds false)
    ((List.range prog.blocks.size).foldl (markStep prog)
      (Array.replicate prog.blocks.size false)))[b]? = some false
  apply foldl_setBool_mem
  · exact hexcl
  · rw [foldl_markStep_size, Array.size_replicate]; exact hb

/-- General coverage lemma: every non-excluded target in `blockSafepointTargets i blk` receives
a fuel/yield safepoint in `meteredMask`. -/
theorem meteredMask_covers_target (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i b : Nat} {blk : Block}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hb : b < prog.blocks.size) (ht : b ∈ blockSafepointTargets i blk)
    (hnotExcl : b ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[b]? = some true := by
  unfold meteredMask
  dsimp only
  change ((excludedBlocks prog exportName exports).foldl (setBoolInBounds false)
    ((List.range prog.blocks.size).foldl (markStep prog)
      (Array.replicate prog.blocks.size false)))[b]? = some true
  rw [foldl_setBool_not_mem false _ _ b hnotExcl]
  exact foldl_markStep_sets prog (List.range prog.blocks.size)
    (Array.replicate prog.blocks.size false) i b blk
    (List.mem_range.mpr hi) hblk ht (by simp [hb])

/-- Every internal `Instr.call` outside `excludedBlocks` lands on a fuel/yield safepoint. -/
theorem meteredMask_covers_call (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block} {t : BlockId}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hcall : Instr.call t ∈ blk.instructions.toList)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  unfold blockSafepointTargets
  apply List.mem_append_left
  exact List.mem_filterMap.mpr ⟨Instr.call t, hcall, rfl⟩

/-- Every `Terminator.tailCall` outside `excludedBlocks` lands on a fuel/yield safepoint. -/
theorem meteredMask_covers_tailCall (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block} {t : BlockId}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .tailCall t)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  unfold blockSafepointTargets
  rw [hterm]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Every backward `Terminator.jump` (`t ≤ i`) outside `excludedBlocks` lands on a fuel/yield safepoint. -/
theorem meteredMask_covers_backedge_jump (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block} {t : BlockId}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .jump t) (hback : t.toNat ≤ i)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  simp [blockSafepointTargets, hterm, hback]

/-- Every backward `Terminator.branch` true-edge (`t ≤ i`) outside `excludedBlocks` lands on a
fuel/yield safepoint. -/
theorem meteredMask_covers_backedge_branch_true (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block}
    {p : Op} {args : List Arg} {cond : Condition} {t f : BlockId} {r : Reach}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .branch p args cond t f r) (hback : t.toNat ≤ i)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  simp [blockSafepointTargets, hterm, hback]

/-- Every backward `Terminator.branch` false-edge (`f ≤ i`) outside `excludedBlocks` lands on a
fuel/yield safepoint. -/
theorem meteredMask_covers_backedge_branch_false (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block}
    {p : Op} {args : List Arg} {cond : Condition} {t f : BlockId} {r : Reach}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .branch p args cond t f r) (hback : f.toNat ≤ i)
    (hf : f.toNat < prog.blocks.size)
    (hnotExcl : f.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[f.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk hf _ hnotExcl
  simp [blockSafepointTargets, hterm, hback]

/-! ## Weighted DAG Region Cost Invariants -/

private theorem regionCostStep_size (prog : Program) (mask : Array Bool) (dp : Array Nat) (i : Nat) :
    (regionCostStep prog mask dp i).size = dp.size := by
  unfold regionCostStep
  split
  · rfl
  · split <;> simp

private theorem foldl_regionCostStep_size (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat) :
    (idxs.foldl (regionCostStep prog mask) dp).size = dp.size := by
  induction idxs generalizing dp with
  | nil => rfl
  | cons i is ih => simp [List.foldl_cons, ih, regionCostStep_size]

private theorem regionCostStep_bounds (prog : Program) (mask : Array Bool) (dp : Array Nat)
    (i : Nat) (hdp : ∀ (k c : Nat), dp[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost) :
    ∀ (k c : Nat), (regionCostStep prog mask dp i)[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost := by
  intro k c hk
  unfold regionCostStep at hk
  split at hk
  · exact hdp k c hk
  · split at hk
    · rename_i hlt
      by_cases hki : k = i
      · subst hki
        rw [Array.getElem?_eq_getElem (by simpa using hlt), Array.getElem_set_self] at hk
        cases hk
        exact clampCost_bounds _
      · by_cases hklt : k < dp.size
        · rw [Array.getElem?_eq_getElem (by simpa using hklt),
              Array.getElem_set_ne hlt hklt (Ne.symm hki)] at hk
          cases hk
          exact hdp k dp[k] (Array.getElem?_eq_getElem hklt)
        · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hklt)] at hk
          cases hk
    · exact hdp k c hk

private theorem foldl_regionCostStep_bounds (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat)
    (hdp : ∀ (k c : Nat), dp[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost) :
    ∀ (k c : Nat), (idxs.foldl (regionCostStep prog mask) dp)[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost := by
  induction idxs generalizing dp with
  | nil => exact hdp
  | cons i is ih =>
    simp only [List.foldl_cons]
    exact ih (regionCostStep prog mask dp i) (regionCostStep_bounds prog mask dp i hdp)

private theorem regionCostStep_ne (prog : Program) (mask : Array Bool) (dp : Array Nat)
    (i k : Nat) (hne : k ≠ i) :
    (regionCostStep prog mask dp i)[k]? = dp[k]? := by
  unfold regionCostStep
  split
  · rfl
  · split
    · rename_i hlt
      by_cases hklt : k < dp.size
      · rw [Array.getElem?_eq_getElem (by simpa using hklt),
            Array.getElem?_eq_getElem hklt, Array.getElem_set_ne hlt hklt (Ne.symm hne)]
      · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hklt),
            Array.getElem?_eq_none (Nat.le_of_not_lt hklt)]
    · rfl

private theorem foldl_regionCostStep_not_mem (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat) (k : Nat) (hnot : k ∉ idxs) :
    (idxs.foldl (regionCostStep prog mask) dp)[k]? = dp[k]? := by
  induction idxs generalizing dp with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    have hne : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : k ∉ is := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [ih (regionCostStep prog mask dp i) hnot', regionCostStep_ne prog mask dp i k hne]

private theorem foldl_regionCostStep_ge_blockWeight (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat) (k : Nat) (blk : Block)
    (hnd : idxs.Nodup) (hmem : k ∈ idxs) (hblk : prog.blocks[k]? = some blk)
    (hk : k < dp.size) :
    ∃ c, (idxs.foldl (regionCostStep prog mask) dp)[k]? = some c ∧
      min maxFuelCost (blockWeight blk) ≤ c := by
  induction idxs generalizing dp with
  | nil => cases hmem
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [foldl_regionCostStep_not_mem prog mask is _ k hnd.1]
      unfold regionCostStep
      rw [hblk]
      simp only [hk, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem (by simpa using hk), Array.getElem_set_self]
      exact ⟨_, rfl, clampCost_ge_min (blockWeight_pos blk) (Nat.le_add_right _ _)⟩
    · exact ih (regionCostStep prog mask dp i) hnd.2 htail (by rwa [regionCostStep_size])

/-- Exact size preservation of `regionCosts`. -/
theorem regionCosts_size (prog : Program) (mask : Array Bool) :
    (regionCosts prog mask).size = prog.blocks.size := by
  unfold regionCosts
  rw [foldl_regionCostStep_size, Array.size_replicate]

/-- Every computed weighted DAG cost lies strictly in `[1, maxFuelCost]` (fitting `imm32`
and guaranteeing positive fuel expenditure on every safepoint). -/
theorem regionCosts_bounds (prog : Program) (mask : Array Bool) {k c : Nat}
    (h : (regionCosts prog mask)[k]? = some c) :
    1 ≤ c ∧ c ≤ maxFuelCost := by
  unfold regionCosts at h
  apply foldl_regionCostStep_bounds prog mask (List.range prog.blocks.size).reverse
    (Array.replicate prog.blocks.size 1) _ k c h
  intro j v hj
  by_cases hjlt : j < prog.blocks.size
  · rw [Array.getElem?_eq_getElem (by simpa using hjlt), Array.getElem_replicate] at hj
    cases hj
    unfold maxFuelCost; omega
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hjlt)] at hj
    cases hj

private theorem nodup_reverse_aux {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨nodup_reverse_aux h.2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact h.1 (List.mem_reverse.mp hx)

/-- The DAG cost of every block `k` is at least its own static op-weighted block cost (clamped
to `maxFuelCost`): no safepoint ever undercharges the block it guards. -/
theorem regionCosts_ge_blockWeight (prog : Program) (mask : Array Bool) {k : Nat} {blk : Block}
    (hk : k < prog.blocks.size) (hblk : prog.blocks[k]? = some blk) :
    ∃ c, (regionCosts prog mask)[k]? = some c ∧ min maxFuelCost (blockWeight blk) ≤ c := by
  unfold regionCosts
  apply foldl_regionCostStep_ge_blockWeight prog mask (List.range prog.blocks.size).reverse
    (Array.replicate prog.blocks.size 1) k blk
  · exact nodup_reverse_aux List.nodup_range
  · exact List.mem_reverse.mpr (List.mem_range.mpr hk)
  · exact hblk
  · simpa using hk

/-! ## Multi-Slab Refill Site Soundness -/

/-- Soundness of `findSlabRefillSites`: every returned multi-slab refill site refers to distinct
in-bounds blocks `blockA ≠ blockB` in `prog` where `blockA` passes `matchIdempotentBumpBlock?`,
`blockB` has unique in-degree `1` and an empty instruction body, and `blockB`'s terminator is a
`.cmp` branch whose OOM edge targets `failHeap`. -/
theorem findSlabRefillSites_valid (prog : Program) {failHeap : BlockId}
    {sites : List SlabRefillSite} {s : SlabRefillSite}
    (hfind : findSlabRefillSites prog = some (failHeap, sites))
    (hmem : s ∈ sites) :
    s.blockA < prog.blocks.size ∧
    s.blockB < prog.blocks.size ∧
    s.blockB ≠ s.blockA ∧
    (blockInDegrees prog)[s.blockB]?.getD 0 = 1 ∧
    ∃ blkA blkB,
      prog.blocks[s.blockA]? = some blkA ∧
      prog.blocks[s.blockB]? = some blkB ∧
      matchIdempotentBumpBlock? failHeap blkA = some s.blockB ∧
      blkB.instructions.isEmpty = true := by
  unfold findSlabRefillSites at hfind
  cases hfh : failHeapBlock? prog with
  | none => rw [hfh] at hfind; cases hfind
  | some fh =>
    rw [hfh] at hfind
    injection hfind with hpair
    cases hpair
    rcases List.mem_filterMap.mp hmem with ⟨aIdx, haRange, haSome⟩
    have haLt : aIdx < prog.blocks.size := List.mem_range.mp haRange
    cases hA : prog.blocks[aIdx]? with
    | none => rw [hA] at haSome; cases haSome
    | some blkA =>
      rw [hA] at haSome; dsimp only at haSome
      cases hMatch : matchIdempotentBumpBlock? failHeap blkA with
      | none => rw [hMatch] at haSome; cases haSome
      | some bIdx =>
        rw [hMatch] at haSome; dsimp only at haSome
        split at haSome
        · cases haSome
        · rename_i hNeDeg
          cases hB : prog.blocks[bIdx]? with
          | none => rw [hB] at haSome; cases haSome
          | some blkB =>
            rw [hB] at haSome; dsimp only at haSome
            split at haSome
            · cases haSome
            · rename_i hEmpty
              cases hTerm : blkB.terminator with
              | jump _ => rw [hTerm] at haSome; cases haSome
              | tailCall _ => rw [hTerm] at haSome; cases haSome
              | ret => rw [hTerm] at haSome; cases haSome
              | branch cmpOp args condB tB fB reach =>
                rw [hTerm] at haSome; dsimp only at haSome
                split at haSome
                · cases haSome
                · split at haSome
                  · cases haSome
                    have hbLt : bIdx < prog.blocks.size := by
                      cases hlt : decide (bIdx < prog.blocks.size)
                      · exfalso
                        rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hB
                        cases hB
                      · exact of_decide_eq_true hlt
                    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hNeDeg
                    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hEmpty
                    exact ⟨haLt, hbLt, hNeDeg.1, hNeDeg.2, blkA, blkB, hA, hB, hMatch, hEmpty⟩
                  · split at haSome
                    · cases haSome
                      have hbLt : bIdx < prog.blocks.size := by
                        cases hlt : decide (bIdx < prog.blocks.size)
                        · exfalso
                          rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hB
                          cases hB
                        · exact of_decide_eq_true hlt
                      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hNeDeg
                      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hEmpty
                      exact ⟨haLt, hbLt, hNeDeg.1, hNeDeg.2, blkA, blkB, hA, hB, hMatch, hEmpty⟩
                    · cases haSome

end IxCC.X86.FuelSafepoint
