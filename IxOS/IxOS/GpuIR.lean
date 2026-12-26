/-!
# Portable Content-Addressed SIMT Compute Kernel IR (`IxOS.GpuIR`)

Specifies, validates, encodes/decodes, and gives pure deterministic reference semantics for
the canonical `"IXGP"` v1 SIMT compute kernel bytecode shared across IxOS GPU backends
(`IxOS.GpuSpirv`, `IxOS.GpuPtx`, `IxOS.GpuAmd`, and the native C driver).

## Canonical `"IXGP"` v1 Binary Wire Layout (Little-Endian)

Header (16 bytes):
- Bytes `0..3`:  Magic ASCII `"IXGP"` (`0x49, 0x58, 0x47, 0x50`)
- Byte  `4`:     Version = `1`
- Byte  `5`:     `numRegs` (`1 .. 32`)
- Byte  `6`:     `numBindings` (`1 .. 16`)
- Byte  `7`:     `numPushConsts` (`0 .. 8`)
- Bytes `8..9`:  `wgSizeX` (`UInt16` LE, `1 .. 1024`)
- Bytes `10..11`: `numInstrs` (`UInt16` LE, `0 .. 512`)
- Bytes `12..15`: `bindingRwMask` (`UInt32` LE; bit `i` = 1 iff binding `i` is RW, bits `>= numBindings` must be 0)

Instructions (`numInstrs * 8` bytes starting at offset 16):
Each instruction is 8 bytes: `[op: u8, dst: u8, a: u8, b: u8, imm: u32_le]`.
Total encoded byte length is `16 + 8 * numInstrs`.

## Verified Properties (Standard Axioms Only)

- `encodeKernel_size`: `(encodeKernel k).size = 16 + 8 * k.instrs.length`.
- `decodeOp_encodeOp` / `decodeKernel_encodeKernel`: canonical lossless wire roundtrip.
- `validateKernel_ro_immutable`: statically validated kernels never mutate read-only buffers.
- `execGrid_preserves_buf_count` / `execGrid_preserves_buf_lengths`: execution preserves
  buffer count and per-buffer element lengths.
-/

set_option autoImplicit false

namespace IxOS.GpuIR

/-! ## 1. Format Constants & Limits -/

def magicByte0 : UInt8 := 0x49 -- 'I'
def magicByte1 : UInt8 := 0x58 -- 'X'
def magicByte2 : UInt8 := 0x47 -- 'G'
def magicByte3 : UInt8 := 0x50 -- 'P'

def formatVersion : UInt8 := 1

def headerBytes : Nat := 16
def instrBytes : Nat := 8

def maxRegs : UInt8 := 32
def maxBindings : UInt8 := 16
def maxPushConsts : UInt8 := 8
def maxWgSizeX : UInt16 := 1024
def maxInstrs : Nat := 512

/-! ## 2. IR Instruction Set & Kernel Structure -/

/-- The 22 SIMT compute kernel instructions of `"IXGP"` v1. -/
inductive GpuOp where
  | nop
  | constU32      (dst : UInt8) (imm : UInt32)
  | getGlobalIdX  (dst : UInt8)
  | getLocalIdX   (dst : UInt8)
  | getGroupIdX   (dst : UInt8)
  | getGridSizeX  (dst : UInt8)
  | loadPushConst (dst : UInt8) (idx : UInt8)
  | addU32        (dst a b : UInt8)
  | subU32        (dst a b : UInt8)
  | mulLoU32      (dst a b : UInt8)
  | mulHiU32      (dst a b : UInt8)
  | andU32        (dst a b : UInt8)
  | orU32         (dst a b : UInt8)
  | xorU32        (dst a b : UInt8)
  | shlU32        (dst a b : UInt8)
  | shrU32        (dst a b : UInt8)
  | cmpLtU32      (dst a b : UInt8)
  | cmpEqU32      (dst a b : UInt8)
  | selectU32     (dst a b cond : UInt8)
  | loadU32       (dst binding idxReg : UInt8)
  | storeU32      (binding idxReg valReg : UInt8)
  | guardLt       (a b : UInt8)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A portable `"IXGP"` v1 SIMT compute kernel. -/
structure GpuKernel where
  numRegs       : UInt8
  numBindings   : UInt8
  numPushConsts : UInt8
  wgSizeX       : UInt16
  bindingRwMask : UInt32
  instrs        : List GpuOp
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## 3. Static Kernel Validator -/

/-- Returns `true` iff storage binding `b` is marked read-write in `mask`. -/
def bindingIsRw (mask : UInt32) (b : UInt8) : Bool :=
  decide (b < 32) && (((mask >>> b.toUInt32) &&& 1) != 0)

/-- Validates a single instruction against kernel register, binding, push-constant,
and read-write capability bounds. -/
def validateOp (k : GpuKernel) (op : GpuOp) : Bool :=
  match op with
  | .nop => true
  | .constU32 dst _ => decide (dst < k.numRegs)
  | .getGlobalIdX dst => decide (dst < k.numRegs)
  | .getLocalIdX dst => decide (dst < k.numRegs)
  | .getGroupIdX dst => decide (dst < k.numRegs)
  | .getGridSizeX dst => decide (dst < k.numRegs)
  | .loadPushConst dst idx => decide (dst < k.numRegs) && decide (idx < k.numPushConsts)
  | .addU32 dst a b
  | .subU32 dst a b
  | .mulLoU32 dst a b
  | .mulHiU32 dst a b
  | .andU32 dst a b
  | .orU32 dst a b
  | .xorU32 dst a b
  | .shlU32 dst a b
  | .shrU32 dst a b
  | .cmpLtU32 dst a b
  | .cmpEqU32 dst a b =>
    decide (dst < k.numRegs) && decide (a < k.numRegs) && decide (b < k.numRegs)
  | .selectU32 dst a b cond =>
    decide (dst < k.numRegs) && decide (a < k.numRegs) &&
    decide (b < k.numRegs) && decide (cond < k.numRegs)
  | .loadU32 dst binding idxReg =>
    decide (dst < k.numRegs) && decide (binding < k.numBindings) && decide (idxReg < k.numRegs)
  | .storeU32 binding idxReg valReg =>
    decide (binding < k.numBindings) && bindingIsRw k.bindingRwMask binding &&
    decide (idxReg < k.numRegs) && decide (valReg < k.numRegs)
  | .guardLt a b =>
    decide (a < k.numRegs) && decide (b < k.numRegs)

/-- Statically validates kernel header bounds, read-write mask hygiene, and every instruction. -/
def validateKernel (k : GpuKernel) : Bool :=
  decide (1 ≤ k.numRegs) && decide (k.numRegs ≤ maxRegs) &&
  decide (1 ≤ k.numBindings) && decide (k.numBindings ≤ maxBindings) &&
  decide (k.numPushConsts ≤ maxPushConsts) &&
  decide (1 ≤ k.wgSizeX) && decide (k.wgSizeX ≤ maxWgSizeX) &&
  decide (k.instrs.length ≤ maxInstrs) &&
  ((k.bindingRwMask >>> k.numBindings.toUInt32) == 0) &&
  k.instrs.all (validateOp k)

/-! ## 4. Canonical Little-Endian Codec (`encodeKernel` / `decodeKernel`) -/

def putU16LE (v : UInt16) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256)
  , UInt8.ofNat ((v.toNat / 256) % 256) ]

def putU32LE (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256)
  , UInt8.ofNat ((v.toNat / 256) % 256)
  , UInt8.ofNat ((v.toNat / 65536) % 256)
  , UInt8.ofNat ((v.toNat / 16777216) % 256) ]

def getU16LE : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: rest =>
    some (UInt16.ofNat (b0.toNat + 256 * b1.toNat), rest)
  | _ => none

def getU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat), rest)
  | _ => none

/-- Encodes a single `GpuOp` into its canonical 8-byte little-endian representation. -/
def encodeOpBytes (op : GpuOp) : List UInt8 :=
  match op with
  | .nop                         => [0x00, 0, 0, 0] ++ putU32LE 0
  | .constU32 dst imm            => [0x01, dst, 0, 0] ++ putU32LE imm
  | .getGlobalIdX dst            => [0x02, dst, 0, 0] ++ putU32LE 0
  | .getLocalIdX dst             => [0x03, dst, 0, 0] ++ putU32LE 0
  | .getGroupIdX dst             => [0x04, dst, 0, 0] ++ putU32LE 0
  | .getGridSizeX dst            => [0x05, dst, 0, 0] ++ putU32LE 0
  | .loadPushConst dst idx       => [0x06, dst, idx, 0] ++ putU32LE 0
  | .addU32 dst a b              => [0x10, dst, a, b] ++ putU32LE 0
  | .subU32 dst a b              => [0x11, dst, a, b] ++ putU32LE 0
  | .mulLoU32 dst a b            => [0x12, dst, a, b] ++ putU32LE 0
  | .mulHiU32 dst a b            => [0x13, dst, a, b] ++ putU32LE 0
  | .andU32 dst a b              => [0x14, dst, a, b] ++ putU32LE 0
  | .orU32 dst a b               => [0x15, dst, a, b] ++ putU32LE 0
  | .xorU32 dst a b              => [0x16, dst, a, b] ++ putU32LE 0
  | .shlU32 dst a b              => [0x17, dst, a, b] ++ putU32LE 0
  | .shrU32 dst a b              => [0x18, dst, a, b] ++ putU32LE 0
  | .cmpLtU32 dst a b            => [0x19, dst, a, b] ++ putU32LE 0
  | .cmpEqU32 dst a b            => [0x1A, dst, a, b] ++ putU32LE 0
  | .selectU32 dst a b cond      => [0x1B, dst, a, b] ++ putU32LE cond.toUInt32
  | .loadU32 dst binding idxReg  => [0x20, dst, binding, idxReg] ++ putU32LE 0
  | .storeU32 binding idxReg val => [0x21, binding, idxReg, val] ++ putU32LE 0
  | .guardLt a b                 => [0x30, 0, a, b] ++ putU32LE 0

/-- Decodes a single 8-byte instruction from the head of a byte list, rejecting
unknown opcodes and any non-zero reserved bytes. -/
def decodeOpFrom (bs : List UInt8) : Option (GpuOp × List UInt8) :=
  match bs with
  | op :: dst :: a :: b :: rest =>
    match getU32LE rest with
    | none => none
    | some (imm, tail) =>
      match op with
      | 0x00 => if dst == 0 && a == 0 && b == 0 && imm == 0 then some (.nop, tail) else none
      | 0x01 => if a == 0 && b == 0 then some (.constU32 dst imm, tail) else none
      | 0x02 => if a == 0 && b == 0 && imm == 0 then some (.getGlobalIdX dst, tail) else none
      | 0x03 => if a == 0 && b == 0 && imm == 0 then some (.getLocalIdX dst, tail) else none
      | 0x04 => if a == 0 && b == 0 && imm == 0 then some (.getGroupIdX dst, tail) else none
      | 0x05 => if a == 0 && b == 0 && imm == 0 then some (.getGridSizeX dst, tail) else none
      | 0x06 => if b == 0 && imm == 0 then some (.loadPushConst dst a, tail) else none
      | 0x10 => if imm == 0 then some (.addU32 dst a b, tail) else none
      | 0x11 => if imm == 0 then some (.subU32 dst a b, tail) else none
      | 0x12 => if imm == 0 then some (.mulLoU32 dst a b, tail) else none
      | 0x13 => if imm == 0 then some (.mulHiU32 dst a b, tail) else none
      | 0x14 => if imm == 0 then some (.andU32 dst a b, tail) else none
      | 0x15 => if imm == 0 then some (.orU32 dst a b, tail) else none
      | 0x16 => if imm == 0 then some (.xorU32 dst a b, tail) else none
      | 0x17 => if imm == 0 then some (.shlU32 dst a b, tail) else none
      | 0x18 => if imm == 0 then some (.shrU32 dst a b, tail) else none
      | 0x19 => if imm == 0 then some (.cmpLtU32 dst a b, tail) else none
      | 0x1A => if imm == 0 then some (.cmpEqU32 dst a b, tail) else none
      | 0x1B => if decide (imm < 256) then some (.selectU32 dst a b imm.toUInt8, tail) else none
      | 0x20 => if imm == 0 then some (.loadU32 dst a b, tail) else none
      | 0x21 => if imm == 0 then some (.storeU32 dst a b, tail) else none
      | 0x30 => if dst == 0 && imm == 0 then some (.guardLt a b, tail) else none
      | _ => none
  | _ => none

/-- Decodes an exact 8-byte slice into a single `GpuOp`. -/
def decodeOp (bs : List UInt8) : Option GpuOp :=
  match decodeOpFrom bs with
  | some (op, []) => some op
  | _ => none

/-- Tail-recursive O(n) encoder for a reversed list of instructions. -/
def encodeOpsAux (revOps : List GpuOp) (acc : List UInt8) : List UInt8 :=
  match revOps with
  | [] => acc
  | op :: rest => encodeOpsAux rest (encodeOpBytes op ++ acc)

def encodeOpsBytes (ops : List GpuOp) : List UInt8 :=
  encodeOpsAux ops.reverse []

/-- Tail-recursive O(n) decoder for exactly `n` instructions. -/
def decodeOpsAux (n : Nat) (bs : List UInt8) (accRev : List GpuOp) :
    Option (List GpuOp × List UInt8) :=
  match n with
  | 0 => some (accRev.reverse, bs)
  | n' + 1 =>
    match decodeOpFrom bs with
    | none => none
    | some (op, rest) => decodeOpsAux n' rest (op :: accRev)

def encodeKernelBytes (k : GpuKernel) : List UInt8 :=
  [ magicByte0, magicByte1, magicByte2, magicByte3
  , formatVersion
  , k.numRegs
  , k.numBindings
  , k.numPushConsts ] ++
  putU16LE k.wgSizeX ++
  putU16LE (UInt16.ofNat k.instrs.length) ++
  putU32LE k.bindingRwMask ++
  encodeOpsBytes k.instrs

/-- Encodes a `GpuKernel` into its canonical `"IXGP"` v1 `ByteArray`. -/
def encodeKernel (k : GpuKernel) : ByteArray :=
  ByteArray.mk (encodeKernelBytes k).toArray

/-- Decodes a canonical `"IXGP"` v1 `ByteArray`, verifying magic, version,
exact byte length (`16 + 8 * numInstrs`), opcodes, and zero reserved bytes. -/
def decodeKernel (bs : ByteArray) : Option GpuKernel :=
  match bs.data.toList with
  | m0 :: m1 :: m2 :: m3 :: ver :: nRegs :: nBinds :: nPush :: r0 =>
    if m0 == magicByte0 && m1 == magicByte1 && m2 == magicByte2 && m3 == magicByte3 &&
       ver == formatVersion then
      match getU16LE r0 with
      | none => none
      | some (wgX, r1) =>
        match getU16LE r1 with
        | none => none
        | some (nInstrs, r2) =>
          if bs.size == headerBytes + instrBytes * nInstrs.toNat then
            match getU32LE r2 with
            | none => none
            | some (rwMask, r3) =>
              match decodeOpsAux nInstrs.toNat r3 [] with
              | some (ops, []) =>
                some { numRegs       := nRegs
                     , numBindings   := nBinds
                     , numPushConsts := nPush
                     , wgSizeX       := wgX
                     , bindingRwMask := rwMask
                     , instrs        := ops }
              | _ => none
          else
            none
    else
      none
  | _ => none

/-! ## 5. Pure Deterministic Reference Semantics -/

/-- List of `UInt32` storage buffers, indexed by `binding.toNat`. -/
abbrev GpuMem := List (List UInt32)

def getReg (regs : List UInt32) (r : UInt8) : UInt32 :=
  (regs[r.toNat]?).getD 0

def setReg (regs : List UInt32) (r : UInt8) (v : UInt32) : List UInt32 :=
  regs.set r.toNat v

def getPush (push : List UInt32) (idx : UInt8) : UInt32 :=
  (push[idx.toNat]?).getD 0

def loadMem (mem : GpuMem) (binding : UInt8) (idx : UInt32) : UInt32 :=
  match mem[binding.toNat]? with
  | none => 0
  | some buf => (buf[idx.toNat]?).getD 0

def storeMem (mem : GpuMem) (binding : UInt8) (idx : UInt32) (val : UInt32) : GpuMem :=
  match mem[binding.toNat]? with
  | none => mem
  | some buf =>
    if idx.toNat < buf.length then
      mem.set binding.toNat (buf.set idx.toNat val)
    else
      mem

/-- Executes a single non-guard instruction on `(regs, mem)`. -/
def execNonGuardOp (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (regs : List UInt32) (mem : GpuMem) (op : GpuOp) : List UInt32 × GpuMem :=
  match op with
  | .nop => (regs, mem)
  | .constU32 dst imm => (setReg regs dst imm, mem)
  | .getGlobalIdX dst => (setReg regs dst gidX, mem)
  | .getLocalIdX dst => (setReg regs dst lidX, mem)
  | .getGroupIdX dst => (setReg regs dst grpX, mem)
  | .getGridSizeX dst => (setReg regs dst gridX, mem)
  | .loadPushConst dst idx => (setReg regs dst (getPush push idx), mem)
  | .addU32 dst a b =>
    (setReg regs dst (getReg regs a + getReg regs b), mem)
  | .subU32 dst a b =>
    (setReg regs dst (getReg regs a - getReg regs b), mem)
  | .mulLoU32 dst a b =>
    (setReg regs dst (getReg regs a * getReg regs b), mem)
  | .mulHiU32 dst a b =>
    let prod : UInt64 := (getReg regs a).toUInt64 * (getReg regs b).toUInt64
    (setReg regs dst (prod >>> 32).toUInt32, mem)
  | .andU32 dst a b =>
    (setReg regs dst (getReg regs a &&& getReg regs b), mem)
  | .orU32 dst a b =>
    (setReg regs dst (getReg regs a ||| getReg regs b), mem)
  | .xorU32 dst a b =>
    (setReg regs dst (getReg regs a ^^^ getReg regs b), mem)
  | .shlU32 dst a b =>
    (setReg regs dst (getReg regs a <<< (getReg regs b &&& 31)), mem)
  | .shrU32 dst a b =>
    (setReg regs dst (getReg regs a >>> (getReg regs b &&& 31)), mem)
  | .cmpLtU32 dst a b =>
    (setReg regs dst (if getReg regs a < getReg regs b then 1 else 0), mem)
  | .cmpEqU32 dst a b =>
    (setReg regs dst (if getReg regs a == getReg regs b then 1 else 0), mem)
  | .selectU32 dst a b cond =>
    (setReg regs dst (if getReg regs cond != 0 then getReg regs a else getReg regs b), mem)
  | .loadU32 dst binding idxReg =>
    (setReg regs dst (loadMem mem binding (getReg regs idxReg)), mem)
  | .storeU32 binding idxReg valReg =>
    (regs, storeMem mem binding (getReg regs idxReg) (getReg regs valReg))
  | .guardLt _ _ => (regs, mem)

/-- Executes an instruction list for a single SIMT lane until completion or `guardLt` halt. -/
def execOps (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (regs : List UInt32) (mem : GpuMem) : List GpuOp → GpuMem
  | [] => mem
  | op :: rest =>
    match op with
    | .guardLt a b =>
      if getReg regs a < getReg regs b then
        execOps gridX gidX lidX grpX push regs mem rest
      else
        mem
    | _ =>
      let (regs', mem') := execNonGuardOp gridX gidX lidX grpX push regs mem op
      execOps gridX gidX lidX grpX push regs' mem' rest

/-- Executes a single SIMT lane `gidX` of kernel `k`. -/
def execLane (k : GpuKernel) (gridX gidX : UInt32) (push : List UInt32) (mem : GpuMem) : GpuMem :=
  let wg := k.wgSizeX.toNat
  let lidX : UInt32 := if wg > 0 then UInt32.ofNat (gidX.toNat % wg) else 0
  let grpX : UInt32 := if wg > 0 then UInt32.ofNat (gidX.toNat / wg) else 0
  let regs : List UInt32 := List.replicate k.numRegs.toNat 0
  execOps gridX gidX lidX grpX push regs mem k.instrs

/-- Tail-recursive grid driver running lanes `cur, cur + 1, ..., cur + rem - 1`. -/
def execGridAux (k : GpuKernel) (gridX : UInt32) (push : List UInt32)
    (cur : Nat) (rem : Nat) (mem : GpuMem) : GpuMem :=
  match rem with
  | 0 => mem
  | rem' + 1 =>
    let mem' := execLane k gridX (UInt32.ofNat cur) push mem
    execGridAux k gridX push (cur + 1) rem' mem'

/-- Executes `gridX` SIMT lanes (`gidX = 0 .. gridX - 1`) sequentially, updating `mem`. -/
def execGrid (k : GpuKernel) (gridX : Nat) (push : List UInt32) (mem : GpuMem) : GpuMem :=
  execGridAux k (UInt32.ofNat gridX) push 0 gridX mem

/-! ## 6. Prebuilt Standard Kernels & Adversarial Fixture -/

/-- `out[i] = a[i] + b[i]` (bindings: 0=RO `a`, 1=RO `b`, 2=RW `out`; push0=`N`). -/
def vecAddKernel : GpuKernel :=
  { numRegs       := 5
  , numBindings   := 3
  , numPushConsts := 1
  , wgSizeX       := 64
  , bindingRwMask := 0x4
  , instrs        :=
      [ .getGlobalIdX 0
      , .loadPushConst 1 0
      , .guardLt 0 1
      , .loadU32 2 0 0
      , .loadU32 3 1 0
      , .addU32 4 2 3
      , .storeU32 2 0 4 ] }

/-- `out[i] = alpha * x[i] + y[i]` (bindings: 0=RO `x`, 1=RO `y`, 2=RW `out`; push0=`N`, push1=`alpha`). -/
def saxpyKernel : GpuKernel :=
  { numRegs       := 7
  , numBindings   := 3
  , numPushConsts := 2
  , wgSizeX       := 64
  , bindingRwMask := 0x4
  , instrs        :=
      [ .getGlobalIdX 0
      , .loadPushConst 1 0
      , .guardLt 0 1
      , .loadPushConst 2 1
      , .loadU32 3 0 0
      , .loadU32 4 1 0
      , .mulLoU32 5 2 3
      , .addU32 6 5 4
      , .storeU32 2 0 6 ] }

/-- BabyBear field prime `P = 15 * 2^27 + 1 = 0x78000001`. -/
def babyBearPrime : UInt32 := 0x78000001

/-- `out[i] = (a[i] + b[i]) mod 0x78000001` for canonical BabyBear inputs `a[i], b[i] < P`
(bindings: 0=RO `a`, 1=RO `b`, 2=RW `out`; push0=`N`). -/
def babyBearAddKernel : GpuKernel :=
  { numRegs       := 9
  , numBindings   := 3
  , numPushConsts := 1
  , wgSizeX       := 64
  , bindingRwMask := 0x4
  , instrs        :=
      [ .getGlobalIdX 0
      , .loadPushConst 1 0
      , .guardLt 0 1
      , .loadU32 2 0 0
      , .loadU32 3 1 0
      , .addU32 4 2 3
      , .constU32 5 babyBearPrime
      , .subU32 6 4 5
      , .cmpLtU32 7 4 5
      , .selectU32 8 4 6 7
      , .storeU32 2 0 8 ] }

/-- Adversarial kernel fixture: attempts to write to read-only binding `0`
(`bindingRwMask = 0x2` allows writing only binding `1`). Rejected by `validateKernel`. -/
def badRoWriteKernel : GpuKernel :=
  { numRegs       := 2
  , numBindings   := 2
  , numPushConsts := 0
  , wgSizeX       := 64
  , bindingRwMask := 0x2
  , instrs        :=
      [ .getGlobalIdX 0
      , .constU32 1 0xDEADBEEF
      , .storeU32 0 0 1 ] }

/-! ## 7. Machine-Checked Proofs -/

private theorem getU16LE_putU16LE (v : UInt16) (rest : List UInt8) :
    getU16LE (putU16LE v ++ rest) = some (v, rest) := by
  simp only [putU16LE, List.cons_append, List.nil_append, getU16LE]
  congr 1; congr 1
  apply UInt16.toNat_inj.mp
  have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  simp only [UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem getU32LE_putU32LE (v : UInt32) (rest : List UInt8) :
    getU32LE (putU32LE v ++ rest) = some (v, rest) := by
  simp only [putU32LE, List.cons_append, List.nil_append, getU32LE]
  congr 1; congr 1
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  simp only [UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 65536 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 < 256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem encodeOpBytes_length (op : GpuOp) : (encodeOpBytes op).length = 8 := by
  cases op <;> rfl

private theorem encodeOpsAux_eq (revOps : List GpuOp) (acc : List UInt8) :
    encodeOpsAux revOps acc = revOps.reverse.flatMap encodeOpBytes ++ acc := by
  induction revOps generalizing acc with
  | nil => simp [encodeOpsAux]
  | cons op rest ih =>
    simp only [encodeOpsAux, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem encodeOpsBytes_eq (ops : List GpuOp) :
    encodeOpsBytes ops = ops.flatMap encodeOpBytes := by
  simp [encodeOpsBytes, encodeOpsAux_eq]

private theorem encodeOpsBytes_length (ops : List GpuOp) :
    (encodeOpsBytes ops).length = 8 * ops.length := by
  rw [encodeOpsBytes_eq]
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.flatMap_cons, List.length_append, encodeOpBytes_length, ih, List.length_cons]
    omega

theorem encodeKernel_size (k : GpuKernel) :
    (encodeKernel k).size = 16 + 8 * k.instrs.length := by
  simp only [encodeKernel, ByteArray.size, List.size_toArray, encodeKernelBytes,
    List.length_append, List.length_cons, List.length_nil, putU16LE, putU32LE,
    encodeOpsBytes_length]

private theorem decodeOpFrom_encodeOpBytes (op : GpuOp) (rest : List UInt8) :
    decodeOpFrom (encodeOpBytes op ++ rest) = some (op, rest) := by
  cases op with
  | selectU32 dst a b cond =>
    unfold encodeOpBytes decodeOpFrom
    simp only [List.cons_append, List.nil_append, getU32LE_putU32LE]
    have hlt : cond.toUInt32 < 256 := by
      have hc : cond.toNat < 256 := cond.toBitVec.isLt
      exact hc
    have hrt : cond.toUInt32.toUInt8 = cond := by
      apply UInt8.toNat_inj.mp
      simp
    simp [hlt, hrt]
  | _ =>
    unfold encodeOpBytes decodeOpFrom
    simp [getU32LE_putU32LE]

theorem decodeOp_encodeOp (op : GpuOp) :
    decodeOp (encodeOpBytes op) = some op := by
  unfold decodeOp
  have h := decodeOpFrom_encodeOpBytes op []
  rw [List.append_nil] at h
  rw [h]

private theorem decodeOpsAux_encodeOps (ops : List GpuOp) (rest : List UInt8) (accRev : List GpuOp) :
    decodeOpsAux ops.length (ops.flatMap encodeOpBytes ++ rest) accRev =
      some (accRev.reverse ++ ops, rest) := by
  induction ops generalizing accRev with
  | nil =>
    simp [decodeOpsAux]
  | cons op tail ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeOpsAux,
      decodeOpFrom_encodeOpBytes]
    rw [ih (op :: accRev)]
    simp

theorem decodeKernel_encodeKernel_of_lt (k : GpuKernel) (hlen : k.instrs.length < 65536) :
    decodeKernel (encodeKernel k) = some k := by
  unfold decodeKernel
  have hsize : (encodeKernel k).size = 16 + 8 * k.instrs.length := encodeKernel_size k
  have hdata : (encodeKernel k).data.toList = encodeKernelBytes k := by
    simp [encodeKernel]
  rw [hdata]
  unfold encodeKernelBytes
  simp only [List.append_assoc, List.cons_append, List.nil_append, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, getU16LE_putU16LE]
  have hlen16 : (UInt16.ofNat k.instrs.length).toNat = k.instrs.length := by
    simp only [UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt hlen
  rw [hsize, hlen16]
  simp only [headerBytes, instrBytes, beq_self_eq_true, ↓reduceIte, getU32LE_putU32LE]
  rw [encodeOpsBytes_eq]
  have hdec := decodeOpsAux_encodeOps k.instrs [] []
  rw [List.append_nil, List.reverse_nil, List.nil_append] at hdec
  rw [hdec]

theorem decodeKernel_encodeKernel (k : GpuKernel) (h : validateKernel k = true) :
    decodeKernel (encodeKernel k) = some k := by
  apply decodeKernel_encodeKernel_of_lt
  unfold validateKernel at h
  simp only [Bool.and_eq_true, maxInstrs] at h
  have hle : k.instrs.length ≤ 512 := of_decide_eq_true h.1.1.2
  omega

/-! ### Memory & Read-Only Buffer Immutability Proofs -/

private theorem storeMem_length (mem : GpuMem) (binding : UInt8) (idx val : UInt32) :
    (storeMem mem binding idx val).length = mem.length := by
  unfold storeMem
  cases h : mem[binding.toNat]? with
  | none => rfl
  | some buf =>
    dsimp only
    split <;> simp

private theorem storeMem_buf_lengths (mem : GpuMem) (binding : UInt8) (idx val : UInt32) (b : Nat) :
    ((storeMem mem binding idx val)[b]?).map List.length = (mem[b]?).map List.length := by
  unfold storeMem
  cases h : mem[binding.toNat]? with
  | none => rfl
  | some buf =>
    dsimp only
    split
    · by_cases hEq : b = binding.toNat
      · subst hEq
        have hlt : binding.toNat < mem.length := by
          cases Decidable.em (binding.toNat < mem.length) with
          | inl h1 => exact h1
          | inr h1 =>
            have hge : mem.length ≤ binding.toNat := Nat.le_of_not_lt h1
            rw [List.getElem?_eq_none hge] at h
            cases h
        simp [List.getElem?_set_self hlt, h]
      · simp [List.getElem?_set_ne (Ne.symm hEq)]
    · rfl

private theorem storeMem_getElem?_ne (mem : GpuMem) (binding : UInt8) (idx val : UInt32)
    (b : Nat) (hne : b ≠ binding.toNat) :
    (storeMem mem binding idx val)[b]? = mem[b]? := by
  unfold storeMem
  cases h : mem[binding.toNat]? with
  | none => rfl
  | some buf =>
    dsimp only
    split
    · exact List.getElem?_set_ne (Ne.symm hne)
    · rfl

private theorem execNonGuardOp_length (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (regs : List UInt32) (mem : GpuMem) (op : GpuOp) :
    (execNonGuardOp gridX gidX lidX grpX push regs mem op).2.length = mem.length := by
  cases op <;> simp [execNonGuardOp, storeMem_length]

private theorem execNonGuardOp_buf_lengths (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (regs : List UInt32) (mem : GpuMem) (op : GpuOp) (b : Nat) :
    ((execNonGuardOp gridX gidX lidX grpX push regs mem op).2[b]?).map List.length =
      (mem[b]?).map List.length := by
  cases op <;> simp [execNonGuardOp, storeMem_buf_lengths]

private theorem execOps_preserves_buf_count (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (regs : List UInt32) (mem : GpuMem) (ops : List GpuOp) :
    (execOps gridX gidX lidX grpX push regs mem ops).length = mem.length := by
  induction ops generalizing regs mem with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | guardLt a b =>
      dsimp only [execOps]
      split
      · exact ih regs mem
      · rfl
    | _ =>
      dsimp only [execOps]
      rw [ih]
      exact execNonGuardOp_length gridX gidX lidX grpX push regs mem _

private theorem execOps_preserves_buf_lengths (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (regs : List UInt32) (mem : GpuMem) (ops : List GpuOp) (b : Nat) :
    ((execOps gridX gidX lidX grpX push regs mem ops)[b]?).map List.length =
      (mem[b]?).map List.length := by
  induction ops generalizing regs mem with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | guardLt a b' =>
      dsimp only [execOps]
      split
      · exact ih regs mem
      · rfl
    | _ =>
      dsimp only [execOps]
      rw [ih]
      exact execNonGuardOp_buf_lengths gridX gidX lidX grpX push regs mem _ b

private theorem execGridAux_preserves_buf_count (k : GpuKernel) (gridX : UInt32)
    (push : List UInt32) (cur rem : Nat) (mem : GpuMem) :
    (execGridAux k gridX push cur rem mem).length = mem.length := by
  induction rem generalizing cur mem with
  | zero => rfl
  | succ rem' ih =>
    dsimp only [execGridAux]
    rw [ih]
    exact execOps_preserves_buf_count _ _ _ _ _ _ _ _

theorem execGrid_preserves_buf_count (k : GpuKernel) (gridX : Nat) (push : List UInt32)
    (mem : GpuMem) :
    (execGrid k gridX push mem).length = mem.length :=
  execGridAux_preserves_buf_count k (UInt32.ofNat gridX) push 0 gridX mem

private theorem execGridAux_preserves_buf_lengths (k : GpuKernel) (gridX : UInt32)
    (push : List UInt32) (cur rem : Nat) (mem : GpuMem) (b : Nat) :
    ((execGridAux k gridX push cur rem mem)[b]?).map List.length =
      (mem[b]?).map List.length := by
  induction rem generalizing cur mem with
  | zero => rfl
  | succ rem' ih =>
    dsimp only [execGridAux]
    rw [ih]
    exact execOps_preserves_buf_lengths _ _ _ _ _ _ _ _ b

theorem execGrid_preserves_buf_lengths (k : GpuKernel) (gridX : Nat) (push : List UInt32)
    (mem : GpuMem) :
    ∀ (b : Nat), ((execGrid k gridX push mem)[b]?).map List.length = (mem[b]?).map List.length :=
  fun b => execGridAux_preserves_buf_lengths k (UInt32.ofNat gridX) push 0 gridX mem b

private theorem execNonGuardOp_ro_immutable (k : GpuKernel) (gridX gidX lidX grpX : UInt32)
    (push : List UInt32) (regs : List UInt32) (mem : GpuMem) (op : GpuOp) (b : Nat)
    (hvalid : validateOp k op = true)
    (hro : bindingIsRw k.bindingRwMask (UInt8.ofNat b) = false) :
    (execNonGuardOp gridX gidX lidX grpX push regs mem op).2[b]? = mem[b]? := by
  cases op with
  | storeU32 binding idxReg valReg =>
    dsimp only [execNonGuardOp]
    apply storeMem_getElem?_ne
    intro hEq
    unfold validateOp at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have hrw : bindingIsRw k.bindingRwMask binding = true := hvalid.1.1.2
    have hbindEq : UInt8.ofNat b = binding := by
      rw [hEq]
      simp
    rw [hbindEq] at hro
    rw [hrw] at hro
    cases hro
  | _ => rfl

private theorem execOps_ro_immutable (k : GpuKernel) (gridX gidX lidX grpX : UInt32)
    (push : List UInt32) (regs : List UInt32) (mem : GpuMem) (ops : List GpuOp) (b : Nat)
    (hall : ops.all (validateOp k) = true)
    (hro : bindingIsRw k.bindingRwMask (UInt8.ofNat b) = false) :
    (execOps gridX gidX lidX grpX push regs mem ops)[b]? = mem[b]? := by
  induction ops generalizing regs mem with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases op with
    | guardLt a b' =>
      dsimp only [execOps]
      split
      · exact ih regs mem hall.2
      · rfl
    | _ =>
      dsimp only [execOps]
      rw [ih _ _ hall.2]
      exact execNonGuardOp_ro_immutable k gridX gidX lidX grpX push regs mem _ b hall.1 hro

private theorem execGridAux_ro_immutable (k : GpuKernel) (gridX : UInt32) (push : List UInt32)
    (cur rem : Nat) (mem : GpuMem) (b : Nat)
    (hall : k.instrs.all (validateOp k) = true)
    (hro : bindingIsRw k.bindingRwMask (UInt8.ofNat b) = false) :
    (execGridAux k gridX push cur rem mem)[b]? = mem[b]? := by
  induction rem generalizing cur mem with
  | zero => rfl
  | succ rem' ih =>
    dsimp only [execGridAux]
    rw [ih]
    exact execOps_ro_immutable k _ _ _ _ _ _ _ _ b hall hro

/-- Statically validated kernels never mutate any read-only buffer across an entire grid dispatch. -/
theorem validateKernel_ro_immutable (k : GpuKernel) (gridX : Nat) (push : List UInt32)
    (mem : GpuMem) (b : Nat)
    (hval : validateKernel k = true)
    (_hb : b < mem.length)
    (hro : bindingIsRw k.bindingRwMask (UInt8.ofNat b) = false) :
    (execGrid k gridX push mem)[b]? = mem[b]? := by
  unfold validateKernel at hval
  simp only [Bool.and_eq_true] at hval
  exact execGridAux_ro_immutable k (UInt32.ofNat gridX) push 0 gridX mem b hval.2 hro

/-! ### Standard Kernel & Adversarial Fixture Validation Theorems -/

theorem vecAddKernel_valid : validateKernel vecAddKernel = true := by decide

theorem saxpyKernel_valid : validateKernel saxpyKernel = true := by decide

theorem babyBearAddKernel_valid : validateKernel babyBearAddKernel = true := by decide

theorem badRoWriteKernel_invalid : validateKernel badRoWriteKernel = false := by decide

end IxOS.GpuIR
