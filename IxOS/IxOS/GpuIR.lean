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

/-! ## 8. BabyBear Prime Field & Montgomery Arithmetic Specification -/

/-- Montgomery reduction parameter `μ = -p⁻¹ mod 2³² = 0x77FFFFFF` for BabyBear `p = 0x78000001`. -/
def babyBearMu : UInt32 := 0x77FFFFFF

/-- Montgomery radix `R mod p = 2³² mod 0x78000001 = 0x0FFFFFFE`. -/
def babyBearR : UInt32 := 0x0FFFFFFE

/-- Montgomery conversion constant `R² mod p = 2⁶⁴ mod 0x78000001 = 0x45DDDDE3`. -/
def babyBearR2 : UInt32 := 0x45DDDDE3

/-- Canonical BabyBear modular addition for `a, b < babyBearPrime`. -/
def bbAdd (a b : UInt32) : UInt32 :=
  let s := a + b
  if s < babyBearPrime then s else s - babyBearPrime

/-- Canonical BabyBear modular subtraction for `a, b < babyBearPrime`. -/
def bbSub (a b : UInt32) : UInt32 :=
  if a < b then a + babyBearPrime - b else a - b

/-- 32-bit BabyBear Montgomery reduction `REDC(lo + hi * 2³²)` matching the exact
branch-free `"IXGP"` v1 GPU instruction sequence. -/
def bbMontRedc (lo hi : UInt32) : UInt32 :=
  let q : UInt32 := lo * babyBearMu
  let qpHi : UInt32 := ((q.toUInt64 * babyBearPrime.toUInt64) >>> 32).toUInt32
  let carry : UInt32 := if lo == 0 then 0 else 1
  let t : UInt32 := hi + qpHi + carry
  if t < babyBearPrime then t else t - babyBearPrime

/-- 32-bit BabyBear Montgomery multiplication: computes `a * b * R⁻¹ mod p` for `a, b < p`. -/
def bbMontMul (a b : UInt32) : UInt32 :=
  bbMontRedc (a * b) (((a.toUInt64 * b.toUInt64) >>> 32).toUInt32)

/-- Converts a canonical BabyBear field element `x < p` into Montgomery form `x * R mod p`. -/
def bbToMont (x : UInt32) : UInt32 :=
  bbMontMul x babyBearR2

/-- Converts a Montgomery-form BabyBear element `x < p` back to standard form `x * R⁻¹ mod p`. -/
def bbFromMont (x : UInt32) : UInt32 :=
  bbMontMul x 1

/-- Exact verification of the BabyBear Montgomery parameters `p`, `μ`, `R`, `R²`. -/
theorem babyBear_mont_params_ok :
    (babyBearPrime.toNat * babyBearMu.toNat + 1) % 2^32 = 0 ∧
    2^32 % babyBearPrime.toNat = babyBearR.toNat ∧
    (babyBearR.toNat * babyBearR.toNat) % babyBearPrime.toNat = babyBearR2.toNat := by
  decide

private theorem mulHi_toNat (x y : UInt32) :
    (((x.toUInt64 * y.toUInt64) >>> 32).toUInt32).toNat = (x.toNat * y.toNat) / 2 ^ 32 := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 32 := y.toBitVec.isLt
  have hxyLe : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hxyLt : x.toNat * y.toNat < 2 ^ 64 := by omega
  have hdivLt : (x.toNat * y.toNat) / 2 ^ 32 < 2 ^ 32 := by omega
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    UInt32.toNat_toUInt64]
  change (((x.toNat * y.toNat) % 2 ^ 64) >>> (32 % 64)) % 2 ^ 32 = (x.toNat * y.toNat) / 2 ^ 32
  rw [Nat.mod_eq_of_lt hxyLt]
  have hsh : (x.toNat * y.toNat) >>> (32 % 64) = (x.toNat * y.toNat) / 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
  rw [hsh, Nat.mod_eq_of_lt hdivLt]

private theorem bbCondSub_spec (t : UInt32) (ht2p : t.toNat < 2 * babyBearPrime.toNat) :
    (if t < babyBearPrime then t else t - babyBearPrime).toNat < babyBearPrime.toNat ∧
    ((if t < babyBearPrime then t else t - babyBearPrime).toNat * 2 ^ 32) % babyBearPrime.toNat =
      (t.toNat * 2 ^ 32) % babyBearPrime.toNat := by
  by_cases hlt : t < babyBearPrime
  · simp only [hlt, ↓reduceIte]
    exact ⟨hlt, trivial⟩
  · simp only [hlt, ↓reduceIte]
    have hpLeTNat : babyBearPrime.toNat ≤ t.toNat := Nat.le_of_not_lt hlt
    have hpLeT : babyBearPrime ≤ t := hpLeTNat
    have hsubNat : (t - babyBearPrime).toNat = t.toNat - babyBearPrime.toNat :=
      UInt32.toNat_sub_of_le t babyBearPrime hpLeT
    rw [hsubNat]
    have hsubLt : t.toNat - babyBearPrime.toNat < babyBearPrime.toNat := by omega
    refine ⟨hsubLt, ?_⟩
    have hstep : (t.toNat - babyBearPrime.toNat) * 2 ^ 32 + 2 ^ 32 * babyBearPrime.toNat =
        t.toNat * 2 ^ 32 := by
      have h1 : (t.toNat - babyBearPrime.toNat + babyBearPrime.toNat) * 2 ^ 32 =
          (t.toNat - babyBearPrime.toNat) * 2 ^ 32 + babyBearPrime.toNat * 2 ^ 32 :=
        Nat.add_mul _ _ _
      rw [Nat.sub_add_cancel hpLeTNat, Nat.mul_comm babyBearPrime.toNat (2 ^ 32)] at h1
      exact h1.symm
    calc ((t.toNat - babyBearPrime.toNat) * 2 ^ 32) % babyBearPrime.toNat
        = ((t.toNat - babyBearPrime.toNat) * 2 ^ 32 + 2 ^ 32 * babyBearPrime.toNat) %
            babyBearPrime.toNat := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = (t.toNat * 2 ^ 32) % babyBearPrime.toNat := by rw [hstep]

private theorem bbMontRedc_spec (lo hi : UInt32) (hhi : hi.toNat < babyBearPrime.toNat) :
    (bbMontRedc lo hi).toNat < babyBearPrime.toNat ∧
    ((bbMontRedc lo hi).toNat * 2 ^ 32) % babyBearPrime.toNat =
      (lo.toNat + hi.toNat * 2 ^ 32) % babyBearPrime.toNat := by
  let q : UInt32 := lo * babyBearMu
  let qpHi : UInt32 := ((q.toUInt64 * babyBearPrime.toUInt64) >>> 32).toUInt32
  let carry : UInt32 := if lo == 0 then 0 else 1
  let t : UInt32 := hi + qpHi + carry
  change (if t < babyBearPrime then t else t - babyBearPrime).toNat < babyBearPrime.toNat ∧
    ((if t < babyBearPrime then t else t - babyBearPrime).toNat * 2 ^ 32) % babyBearPrime.toNat =
      (lo.toNat + hi.toNat * 2 ^ 32) % babyBearPrime.toNat
  have hpVal : babyBearPrime.toNat = 2013265921 := by decide
  have hmuVal : babyBearMu.toNat = 2013265919 := by decide
  have hloLt : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
  have hqLt : q.toNat < 2 ^ 32 := q.toBitVec.isLt
  have hqNat : q.toNat = (lo.toNat * babyBearMu.toNat) % 2 ^ 32 := by
    simp [q, UInt32.toNat_mul]
  have hqpHiNat : qpHi.toNat = (q.toNat * babyBearPrime.toNat) / 2 ^ 32 :=
    mulHi_toNat q babyBearPrime
  have hqpHiLt : qpHi.toNat < babyBearPrime.toNat := by
    rw [hqpHiNat]
    have hmul : q.toNat * babyBearPrime.toNat ≤ (2 ^ 32 - 1) * babyBearPrime.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hdivZero : (lo.toNat + q.toNat * babyBearPrime.toNat) % 2 ^ 32 = 0 := by
    rw [hqNat, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hfac : lo.toNat + lo.toNat * babyBearMu.toNat * babyBearPrime.toNat =
        lo.toNat * (1 + babyBearMu.toNat * babyBearPrime.toNat) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    rw [hfac, hmuVal, hpVal]
    have hmul32 : lo.toNat * (1 + 2013265919 * 2013265921) = (lo.toNat * 943718400) * 2 ^ 32 := by
      omega
    rw [hmul32]
    exact Nat.mul_mod_left _ _
  have hcarryBound : carry.toNat ≤ 1 := by
    dsimp [carry]
    split <;> decide
  have hloExact : lo.toNat + q.toNat * babyBearPrime.toNat = (qpHi.toNat + carry.toNat) * 2 ^ 32 := by
    by_cases hloZ : lo == 0
    · have hlo0 : lo.toNat = 0 := by
        have hEq : lo = 0 := eq_of_beq hloZ
        simp [hEq]
      have hq0 : q.toNat = 0 := by rw [hqNat, hlo0]; simp
      have hqp0 : qpHi.toNat = 0 := by rw [hqpHiNat, hq0]; simp
      have hc0 : carry.toNat = 0 := by simp [carry, hloZ]
      rw [hlo0, hq0, hqp0, hc0]
      simp
    · have hloPos : 0 < lo.toNat := by
        cases Nat.eq_zero_or_pos lo.toNat with
        | inl h0 =>
          exfalso
          apply hloZ
          have hEq : lo = 0 := UInt32.toNat_inj.mp h0
          simp [hEq]
        | inr hpos => exact hpos
      have hc1 : carry.toNat = 1 := by simp [carry, hloZ]
      have hqpDecomp : q.toNat * babyBearPrime.toNat =
          qpHi.toNat * 2 ^ 32 + (q.toNat * babyBearPrime.toNat) % 2 ^ 32 := by
        rw [hqpHiNat, Nat.mul_comm _ (2 ^ 32)]
        exact (Nat.div_add_mod _ _).symm
      let r := (q.toNat * babyBearPrime.toNat) % 2 ^ 32
      have hrLt : r < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hsumMod : (lo.toNat + r) % 2 ^ 32 = 0 := by
        have h1 : lo.toNat + q.toNat * babyBearPrime.toNat = (lo.toNat + r) + qpHi.toNat * 2 ^ 32 := by
          omega
        rw [h1, Nat.add_mul_mod_self_right] at hdivZero
        exact hdivZero
      have hsumEq : lo.toNat + r = 2 ^ 32 := by omega
      rw [hc1]
      omega
  have htNat : t.toNat = hi.toNat + qpHi.toNat + carry.toNat := by
    have hsum1Lt : hi.toNat + qpHi.toNat < 2 ^ 32 := by omega
    have hsum2Lt : hi.toNat + qpHi.toNat + carry.toNat < 2 ^ 32 := by omega
    have h1 : (hi + qpHi).toNat = hi.toNat + qpHi.toNat := by
      simp only [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt hsum1Lt
    have h2 : (hi + qpHi + carry).toNat = (hi + qpHi).toNat + carry.toNat := by
      simp only [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt hsum2Lt
    exact h2.trans (by rw [h1])
  have htLt2p : t.toNat < 2 * babyBearPrime.toNat := by omega
  have htMul : t.toNat * 2 ^ 32 =
      lo.toNat + hi.toNat * 2 ^ 32 + q.toNat * babyBearPrime.toNat := by
    rw [htNat]
    have h1 : (hi.toNat + qpHi.toNat + carry.toNat) * 2 ^ 32 =
        hi.toNat * 2 ^ 32 + (qpHi.toNat + carry.toNat) * 2 ^ 32 := by
      rw [Nat.add_assoc, Nat.add_mul]
    rw [h1, ← hloExact, ← Nat.add_assoc, Nat.add_comm (hi.toNat * 2 ^ 32) lo.toNat]
  have hcond := bbCondSub_spec t htLt2p
  refine ⟨hcond.1, ?_⟩
  rw [hcond.2, htMul, Nat.add_mul_mod_self_right]

private theorem bbMontMul_hi_lt (a b : UInt32)
    (ha : a.toNat < babyBearPrime.toNat) (hb : b.toNat < babyBearPrime.toNat) :
    (((a.toUInt64 * b.toUInt64) >>> 32).toUInt32).toNat < babyBearPrime.toNat := by
  rw [mulHi_toNat]
  have hpVal : babyBearPrime.toNat = 2013265921 := by decide
  have hmul : a.toNat * b.toNat ≤ (babyBearPrime.toNat - 1) * (babyBearPrime.toNat - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hpVal] at hmul ⊢
  omega

/-- BabyBear Montgomery multiplication always returns a canonical residue `< babyBearPrime`
for all canonical inputs `a, b < babyBearPrime`. -/
theorem bbMontMul_lt_prime (a b : UInt32)
    (ha : a.toNat < babyBearPrime.toNat) (hb : b.toNat < babyBearPrime.toNat) :
    (bbMontMul a b).toNat < babyBearPrime.toNat :=
  (bbMontRedc_spec (a * b) (((a.toUInt64 * b.toUInt64) >>> 32).toUInt32)
    (bbMontMul_hi_lt a b ha hb)).1

/-- Complete mathematical correctness of 32-bit BabyBear Montgomery multiplication:
for ALL `a, b < 0x78000001`, `(bbMontMul a b) * 2³² ≡ a * b (mod 0x78000001)`. -/
theorem bbMontMul_correct (a b : UInt32)
    (ha : a.toNat < babyBearPrime.toNat) (hb : b.toNat < babyBearPrime.toNat) :
    ((bbMontMul a b).toNat * 2 ^ 32) % babyBearPrime.toNat =
      (a.toNat * b.toNat) % babyBearPrime.toNat := by
  unfold bbMontMul
  have hspec := (bbMontRedc_spec (a * b) (((a.toUInt64 * b.toUInt64) >>> 32).toUInt32)
    (bbMontMul_hi_lt a b ha hb)).2
  rw [hspec]
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := by
    simp [UInt32.toNat_mul]
  have hhi : (((a.toUInt64 * b.toUInt64) >>> 32).toUInt32).toNat = (a.toNat * b.toNat) / 2 ^ 32 :=
    mulHi_toNat a b
  rw [hlo, hhi]
  have hdecomp : (a.toNat * b.toNat) % 2 ^ 32 + ((a.toNat * b.toNat) / 2 ^ 32) * 2 ^ 32 =
      a.toNat * b.toNat := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 32)
  rw [hdecomp]

private theorem bbSub_eq_gpu (u wv : UInt32) :
    (if u < wv then u - wv + babyBearPrime else u - wv) = bbSub u wv := by
  unfold bbSub
  by_cases h : u < wv
  · simp only [h, ↓reduceIte]
    apply UInt32.toNat_inj.mp
    have hu : u.toNat < 2 ^ 32 := u.toBitVec.isLt
    have hw : wv.toNat < 2 ^ 32 := wv.toBitVec.isLt
    have hp : babyBearPrime.toNat < 2 ^ 32 := babyBearPrime.toBitVec.isLt
    simp only [UInt32.toNat_add, UInt32.toNat_sub]
    omega
  · simp only [h, ↓reduceIte]

/-! ## 9. BabyBear Montgomery Multiply & Radix-2 NTT Butterfly GPU Kernels -/

/-- Portable `"IXGP"` v1 kernel computing `out[i] = bbMontMul(a[i], b[i])` for `i < N`
(bindings: `0=RO a[]`, `1=RO b[]`, `2=RW out[]`; push0 = `N`; `wgSizeX = 64`). -/
def babyBearMontMulKernel : GpuKernel :=
  { numRegs       := 19
  , numBindings   := 3
  , numPushConsts := 1
  , wgSizeX       := 64
  , bindingRwMask := 0x4
  , instrs        :=
      [ .getGlobalIdX 0                 -- r0  = gid
      , .loadPushConst 1 0              -- r1  = N
      , .guardLt 0 1                    -- halt if gid >= N
      , .loadU32 2 0 0                  -- r2  = a[gid]
      , .loadU32 3 1 0                  -- r3  = b[gid]
      -- 15-instruction exact BabyBear Montgomery multiply
      , .mulLoU32 4 2 3                 -- r4  = lo = a * b
      , .mulHiU32 5 2 3                 -- r5  = hi = mulHi(a, b)
      , .constU32 6 babyBearMu          -- r6  = mu = 0x77FFFFFF
      , .mulLoU32 7 4 6                 -- r7  = q = lo * mu
      , .constU32 8 babyBearPrime       -- r8  = p = 0x78000001
      , .mulHiU32 9 7 8                 -- r9  = qpHi = mulHi(q, p)
      , .constU32 10 0                  -- r10 = 0
      , .constU32 11 1                  -- r11 = 1
      , .cmpEqU32 12 4 10               -- r12 = (lo == 0 ? 1 : 0)
      , .selectU32 13 10 11 12          -- r13 = carry = (lo == 0 ? 0 : 1)
      , .addU32 14 5 9                  -- r14 = hi + qpHi
      , .addU32 15 14 13                -- r15 = t = hi + qpHi + carry
      , .subU32 16 15 8                 -- r16 = t - p
      , .cmpLtU32 17 15 8               -- r17 = (t < p ? 1 : 0)
      , .selectU32 18 15 16 17          -- r18 = res = (t < p ? t : t - p)
      , .storeU32 2 0 18 ] }            -- out[gid] = res

theorem babyBearMontMulKernel_valid : validateKernel babyBearMontMulKernel = true := by decide

/-- Portable `"IXGP"` v1 radix-2 Cooley-Tukey DIT BabyBear NTT butterfly kernel
(bindings: `0=RO in[]`, `1=RO twiddles[]` in Montgomery form, `2=RW out[]`;
push0 = `logHalf`, push1 = `halfMask = (1 << logHalf) - 1`; `wgSizeX = 64`). -/
def babyBearNttButterflyKernel : GpuKernel :=
  { numRegs       := 28
  , numBindings   := 3
  , numPushConsts := 2
  , wgSizeX       := 64
  , bindingRwMask := 0x4
  , instrs        :=
      [ -- Inputs & constants
        .getGlobalIdX 0                 -- r0  = gid
      , .loadPushConst 1 0              -- r1  = logHalf
      , .loadPushConst 2 1              -- r2  = halfMask = (1 << logHalf) - 1
      , .constU32 3 0                   -- r3  = 0
      , .constU32 4 1                   -- r4  = 1
      , .constU32 5 babyBearPrime       -- r5  = p = 0x78000001
      , .constU32 6 babyBearMu          -- r6  = mu = 0x77FFFFFF
      -- Butterfly index calculation
      , .andU32 7 0 2                   -- r7  = j = gid & halfMask
      , .shrU32 8 0 1                   -- r8  = block = gid >> logHalf
      , .addU32 9 2 4                   -- r9  = half = halfMask + 1
      , .addU32 10 1 4                  -- r10 = log2Half = logHalf + 1
      , .shlU32 11 8 10                 -- r11 = base = block << log2Half
      , .orU32 12 11 7                  -- r12 = i0 = base | j
      , .orU32 13 12 9                  -- r13 = i1 = i0 | half
      -- Load butterfly inputs
      , .loadU32 14 0 12                -- r14 = u = in[i0]
      , .loadU32 15 0 13                -- r15 = v = in[i1]
      , .loadU32 16 1 7                 -- r16 = w = twiddles[j]
      -- Montgomery multiply: r27 = wv = bbMontMul(v, w)
      , .mulLoU32 17 15 16              -- r17 = lo = v * w
      , .mulHiU32 18 15 16              -- r18 = hi = mulHi(v, w)
      , .mulLoU32 19 17 6               -- r19 = q = lo * mu
      , .mulHiU32 20 19 5               -- r20 = qpHi = mulHi(q, p)
      , .cmpEqU32 21 17 3               -- r21 = (lo == 0 ? 1 : 0)
      , .selectU32 22 3 4 21            -- r22 = carry = (lo == 0 ? 0 : 1)
      , .addU32 23 18 20                -- r23 = hi + qpHi
      , .addU32 24 23 22                -- r24 = t = hi + qpHi + carry
      , .subU32 25 24 5                 -- r25 = t - p
      , .cmpLtU32 26 24 5               -- r26 = (t < p ? 1 : 0)
      , .selectU32 27 24 25 26          -- r27 = wv = (t < p ? t : t - p)
      -- Butterfly add: out[i0] = bbAdd(u, wv)
      , .addU32 17 14 27                -- r17 = s = u + wv
      , .subU32 18 17 5                 -- r18 = s - p
      , .cmpLtU32 19 17 5               -- r19 = (s < p ? 1 : 0)
      , .selectU32 20 17 18 19          -- r20 = (s < p ? s : s - p)
      , .storeU32 2 12 20               -- out[i0] = bbAdd(u, wv)
      -- Butterfly sub: out[i1] = bbSub(u, wv)
      , .subU32 21 14 27                -- r21 = d = u - wv
      , .addU32 22 21 5                 -- r22 = dp = d + p
      , .cmpLtU32 23 14 27              -- r23 = (u < wv ? 1 : 0)
      , .selectU32 24 22 21 23          -- r24 = (u < wv ? dp : d)
      , .storeU32 2 13 24 ] }           -- out[i1] = bbSub(u, wv)

theorem babyBearNttButterflyKernel_valid :
    validateKernel babyBearNttButterflyKernel = true := by decide

/-! ### Linear-Size Register-Map Semantics & Per-Lane Kernel Correctness Proofs -/

private abbrev RegMap := UInt8 → UInt32

private def regMapSet (m : RegMap) (r : UInt8) (v : UInt32) : RegMap :=
  fun r' => if r' == r then v else m r'

private def execOpMap (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (m : RegMap) (mem : GpuMem) (op : GpuOp) : RegMap × GpuMem :=
  match op with
  | .nop => (m, mem)
  | .constU32 dst imm => (regMapSet m dst imm, mem)
  | .getGlobalIdX dst => (regMapSet m dst gidX, mem)
  | .getLocalIdX dst => (regMapSet m dst lidX, mem)
  | .getGroupIdX dst => (regMapSet m dst grpX, mem)
  | .getGridSizeX dst => (regMapSet m dst gridX, mem)
  | .loadPushConst dst idx => (regMapSet m dst (getPush push idx), mem)
  | .addU32 dst a b => (regMapSet m dst (m a + m b), mem)
  | .subU32 dst a b => (regMapSet m dst (m a - m b), mem)
  | .mulLoU32 dst a b => (regMapSet m dst (m a * m b), mem)
  | .mulHiU32 dst a b =>
    let prod : UInt64 := (m a).toUInt64 * (m b).toUInt64
    (regMapSet m dst (prod >>> 32).toUInt32, mem)
  | .andU32 dst a b => (regMapSet m dst (m a &&& m b), mem)
  | .orU32 dst a b => (regMapSet m dst (m a ||| m b), mem)
  | .xorU32 dst a b => (regMapSet m dst (m a ^^^ m b), mem)
  | .shlU32 dst a b => (regMapSet m dst (m a <<< (m b &&& 31)), mem)
  | .shrU32 dst a b => (regMapSet m dst (m a >>> (m b &&& 31)), mem)
  | .cmpLtU32 dst a b => (regMapSet m dst (if m a < m b then 1 else 0), mem)
  | .cmpEqU32 dst a b => (regMapSet m dst (if m a == m b then 1 else 0), mem)
  | .selectU32 dst a b cond =>
    (regMapSet m dst (if m cond != 0 then m a else m b), mem)
  | .loadU32 dst binding idxReg =>
    (regMapSet m dst (loadMem mem binding (m idxReg)), mem)
  | .storeU32 binding idxReg valReg =>
    (m, storeMem mem binding (m idxReg) (m valReg))
  | .guardLt _ _ => (m, mem)

private def execOpsMap (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (m : RegMap) (mem : GpuMem) : List GpuOp → GpuMem
  | [] => mem
  | op :: rest =>
    match op with
    | .guardLt a b =>
      if m a < m b then execOpsMap gridX gidX lidX grpX push m mem rest else mem
    | _ =>
      let (m', mem') := execOpMap gridX gidX lidX grpX push m mem op
      execOpsMap gridX gidX lidX grpX push m' mem' rest

private theorem execOps_eq_map (gridX gidX lidX grpX : UInt32) (push : List UInt32)
    (nRegs : UInt8) (regs : List UInt32) (m : RegMap) (mem : GpuMem) (ops : List GpuOp)
    (hlen : regs.length = nRegs.toNat)
    (hagree : ∀ r, getReg regs r = m r)
    (hdst : ops.all (fun op => match op with
      | .constU32 d _ | .getGlobalIdX d | .getLocalIdX d | .getGroupIdX d
      | .getGridSizeX d | .loadPushConst d _ | .addU32 d _ _ | .subU32 d _ _
      | .mulLoU32 d _ _ | .mulHiU32 d _ _ | .andU32 d _ _ | .orU32 d _ _
      | .xorU32 d _ _ | .shlU32 d _ _ | .shrU32 d _ _ | .cmpLtU32 d _ _
      | .cmpEqU32 d _ _ | .selectU32 d _ _ _ | .loadU32 d _ _ => decide (d < nRegs)
      | .nop | .storeU32 _ _ _ | .guardLt _ _ => true) = true) :
    execOps gridX gidX lidX grpX push regs mem ops =
      execOpsMap gridX gidX lidX grpX push m mem ops := by
  have hset : ∀ (regs : List UInt32) (m : RegMap) (r : UInt8) (v : UInt32),
      r.toNat < regs.length → (∀ x, getReg regs x = m x) →
      ∀ x, getReg (setReg regs r v) x = regMapSet m r v x := by
    intro regs m r v hr hag x
    unfold regMapSet
    by_cases h : x == r
    · have hEq : x = r := eq_of_beq h
      subst hEq; simp [getReg, setReg, List.getElem?_set_self hr]
    · have hne : r.toNat ≠ x.toNat := fun heq => h (by rw [UInt8.toNat_inj.mp heq]; simp)
      simp [getReg, setReg, h, List.getElem?_set_ne hne, ← hag x]
  induction ops generalizing regs m mem with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdst
    cases op with
    | guardLt a b =>
      dsimp only [execOps, execOpsMap]; rw [hagree a, hagree b]
      split
      · exact ih regs m mem hlen hagree hdst.2
      · rfl
    | nop => exact ih regs m mem hlen hagree hdst.2
    | storeU32 b i v =>
      dsimp only [execOps, execOpsMap, execNonGuardOp, execOpMap]; rw [hagree i, hagree v]
      exact ih regs m _ hlen hagree hdst.2
    | constU32 d _ | getGlobalIdX d | getLocalIdX d | getGroupIdX d | getGridSizeX d | loadPushConst d _ =>
      have hd : d.toNat < regs.length := by rw [hlen]; exact of_decide_eq_true hdst.1
      dsimp only [execOps, execOpsMap, execNonGuardOp, execOpMap]
      exact ih _ _ mem (by simp [setReg, hlen]) (hset regs m d _ hd hagree) hdst.2
    | loadU32 d _ i =>
      have hd : d.toNat < regs.length := by rw [hlen]; exact of_decide_eq_true hdst.1
      dsimp only [execOps, execOpsMap, execNonGuardOp, execOpMap]; rw [hagree i]
      exact ih _ _ mem (by simp [setReg, hlen]) (hset regs m d _ hd hagree) hdst.2
    | selectU32 d a b c =>
      have hd : d.toNat < regs.length := by rw [hlen]; exact of_decide_eq_true hdst.1
      dsimp only [execOps, execOpsMap, execNonGuardOp, execOpMap]; rw [hagree a, hagree b, hagree c]
      exact ih _ _ mem (by simp [setReg, hlen]) (hset regs m d _ hd hagree) hdst.2
    | addU32 d a b | subU32 d a b | mulLoU32 d a b | mulHiU32 d a b | andU32 d a b | orU32 d a b
    | xorU32 d a b | shlU32 d a b | shrU32 d a b | cmpLtU32 d a b | cmpEqU32 d a b =>
      have hd : d.toNat < regs.length := by rw [hlen]; exact of_decide_eq_true hdst.1
      dsimp only [execOps, execOpsMap, execNonGuardOp, execOpMap]; rw [hagree a, hagree b]
      exact ih _ _ mem (by simp [setReg, hlen]) (hset regs m d _ hd hagree) hdst.2

private theorem getReg_replicate_zero (n : Nat) (r : UInt8) :
    getReg (List.replicate n 0) r = 0 := by
  unfold getReg
  by_cases h : r.toNat < n
  · simp [List.getElem?_eq_getElem (by simp [h] : r.toNat < (List.replicate n (0 : UInt32)).length)]
  · simp [List.getElem?_eq_none (by simp; omega : (List.replicate n (0 : UInt32)).length ≤ r.toNat)]

private theorem rm_eq (m : RegMap) (r : UInt8) (v : UInt32) : regMapSet m r v r = v := by
  simp [regMapSet]

private theorem rm_ne (m : RegMap) (r r' : UInt8) (v : UInt32) (h : (r' == r) = false) :
    regMapSet m r v r' = m r' := by
  simp [regMapSet, h]

private theorem rm_ne_of_lt17 {m : RegMap} {r k : UInt8} {v : UInt32}
    (hr : r.toNat < 17) (hk : 17 ≤ k.toNat) :
    regMapSet m k v r = m r := by
  have hne : (r == k) = false := by
    cases hb : (r == k) with
    | false => rfl
    | true => have heq := eq_of_beq hb; subst heq; omega
  exact rm_ne m k r v hne

private theorem s_guardLt {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.guardLt a b :: rest) =
      if va < vb then execOpsMap g gid lid grp p m mem rest else mem := by
  dsimp only [execOpsMap]; rw [ha, hb]

private theorem s_gid {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d : UInt8} {rest : List GpuOp} :
    execOpsMap g gid lid grp p m mem (.getGlobalIdX d :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d gid) mem rest := rfl

private theorem s_push {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d idx : UInt8} {v : UInt32} {rest : List GpuOp} (hv : getPush p idx = v) :
    execOpsMap g gid lid grp p m mem (.loadPushConst d idx :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d v) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [hv]

private theorem s_const {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d : UInt8} {v : UInt32} {rest : List GpuOp} :
    execOpsMap g gid lid grp p m mem (.constU32 d v :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d v) mem rest := rfl

private theorem s_add {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.addU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va + vb)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_sub {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.subU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va - vb)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_mulLo {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.mulLoU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va * vb)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_mulHi {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.mulHiU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (((va.toUInt64 * vb.toUInt64) >>> 32).toUInt32)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_and {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.andU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va &&& vb)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_or {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.orU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va ||| vb)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_shl {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.shlU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va <<< (vb &&& 31))) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_shr {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.shrU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (va >>> (vb &&& 31))) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_cmpEq {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.cmpEqU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (if va == vb then 1 else 0)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_cmpLt {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b : UInt8} {va vb : UInt32} {rest : List GpuOp} (ha : m a = va) (hb : m b = vb) :
    execOpsMap g gid lid grp p m mem (.cmpLtU32 d a b :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d (if va < vb then 1 else 0)) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb]

private theorem s_select {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d a b c : UInt8} {va vb vc v : UInt32} {rest : List GpuOp}
    (ha : m a = va) (hb : m b = vb) (hc : m c = vc) (hv : (if vc != 0 then va else vb) = v) :
    execOpsMap g gid lid grp p m mem (.selectU32 d a b c :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d v) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [ha, hb, hc, hv]

private theorem s_load {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {d b idxReg : UInt8} {vi v : UInt32} {rest : List GpuOp}
    (hi : m idxReg = vi) (hl : loadMem mem b vi = v) :
    execOpsMap g gid lid grp p m mem (.loadU32 d b idxReg :: rest) =
      execOpsMap g gid lid grp p (regMapSet m d v) mem rest := by
  dsimp only [execOpsMap, execOpMap]; rw [hi, hl]

private theorem s_store {g gid lid grp : UInt32} {p : List UInt32} {m : RegMap} {mem : GpuMem}
    {b i v : UInt8} {vi vv : UInt32} {rest : List GpuOp} (hi : m i = vi) (hv : m v = vv) :
    execOpsMap g gid lid grp p m mem (.storeU32 b i v :: rest) =
      execOpsMap g gid lid grp p m (storeMem mem b vi vv) rest := by
  dsimp only [execOpsMap, execOpMap]; rw [hi, hv]

private theorem storeMem_at2 (a b c : List UInt32) (idx val : UInt32) :
    storeMem [a, b, c] 2 idx val =
      [a, b, if idx.toNat < c.length then c.set idx.toNat val else c] := by
  unfold storeMem
  have h2 : ([a, b, c][(2 : UInt8).toNat]?) = some c := rfl
  rw [h2]
  dsimp only
  split <;> rfl

private theorem gpu_carry_eq (lo : UInt32) :
    (if ((if lo == 0 then (1 : UInt32) else 0) != 0) then (0 : UInt32) else 1) =
      (if lo == 0 then (0 : UInt32) else 1) := by
  cases h : (lo == 0) <;> rfl

private theorem gpu_condSub_eq (t : UInt32) :
    (if ((if t < babyBearPrime then (1 : UInt32) else 0) != 0) then t else t - babyBearPrime) =
      (if t < babyBearPrime then t else t - babyBearPrime) := by
  by_cases h : t < babyBearPrime <;> simp [h]

private theorem gpu_condAddSub_eq (u wv : UInt32) :
    (if ((if u < wv then (1 : UInt32) else 0) != 0) then u - wv + babyBearPrime else u - wv) =
      bbSub u wv := by
  rw [← bbSub_eq_gpu]
  by_cases h : u < wv <;> simp [h]

private def bbMontMulStep (gid n : UInt32) (as bs out : List UInt32) : List UInt32 :=
  if gid < n then
    if gid.toNat < out.length then
      out.set gid.toNat (bbMontMul ((as[gid.toNat]?).getD 0) ((bs[gid.toNat]?).getD 0))
    else
      out
  else
    out

private theorem execOpsMap_mont15_store
    (gridX gid lid grp : UInt32) (push : List UInt32) (m : RegMap) (as bs out : List UInt32)
    (idx a b : UInt32) (hidx : m 0 = idx) (ha : m 2 = a) (hb : m 3 = b) :
    execOpsMap gridX gid lid grp push m [as, bs, out]
      [ .mulLoU32 4 2 3, .mulHiU32 5 2 3, .constU32 6 babyBearMu, .mulLoU32 7 4 6
      , .constU32 8 babyBearPrime, .mulHiU32 9 7 8, .constU32 10 0, .constU32 11 1
      , .cmpEqU32 12 4 10, .selectU32 13 10 11 12, .addU32 14 5 9, .addU32 15 14 13
      , .subU32 16 15 8, .cmpLtU32 17 15 8, .selectU32 18 15 16 17, .storeU32 2 0 18 ] =
      [as, bs, if idx.toNat < out.length then out.set idx.toNat (bbMontMul a b) else out] := by
  let lo := a * b
  let hi := ((a.toUInt64 * b.toUInt64) >>> 32).toUInt32
  let q := lo * babyBearMu
  let qpHi := ((q.toUInt64 * babyBearPrime.toUInt64) >>> 32).toUInt32
  let carry : UInt32 := if lo == 0 then 0 else 1
  let t := hi + qpHi + carry
  refine (s_mulLo ha hb).trans ?_
  generalize hm4 : regMapSet m 4 lo = m4
  have h4_0 : m4 0 = idx := by rw [← hm4, rm_ne _ _ _ _ rfl, hidx]
  have h4_2 : m4 2 = a := by rw [← hm4, rm_ne _ _ _ _ rfl, ha]
  have h4_3 : m4 3 = b := by rw [← hm4, rm_ne _ _ _ _ rfl, hb]
  have h4_4 : m4 4 = lo := by rw [← hm4, rm_eq]
  clear hm4
  refine (s_mulHi h4_2 h4_3).trans ?_
  generalize hm5 : regMapSet m4 5 hi = m5
  have h5_0 : m5 0 = idx := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_0]
  have h5_4 : m5 4 = lo := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_4]
  have h5_5 : m5 5 = hi := by rw [← hm5, rm_eq]
  clear hm5
  refine s_const.trans ?_
  generalize hm6 : regMapSet m5 6 babyBearMu = m6
  have h6_0 : m6 0 = idx := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_0]
  have h6_4 : m6 4 = lo := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_4]
  have h6_5 : m6 5 = hi := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_5]
  have h6_6 : m6 6 = babyBearMu := by rw [← hm6, rm_eq]
  clear hm6
  refine (s_mulLo h6_4 h6_6).trans ?_
  generalize hm7 : regMapSet m6 7 q = m7
  have h7_0 : m7 0 = idx := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_0]
  have h7_4 : m7 4 = lo := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_4]
  have h7_5 : m7 5 = hi := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_5]
  have h7_7 : m7 7 = q := by rw [← hm7, rm_eq]
  clear hm7
  refine s_const.trans ?_
  generalize hm8 : regMapSet m7 8 babyBearPrime = m8
  have h8_0 : m8 0 = idx := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_0]
  have h8_4 : m8 4 = lo := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_4]
  have h8_5 : m8 5 = hi := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_5]
  have h8_7 : m8 7 = q := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_7]
  have h8_8 : m8 8 = babyBearPrime := by rw [← hm8, rm_eq]
  clear hm8
  refine (s_mulHi h8_7 h8_8).trans ?_
  generalize hm9 : regMapSet m8 9 qpHi = m9
  have h9_0 : m9 0 = idx := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_0]
  have h9_4 : m9 4 = lo := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_4]
  have h9_5 : m9 5 = hi := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_5]
  have h9_8 : m9 8 = babyBearPrime := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_8]
  have h9_9 : m9 9 = qpHi := by rw [← hm9, rm_eq]
  clear hm9
  refine s_const.trans ?_
  generalize hm10 : regMapSet m9 10 0 = m10
  have h10_0 : m10 0 = idx := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_0]
  have h10_4 : m10 4 = lo := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_4]
  have h10_5 : m10 5 = hi := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_5]
  have h10_8 : m10 8 = babyBearPrime := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_8]
  have h10_9 : m10 9 = qpHi := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_9]
  have h10_10 : m10 10 = 0 := by rw [← hm10, rm_eq]
  clear hm10
  refine s_const.trans ?_
  generalize hm11 : regMapSet m10 11 1 = m11
  have h11_0 : m11 0 = idx := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_0]
  have h11_4 : m11 4 = lo := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_4]
  have h11_5 : m11 5 = hi := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_5]
  have h11_8 : m11 8 = babyBearPrime := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_8]
  have h11_9 : m11 9 = qpHi := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_9]
  have h11_10 : m11 10 = 0 := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_10]
  have h11_11 : m11 11 = 1 := by rw [← hm11, rm_eq]
  clear hm11
  refine (s_cmpEq h11_4 h11_10).trans ?_
  generalize hm12 : regMapSet m11 12 (if lo == 0 then 1 else 0) = m12
  have h12_0 : m12 0 = idx := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_0]
  have h12_5 : m12 5 = hi := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_5]
  have h12_8 : m12 8 = babyBearPrime := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_8]
  have h12_9 : m12 9 = qpHi := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_9]
  have h12_10 : m12 10 = 0 := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_10]
  have h12_11 : m12 11 = 1 := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_11]
  have h12_12 : m12 12 = (if lo == 0 then 1 else 0) := by rw [← hm12, rm_eq]
  clear hm12
  refine (s_select h12_10 h12_11 h12_12 (gpu_carry_eq lo)).trans ?_
  generalize hm13 : regMapSet m12 13 carry = m13
  have h13_0 : m13 0 = idx := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_0]
  have h13_5 : m13 5 = hi := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_5]
  have h13_8 : m13 8 = babyBearPrime := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_8]
  have h13_9 : m13 9 = qpHi := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_9]
  have h13_13 : m13 13 = carry := by rw [← hm13, rm_eq]
  clear hm13
  refine (s_add h13_5 h13_9).trans ?_
  generalize hm14 : regMapSet m13 14 (hi + qpHi) = m14
  have h14_0 : m14 0 = idx := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_0]
  have h14_8 : m14 8 = babyBearPrime := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_8]
  have h14_13 : m14 13 = carry := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_13]
  have h14_14 : m14 14 = hi + qpHi := by rw [← hm14, rm_eq]
  clear hm14
  refine (s_add h14_14 h14_13).trans ?_
  generalize hm15 : regMapSet m14 15 t = m15
  have h15_0 : m15 0 = idx := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_0]
  have h15_8 : m15 8 = babyBearPrime := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_8]
  have h15_15 : m15 15 = t := by rw [← hm15, rm_eq]
  clear hm15
  refine (s_sub h15_15 h15_8).trans ?_
  generalize hm16 : regMapSet m15 16 (t - babyBearPrime) = m16
  have h16_0 : m16 0 = idx := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_0]
  have h16_8 : m16 8 = babyBearPrime := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_8]
  have h16_15 : m16 15 = t := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_15]
  have h16_16 : m16 16 = t - babyBearPrime := by rw [← hm16, rm_eq]
  clear hm16
  refine (s_cmpLt h16_15 h16_8).trans ?_
  generalize hm17 : regMapSet m16 17 (if t < babyBearPrime then 1 else 0) = m17
  have h17_0 : m17 0 = idx := by rw [← hm17, rm_ne _ _ _ _ rfl, h16_0]
  have h17_15 : m17 15 = t := by rw [← hm17, rm_ne _ _ _ _ rfl, h16_15]
  have h17_16 : m17 16 = t - babyBearPrime := by rw [← hm17, rm_ne _ _ _ _ rfl, h16_16]
  have h17_17 : m17 17 = (if t < babyBearPrime then 1 else 0) := by rw [← hm17, rm_eq]
  clear hm17
  refine (s_select h17_15 h17_16 h17_17 (gpu_condSub_eq t)).trans ?_
  generalize hm18 : regMapSet m17 18 (if t < babyBearPrime then t else t - babyBearPrime) = m18
  have h18_0 : m18 0 = idx := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_0]
  have h18_18 : m18 18 = bbMontMul a b := by rw [← hm18, rm_eq]; rfl
  clear hm18
  refine (s_store h18_0 h18_18).trans ?_
  exact storeMem_at2 as bs out idx (bbMontMul a b)

private theorem execLane_babyBearMontMulKernel_eq
    (gridX gid n : UInt32) (as bs out : List UInt32) :
    execLane babyBearMontMulKernel gridX gid [n] [as, bs, out] =
      [as, bs, bbMontMulStep gid n as bs out] := by
  unfold execLane bbMontMulStep
  rw [execOps_eq_map _ _ _ _ _ babyBearMontMulKernel.numRegs _ (fun _ => 0) _ _
      (by simp [babyBearMontMulKernel]) (getReg_replicate_zero _) (by decide)]
  unfold babyBearMontMulKernel
  dsimp only
  refine s_gid.trans ?_
  generalize hm0 : regMapSet (fun _ => 0) 0 gid = m0
  have h0_0 : m0 0 = gid := by rw [← hm0, rm_eq]
  clear hm0
  refine (s_push (v := n) rfl).trans ?_
  generalize hm1 : regMapSet m0 1 n = m1
  have h1_0 : m1 0 = gid := by rw [← hm1, rm_ne _ _ _ _ rfl, h0_0]
  have h1_1 : m1 1 = n := by rw [← hm1, rm_eq]
  clear hm1
  refine (s_guardLt h1_0 h1_1).trans ?_
  by_cases hgid : gid < n
  · simp only [hgid, ↓reduceIte]
    refine (s_load h1_0 (v := (as[gid.toNat]?).getD 0) rfl).trans ?_
    generalize hm2 : regMapSet m1 2 ((as[gid.toNat]?).getD 0) = m2
    have h2_0 : m2 0 = gid := by rw [← hm2, rm_ne _ _ _ _ rfl, h1_0]
    have h2_2 : m2 2 = (as[gid.toNat]?).getD 0 := by rw [← hm2, rm_eq]
    clear hm2
    refine (s_load h2_0 (v := (bs[gid.toNat]?).getD 0) rfl).trans ?_
    generalize hm3 : regMapSet m2 3 ((bs[gid.toNat]?).getD 0) = m3
    have h3_0 : m3 0 = gid := by rw [← hm3, rm_ne _ _ _ _ rfl, h2_0]
    have h3_2 : m3 2 = (as[gid.toNat]?).getD 0 := by rw [← hm3, rm_ne _ _ _ _ rfl, h2_2]
    have h3_3 : m3 3 = (bs[gid.toNat]?).getD 0 := by rw [← hm3, rm_eq]
    clear hm3
    exact execOpsMap_mont15_store _ _ _ _ _ m3 as bs out gid _ _ h3_0 h3_2 h3_3
  · simp only [hgid, ↓reduceIte]

/-- Exact per-lane functional equivalence between `babyBearMontMulKernel` and `bbMontMul`:
for any lane `gid < n` within buffer bounds, executing `babyBearMontMulKernel` leaves `as`
and `bs` unmodified and writes exact `bbMontMul as[gid] bs[gid]` to `out[gid]`. -/
theorem babyBearMontMulKernel_lane_eq
    (gridX gid n : UInt32) (as bs out : List UInt32)
    (hgid : gid < n)
    (ha : gid.toNat < as.length)
    (hb : gid.toNat < bs.length)
    (ho : gid.toNat < out.length) :
    execLane babyBearMontMulKernel gridX gid [n] [as, bs, out] =
      [as, bs, out.set gid.toNat (bbMontMul as[gid.toNat] bs[gid.toNat])] := by
  rw [execLane_babyBearMontMulKernel_eq]
  unfold bbMontMulStep
  simp only [hgid, ho, ↓reduceIte, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    Option.getD_some]

/-- Pure reference step for one lane `gid` of `babyBearNttButterflyKernel`. -/
def bbNttButterflyStep (gid logHalf halfMask : UInt32) (inp tws out : List UInt32) :
    List UInt32 :=
  let j := gid &&& halfMask
  let block := gid >>> (logHalf &&& 31)
  let half := halfMask + 1
  let i0 := (block <<< ((logHalf + 1) &&& 31)) ||| j
  let i1 := i0 ||| half
  let u := (inp[i0.toNat]?).getD 0
  let v := (inp[i1.toNat]?).getD 0
  let w := (tws[j.toNat]?).getD 0
  let wv := bbMontMul v w
  let out1 := if i0.toNat < out.length then out.set i0.toNat (bbAdd u wv) else out
  if i1.toNat < out1.length then out1.set i1.toNat (bbSub u wv) else out1

private theorem execOpsMap_sub_store
    (gridX gid lid grp : UInt32) (push : List UInt32) (m : RegMap) (inp tws out : List UInt32)
    (u wv i1 : UInt32) (hp : m 5 = babyBearPrime) (hi1 : m 13 = i1) (hu : m 14 = u) (hwv : m 27 = wv) :
    execOpsMap gridX gid lid grp push m [inp, tws, out]
      [ .subU32 21 14 27, .addU32 22 21 5, .cmpLtU32 23 14 27, .selectU32 24 22 21 23, .storeU32 2 13 24 ] =
      [inp, tws, if i1.toNat < out.length then out.set i1.toNat (bbSub u wv) else out] := by
  refine (s_sub hu hwv).trans ?_
  generalize hm21 : regMapSet m 21 (u - wv) = m21
  have h21_5 : m21 5 = babyBearPrime := by rw [← hm21, rm_ne _ _ _ _ rfl, hp]
  have h21_13 : m21 13 = i1 := by rw [← hm21, rm_ne _ _ _ _ rfl, hi1]
  have h21_14 : m21 14 = u := by rw [← hm21, rm_ne _ _ _ _ rfl, hu]
  have h21_21 : m21 21 = u - wv := by rw [← hm21, rm_eq]
  have h21_27 : m21 27 = wv := by rw [← hm21, rm_ne _ _ _ _ rfl, hwv]
  clear hm21
  refine (s_add h21_21 h21_5).trans ?_
  generalize hm22 : regMapSet m21 22 (u - wv + babyBearPrime) = m22
  have h22_13 : m22 13 = i1 := by rw [← hm22, rm_ne _ _ _ _ rfl, h21_13]
  have h22_14 : m22 14 = u := by rw [← hm22, rm_ne _ _ _ _ rfl, h21_14]
  have h22_21 : m22 21 = u - wv := by rw [← hm22, rm_ne _ _ _ _ rfl, h21_21]
  have h22_22 : m22 22 = u - wv + babyBearPrime := by rw [← hm22, rm_eq]
  have h22_27 : m22 27 = wv := by rw [← hm22, rm_ne _ _ _ _ rfl, h21_27]
  clear hm22
  refine (s_cmpLt h22_14 h22_27).trans ?_
  generalize hm23 : regMapSet m22 23 (if u < wv then 1 else 0) = m23
  have h23_13 : m23 13 = i1 := by rw [← hm23, rm_ne _ _ _ _ rfl, h22_13]
  have h23_21 : m23 21 = u - wv := by rw [← hm23, rm_ne _ _ _ _ rfl, h22_21]
  have h23_22 : m23 22 = u - wv + babyBearPrime := by rw [← hm23, rm_ne _ _ _ _ rfl, h22_22]
  have h23_23 : m23 23 = (if u < wv then 1 else 0) := by rw [← hm23, rm_eq]
  clear hm23
  refine (s_select h23_22 h23_21 h23_23 (gpu_condAddSub_eq u wv)).trans ?_
  generalize hm24 : regMapSet m23 24 (bbSub u wv) = m24
  have h24_13 : m24 13 = i1 := by rw [← hm24, rm_ne _ _ _ _ rfl, h23_13]
  have h24_24 : m24 24 = bbSub u wv := by rw [← hm24, rm_eq]
  clear hm24
  refine (s_store h24_13 h24_24).trans ?_
  exact storeMem_at2 inp tws out i1 (bbSub u wv)

private theorem execOpsMap_add_sub_store
    (gridX gid lid grp : UInt32) (push : List UInt32) (m : RegMap) (inp tws out : List UInt32)
    (u wv i0 i1 : UInt32)
    (hp : m 5 = babyBearPrime) (hi0 : m 12 = i0) (hi1 : m 13 = i1) (hu : m 14 = u) (hwv : m 27 = wv) :
    execOpsMap gridX gid lid grp push m [inp, tws, out]
      [ .addU32 17 14 27, .subU32 18 17 5, .cmpLtU32 19 17 5, .selectU32 20 17 18 19
      , .storeU32 2 12 20
      , .subU32 21 14 27, .addU32 22 21 5, .cmpLtU32 23 14 27, .selectU32 24 22 21 23
      , .storeU32 2 13 24 ] =
      let out1 := if i0.toNat < out.length then out.set i0.toNat (bbAdd u wv) else out
      [inp, tws, if i1.toNat < out1.length then out1.set i1.toNat (bbSub u wv) else out1] := by
  let s := u + wv
  refine (s_add hu hwv).trans ?_
  generalize hm17 : regMapSet m 17 s = m17
  have h17_5 : m17 5 = babyBearPrime := by rw [← hm17, rm_ne _ _ _ _ rfl, hp]
  have h17_12 : m17 12 = i0 := by rw [← hm17, rm_ne _ _ _ _ rfl, hi0]
  have h17_13 : m17 13 = i1 := by rw [← hm17, rm_ne _ _ _ _ rfl, hi1]
  have h17_14 : m17 14 = u := by rw [← hm17, rm_ne _ _ _ _ rfl, hu]
  have h17_17 : m17 17 = s := by rw [← hm17, rm_eq]
  have h17_27 : m17 27 = wv := by rw [← hm17, rm_ne _ _ _ _ rfl, hwv]
  clear hm17
  refine (s_sub h17_17 h17_5).trans ?_
  generalize hm18 : regMapSet m17 18 (s - babyBearPrime) = m18
  have h18_5 : m18 5 = babyBearPrime := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_5]
  have h18_12 : m18 12 = i0 := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_12]
  have h18_13 : m18 13 = i1 := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_13]
  have h18_14 : m18 14 = u := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_14]
  have h18_17 : m18 17 = s := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_17]
  have h18_18 : m18 18 = s - babyBearPrime := by rw [← hm18, rm_eq]
  have h18_27 : m18 27 = wv := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_27]
  clear hm18
  refine (s_cmpLt h18_17 h18_5).trans ?_
  generalize hm19 : regMapSet m18 19 (if s < babyBearPrime then 1 else 0) = m19
  have h19_5 : m19 5 = babyBearPrime := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_5]
  have h19_12 : m19 12 = i0 := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_12]
  have h19_13 : m19 13 = i1 := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_13]
  have h19_14 : m19 14 = u := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_14]
  have h19_17 : m19 17 = s := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_17]
  have h19_18 : m19 18 = s - babyBearPrime := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_18]
  have h19_19 : m19 19 = (if s < babyBearPrime then 1 else 0) := by rw [← hm19, rm_eq]
  have h19_27 : m19 27 = wv := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_27]
  clear hm19
  refine (s_select h19_17 h19_18 h19_19 (gpu_condSub_eq s)).trans ?_
  generalize hm20 : regMapSet m19 20 (if s < babyBearPrime then s else s - babyBearPrime) = m20
  have h20_5 : m20 5 = babyBearPrime := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_5]
  have h20_12 : m20 12 = i0 := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_12]
  have h20_13 : m20 13 = i1 := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_13]
  have h20_14 : m20 14 = u := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_14]
  have h20_20 : m20 20 = bbAdd u wv := by rw [← hm20, rm_eq]; rfl
  have h20_27 : m20 27 = wv := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_27]
  clear hm20
  refine (s_store h20_12 h20_20).trans ?_
  rw [storeMem_at2]
  exact execOpsMap_sub_store gridX gid lid grp push m20 inp tws _ u wv i1 h20_5 h20_13 h20_14 h20_27

private theorem execOpsMap_ntt_body
    (gridX gid lid grp : UInt32) (push : List UInt32) (m : RegMap) (inp tws out : List UInt32)
    (i0 i1 u v w : UInt32)
    (h0 : m 3 = 0) (h1 : m 4 = 1) (hp : m 5 = babyBearPrime) (hmu : m 6 = babyBearMu)
    (hi0 : m 12 = i0) (hi1 : m 13 = i1) (hu : m 14 = u) (hv : m 15 = v) (hw : m 16 = w) :
    execOpsMap gridX gid lid grp push m [inp, tws, out]
      [ .mulLoU32 17 15 16, .mulHiU32 18 15 16, .mulLoU32 19 17 6, .mulHiU32 20 19 5
      , .cmpEqU32 21 17 3, .selectU32 22 3 4 21, .addU32 23 18 20, .addU32 24 23 22
      , .subU32 25 24 5, .cmpLtU32 26 24 5, .selectU32 27 24 25 26
      , .addU32 17 14 27, .subU32 18 17 5, .cmpLtU32 19 17 5, .selectU32 20 17 18 19
      , .storeU32 2 12 20
      , .subU32 21 14 27, .addU32 22 21 5, .cmpLtU32 23 14 27, .selectU32 24 22 21 23
      , .storeU32 2 13 24 ] =
      let wv := bbMontMul v w
      let out1 := if i0.toNat < out.length then out.set i0.toNat (bbAdd u wv) else out
      [inp, tws, if i1.toNat < out1.length then out1.set i1.toNat (bbSub u wv) else out1] := by
  let lo := v * w
  let hi := ((v.toUInt64 * w.toUInt64) >>> 32).toUInt32
  let q := lo * babyBearMu
  let qpHi := ((q.toUInt64 * babyBearPrime.toUInt64) >>> 32).toUInt32
  let carry : UInt32 := if lo == 0 then 0 else 1
  let t := hi + qpHi + carry
  refine (s_mulLo hv hw).trans ?_
  generalize hm17 : regMapSet m 17 lo = m17
  have hp17 : ∀ r : UInt8, r.toNat < 17 → m17 r = m r :=
    fun r hr => by rw [← hm17, rm_ne_of_lt17 hr (by decide)]
  have h17_17 : m17 17 = lo := by rw [← hm17, rm_eq]
  clear hm17
  refine (s_mulHi (by rw [hp17 15 (by decide), hv]) (by rw [hp17 16 (by decide), hw])).trans ?_
  generalize hm18 : regMapSet m17 18 hi = m18
  have hp18 : ∀ r : UInt8, r.toNat < 17 → m18 r = m r :=
    fun r hr => by rw [← hm18, rm_ne_of_lt17 hr (by decide), hp17 r hr]
  have h18_17 : m18 17 = lo := by rw [← hm18, rm_ne _ _ _ _ rfl, h17_17]
  have h18_18 : m18 18 = hi := by rw [← hm18, rm_eq]
  clear hm18
  refine (s_mulLo h18_17 (by rw [hp18 6 (by decide), hmu])).trans ?_
  generalize hm19 : regMapSet m18 19 q = m19
  have hp19 : ∀ r : UInt8, r.toNat < 17 → m19 r = m r :=
    fun r hr => by rw [← hm19, rm_ne_of_lt17 hr (by decide), hp18 r hr]
  have h19_17 : m19 17 = lo := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_17]
  have h19_18 : m19 18 = hi := by rw [← hm19, rm_ne _ _ _ _ rfl, h18_18]
  have h19_19 : m19 19 = q := by rw [← hm19, rm_eq]
  clear hm19
  refine (s_mulHi h19_19 (by rw [hp19 5 (by decide), hp])).trans ?_
  generalize hm20 : regMapSet m19 20 qpHi = m20
  have hp20 : ∀ r : UInt8, r.toNat < 17 → m20 r = m r :=
    fun r hr => by rw [← hm20, rm_ne_of_lt17 hr (by decide), hp19 r hr]
  have h20_17 : m20 17 = lo := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_17]
  have h20_18 : m20 18 = hi := by rw [← hm20, rm_ne _ _ _ _ rfl, h19_18]
  have h20_20 : m20 20 = qpHi := by rw [← hm20, rm_eq]
  clear hm20
  refine (s_cmpEq h20_17 (by rw [hp20 3 (by decide), h0])).trans ?_
  generalize hm21 : regMapSet m20 21 (if lo == 0 then 1 else 0) = m21
  have hp21 : ∀ r : UInt8, r.toNat < 17 → m21 r = m r :=
    fun r hr => by rw [← hm21, rm_ne_of_lt17 hr (by decide), hp20 r hr]
  have h21_18 : m21 18 = hi := by rw [← hm21, rm_ne _ _ _ _ rfl, h20_18]
  have h21_20 : m21 20 = qpHi := by rw [← hm21, rm_ne _ _ _ _ rfl, h20_20]
  have h21_21 : m21 21 = (if lo == 0 then 1 else 0) := by rw [← hm21, rm_eq]
  clear hm21
  refine (s_select (by rw [hp21 3 (by decide), h0]) (by rw [hp21 4 (by decide), h1]) h21_21
    (gpu_carry_eq lo)).trans ?_
  generalize hm22 : regMapSet m21 22 carry = m22
  have hp22 : ∀ r : UInt8, r.toNat < 17 → m22 r = m r :=
    fun r hr => by rw [← hm22, rm_ne_of_lt17 hr (by decide), hp21 r hr]
  have h22_18 : m22 18 = hi := by rw [← hm22, rm_ne _ _ _ _ rfl, h21_18]
  have h22_20 : m22 20 = qpHi := by rw [← hm22, rm_ne _ _ _ _ rfl, h21_20]
  have h22_22 : m22 22 = carry := by rw [← hm22, rm_eq]
  clear hm22
  refine (s_add h22_18 h22_20).trans ?_
  generalize hm23 : regMapSet m22 23 (hi + qpHi) = m23
  have hp23 : ∀ r : UInt8, r.toNat < 17 → m23 r = m r :=
    fun r hr => by rw [← hm23, rm_ne_of_lt17 hr (by decide), hp22 r hr]
  have h23_22 : m23 22 = carry := by rw [← hm23, rm_ne _ _ _ _ rfl, h22_22]
  have h23_23 : m23 23 = hi + qpHi := by rw [← hm23, rm_eq]
  clear hm23
  refine (s_add h23_23 h23_22).trans ?_
  generalize hm24 : regMapSet m23 24 t = m24
  have hp24 : ∀ r : UInt8, r.toNat < 17 → m24 r = m r :=
    fun r hr => by rw [← hm24, rm_ne_of_lt17 hr (by decide), hp23 r hr]
  have h24_24 : m24 24 = t := by rw [← hm24, rm_eq]
  clear hm24
  refine (s_sub h24_24 (by rw [hp24 5 (by decide), hp])).trans ?_
  generalize hm25 : regMapSet m24 25 (t - babyBearPrime) = m25
  have hp25 : ∀ r : UInt8, r.toNat < 17 → m25 r = m r :=
    fun r hr => by rw [← hm25, rm_ne_of_lt17 hr (by decide), hp24 r hr]
  have h25_24 : m25 24 = t := by rw [← hm25, rm_ne _ _ _ _ rfl, h24_24]
  have h25_25 : m25 25 = t - babyBearPrime := by rw [← hm25, rm_eq]
  clear hm25
  refine (s_cmpLt h25_24 (by rw [hp25 5 (by decide), hp])).trans ?_
  generalize hm26 : regMapSet m25 26 (if t < babyBearPrime then 1 else 0) = m26
  have hp26 : ∀ r : UInt8, r.toNat < 17 → m26 r = m r :=
    fun r hr => by rw [← hm26, rm_ne_of_lt17 hr (by decide), hp25 r hr]
  have h26_24 : m26 24 = t := by rw [← hm26, rm_ne _ _ _ _ rfl, h25_24]
  have h26_25 : m26 25 = t - babyBearPrime := by rw [← hm26, rm_ne _ _ _ _ rfl, h25_25]
  have h26_26 : m26 26 = (if t < babyBearPrime then 1 else 0) := by rw [← hm26, rm_eq]
  clear hm26
  refine (s_select h26_24 h26_25 h26_26 (gpu_condSub_eq t)).trans ?_
  generalize hm27 : regMapSet m26 27 (if t < babyBearPrime then t else t - babyBearPrime) = m27
  have hp27 : ∀ r : UInt8, r.toNat < 17 → m27 r = m r :=
    fun r hr => by rw [← hm27, rm_ne_of_lt17 hr (by decide), hp26 r hr]
  have h27_27 : m27 27 = bbMontMul v w := by rw [← hm27, rm_eq]; rfl
  clear hm27
  exact execOpsMap_add_sub_store gridX gid lid grp push m27 inp tws out u (bbMontMul v w) i0 i1
    (by rw [hp27 5 (by decide), hp]) (by rw [hp27 12 (by decide), hi0])
    (by rw [hp27 13 (by decide), hi1]) (by rw [hp27 14 (by decide), hu]) h27_27

/-- Exact per-lane functional equivalence between `babyBearNttButterflyKernel` and the
reference BabyBear Montgomery butterfly step (`bbAdd u (bbMontMul v w)`, `bbSub u (bbMontMul v w)`). -/
theorem babyBearNttButterflyKernel_lane_eq
    (gridX gid logHalf halfMask : UInt32) (inp tws out : List UInt32) :
    execLane babyBearNttButterflyKernel gridX gid [logHalf, halfMask] [inp, tws, out] =
      [inp, tws, bbNttButterflyStep gid logHalf halfMask inp tws out] := by
  unfold execLane bbNttButterflyStep
  rw [execOps_eq_map _ _ _ _ _ babyBearNttButterflyKernel.numRegs _ (fun _ => 0) _ _
      (by simp [babyBearNttButterflyKernel]) (getReg_replicate_zero _) (by decide)]
  unfold babyBearNttButterflyKernel
  dsimp only
  let j := gid &&& halfMask
  let block := gid >>> (logHalf &&& 31)
  let half := halfMask + 1
  let log2Half := logHalf + 1
  let base := block <<< (log2Half &&& 31)
  let i0 := base ||| j
  let i1 := i0 ||| half
  let u := (inp[i0.toNat]?).getD 0
  let v := (inp[i1.toNat]?).getD 0
  let w := (tws[j.toNat]?).getD 0
  refine s_gid.trans ?_
  generalize hm0 : regMapSet (fun _ => 0) 0 gid = m0
  have h0_0 : m0 0 = gid := by rw [← hm0, rm_eq]
  clear hm0
  refine (s_push (v := logHalf) rfl).trans ?_
  generalize hm1 : regMapSet m0 1 logHalf = m1
  have h1_0 : m1 0 = gid := by rw [← hm1, rm_ne _ _ _ _ rfl, h0_0]
  have h1_1 : m1 1 = logHalf := by rw [← hm1, rm_eq]
  clear hm1
  refine (s_push (v := halfMask) rfl).trans ?_
  generalize hm2 : regMapSet m1 2 halfMask = m2
  have h2_0 : m2 0 = gid := by rw [← hm2, rm_ne _ _ _ _ rfl, h1_0]
  have h2_1 : m2 1 = logHalf := by rw [← hm2, rm_ne _ _ _ _ rfl, h1_1]
  have h2_2 : m2 2 = halfMask := by rw [← hm2, rm_eq]
  clear hm2
  refine s_const.trans ?_
  generalize hm3 : regMapSet m2 3 0 = m3
  have h3_0 : m3 0 = gid := by rw [← hm3, rm_ne _ _ _ _ rfl, h2_0]
  have h3_1 : m3 1 = logHalf := by rw [← hm3, rm_ne _ _ _ _ rfl, h2_1]
  have h3_2 : m3 2 = halfMask := by rw [← hm3, rm_ne _ _ _ _ rfl, h2_2]
  have h3_3 : m3 3 = 0 := by rw [← hm3, rm_eq]
  clear hm3
  refine s_const.trans ?_
  generalize hm4 : regMapSet m3 4 1 = m4
  have h4_0 : m4 0 = gid := by rw [← hm4, rm_ne _ _ _ _ rfl, h3_0]
  have h4_1 : m4 1 = logHalf := by rw [← hm4, rm_ne _ _ _ _ rfl, h3_1]
  have h4_2 : m4 2 = halfMask := by rw [← hm4, rm_ne _ _ _ _ rfl, h3_2]
  have h4_3 : m4 3 = 0 := by rw [← hm4, rm_ne _ _ _ _ rfl, h3_3]
  have h4_4 : m4 4 = 1 := by rw [← hm4, rm_eq]
  clear hm4
  refine s_const.trans ?_
  generalize hm5 : regMapSet m4 5 babyBearPrime = m5
  have h5_0 : m5 0 = gid := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_0]
  have h5_1 : m5 1 = logHalf := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_1]
  have h5_2 : m5 2 = halfMask := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_2]
  have h5_3 : m5 3 = 0 := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_3]
  have h5_4 : m5 4 = 1 := by rw [← hm5, rm_ne _ _ _ _ rfl, h4_4]
  have h5_5 : m5 5 = babyBearPrime := by rw [← hm5, rm_eq]
  clear hm5
  refine s_const.trans ?_
  generalize hm6 : regMapSet m5 6 babyBearMu = m6
  have h6_0 : m6 0 = gid := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_0]
  have h6_1 : m6 1 = logHalf := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_1]
  have h6_2 : m6 2 = halfMask := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_2]
  have h6_3 : m6 3 = 0 := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_3]
  have h6_4 : m6 4 = 1 := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_4]
  have h6_5 : m6 5 = babyBearPrime := by rw [← hm6, rm_ne _ _ _ _ rfl, h5_5]
  have h6_6 : m6 6 = babyBearMu := by rw [← hm6, rm_eq]
  clear hm6
  refine (s_and h6_0 h6_2).trans ?_
  generalize hm7 : regMapSet m6 7 j = m7
  have h7_0 : m7 0 = gid := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_0]
  have h7_1 : m7 1 = logHalf := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_1]
  have h7_2 : m7 2 = halfMask := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_2]
  have h7_3 : m7 3 = 0 := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_3]
  have h7_4 : m7 4 = 1 := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_4]
  have h7_5 : m7 5 = babyBearPrime := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_5]
  have h7_6 : m7 6 = babyBearMu := by rw [← hm7, rm_ne _ _ _ _ rfl, h6_6]
  have h7_7 : m7 7 = j := by rw [← hm7, rm_eq]
  clear hm7
  refine (s_shr h7_0 h7_1).trans ?_
  generalize hm8 : regMapSet m7 8 block = m8
  have h8_1 : m8 1 = logHalf := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_1]
  have h8_2 : m8 2 = halfMask := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_2]
  have h8_3 : m8 3 = 0 := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_3]
  have h8_4 : m8 4 = 1 := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_4]
  have h8_5 : m8 5 = babyBearPrime := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_5]
  have h8_6 : m8 6 = babyBearMu := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_6]
  have h8_7 : m8 7 = j := by rw [← hm8, rm_ne _ _ _ _ rfl, h7_7]
  have h8_8 : m8 8 = block := by rw [← hm8, rm_eq]
  clear hm8
  refine (s_add h8_2 h8_4).trans ?_
  generalize hm9 : regMapSet m8 9 half = m9
  have h9_1 : m9 1 = logHalf := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_1]
  have h9_3 : m9 3 = 0 := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_3]
  have h9_4 : m9 4 = 1 := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_4]
  have h9_5 : m9 5 = babyBearPrime := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_5]
  have h9_6 : m9 6 = babyBearMu := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_6]
  have h9_7 : m9 7 = j := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_7]
  have h9_8 : m9 8 = block := by rw [← hm9, rm_ne _ _ _ _ rfl, h8_8]
  have h9_9 : m9 9 = half := by rw [← hm9, rm_eq]
  clear hm9
  refine (s_add h9_1 h9_4).trans ?_
  generalize hm10 : regMapSet m9 10 log2Half = m10
  have h10_3 : m10 3 = 0 := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_3]
  have h10_4 : m10 4 = 1 := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_4]
  have h10_5 : m10 5 = babyBearPrime := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_5]
  have h10_6 : m10 6 = babyBearMu := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_6]
  have h10_7 : m10 7 = j := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_7]
  have h10_8 : m10 8 = block := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_8]
  have h10_9 : m10 9 = half := by rw [← hm10, rm_ne _ _ _ _ rfl, h9_9]
  have h10_10 : m10 10 = log2Half := by rw [← hm10, rm_eq]
  clear hm10
  refine (s_shl h10_8 h10_10).trans ?_
  generalize hm11 : regMapSet m10 11 base = m11
  have h11_3 : m11 3 = 0 := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_3]
  have h11_4 : m11 4 = 1 := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_4]
  have h11_5 : m11 5 = babyBearPrime := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_5]
  have h11_6 : m11 6 = babyBearMu := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_6]
  have h11_7 : m11 7 = j := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_7]
  have h11_9 : m11 9 = half := by rw [← hm11, rm_ne _ _ _ _ rfl, h10_9]
  have h11_11 : m11 11 = base := by rw [← hm11, rm_eq]
  clear hm11
  refine (s_or h11_11 h11_7).trans ?_
  generalize hm12 : regMapSet m11 12 i0 = m12
  have h12_3 : m12 3 = 0 := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_3]
  have h12_4 : m12 4 = 1 := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_4]
  have h12_5 : m12 5 = babyBearPrime := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_5]
  have h12_6 : m12 6 = babyBearMu := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_6]
  have h12_7 : m12 7 = j := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_7]
  have h12_9 : m12 9 = half := by rw [← hm12, rm_ne _ _ _ _ rfl, h11_9]
  have h12_12 : m12 12 = i0 := by rw [← hm12, rm_eq]
  clear hm12
  refine (s_or h12_12 h12_9).trans ?_
  generalize hm13 : regMapSet m12 13 i1 = m13
  have h13_3 : m13 3 = 0 := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_3]
  have h13_4 : m13 4 = 1 := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_4]
  have h13_5 : m13 5 = babyBearPrime := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_5]
  have h13_6 : m13 6 = babyBearMu := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_6]
  have h13_7 : m13 7 = j := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_7]
  have h13_12 : m13 12 = i0 := by rw [← hm13, rm_ne _ _ _ _ rfl, h12_12]
  have h13_13 : m13 13 = i1 := by rw [← hm13, rm_eq]
  clear hm13
  refine (s_load h13_12 (v := u) rfl).trans ?_
  generalize hm14 : regMapSet m13 14 u = m14
  have h14_3 : m14 3 = 0 := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_3]
  have h14_4 : m14 4 = 1 := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_4]
  have h14_5 : m14 5 = babyBearPrime := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_5]
  have h14_6 : m14 6 = babyBearMu := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_6]
  have h14_7 : m14 7 = j := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_7]
  have h14_12 : m14 12 = i0 := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_12]
  have h14_13 : m14 13 = i1 := by rw [← hm14, rm_ne _ _ _ _ rfl, h13_13]
  have h14_14 : m14 14 = u := by rw [← hm14, rm_eq]
  clear hm14
  refine (s_load h14_13 (v := v) rfl).trans ?_
  generalize hm15 : regMapSet m14 15 v = m15
  have h15_3 : m15 3 = 0 := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_3]
  have h15_4 : m15 4 = 1 := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_4]
  have h15_5 : m15 5 = babyBearPrime := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_5]
  have h15_6 : m15 6 = babyBearMu := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_6]
  have h15_7 : m15 7 = j := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_7]
  have h15_12 : m15 12 = i0 := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_12]
  have h15_13 : m15 13 = i1 := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_13]
  have h15_14 : m15 14 = u := by rw [← hm15, rm_ne _ _ _ _ rfl, h14_14]
  have h15_15 : m15 15 = v := by rw [← hm15, rm_eq]
  clear hm15
  refine (s_load h15_7 (v := w) rfl).trans ?_
  generalize hm16 : regMapSet m15 16 w = m16
  have h16_3 : m16 3 = 0 := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_3]
  have h16_4 : m16 4 = 1 := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_4]
  have h16_5 : m16 5 = babyBearPrime := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_5]
  have h16_6 : m16 6 = babyBearMu := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_6]
  have h16_12 : m16 12 = i0 := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_12]
  have h16_13 : m16 13 = i1 := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_13]
  have h16_14 : m16 14 = u := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_14]
  have h16_15 : m16 15 = v := by rw [← hm16, rm_ne _ _ _ _ rfl, h15_15]
  have h16_16 : m16 16 = w := by rw [← hm16, rm_eq]
  clear hm16
  exact execOpsMap_ntt_body _ _ _ _ _ m16 inp tws out i0 i1 u v w
    h16_3 h16_4 h16_5 h16_6 h16_12 h16_13 h16_14 h16_15 h16_16

/-! ## 10. Concrete 16-Point Radix-2 BabyBear NTT / INTT Verification -/

/-- Primitive 16th root of unity in BabyBear (`31^((p - 1) / 16) mod p = 0x0BB4C4E4`). -/
def babyBearOmega16 : UInt32 := 0x0BB4C4E4

/-- Multiplicative inverse of `babyBearOmega16` modulo `babyBearPrime` (`0x21CEED5A`). -/
def babyBearOmega16Inv : UInt32 := 0x21CEED5A

/-- Multiplicative inverse of `16` modulo `babyBearPrime` (`16⁻¹ mod p = 0x70800001`). -/
def babyBearInv16 : UInt32 := 0x70800001

/-- Verification that `babyBearOmega16` is a primitive 16th root of unity in BabyBear
(`ω⁸ ≡ p - 1`, `ω¹⁶ ≡ 1`), with exact inverses `babyBearOmega16Inv` and `babyBearInv16`. -/
theorem babyBearOmega16_spec :
    babyBearOmega16.toNat < babyBearPrime.toNat ∧
    babyBearOmega16Inv.toNat < babyBearPrime.toNat ∧
    babyBearInv16.toNat < babyBearPrime.toNat ∧
    (babyBearOmega16.toNat ^ 8) % babyBearPrime.toNat = babyBearPrime.toNat - 1 ∧
    (babyBearOmega16.toNat ^ 16) % babyBearPrime.toNat = 1 ∧
    (babyBearOmega16.toNat * babyBearOmega16Inv.toNat) % babyBearPrime.toNat = 1 ∧
    (16 * babyBearInv16.toNat) % babyBearPrime.toNat = 1 := by
  decide

/-- 4-bit reversal permutation of a 16-element `UInt32` buffer for DIT radix-2 NTT. -/
def bitRev16 (xs : List UInt32) : List UInt32 :=
  [ (xs[0]?).getD 0,  (xs[8]?).getD 0,  (xs[4]?).getD 0,  (xs[12]?).getD 0
  , (xs[2]?).getD 0,  (xs[10]?).getD 0, (xs[6]?).getD 0,  (xs[14]?).getD 0
  , (xs[1]?).getD 0,  (xs[9]?).getD 0,  (xs[5]?).getD 0,  (xs[13]?).getD 0
  , (xs[3]?).getD 0,  (xs[11]?).getD 0, (xs[7]?).getD 0,  (xs[15]?).getD 0 ]

/-- Tail-recursive generator for Montgomery powers `[1, step, step², ..., step^(n-1)]`. -/
def bbMontPowersAux (step cur : UInt32) (rem : Nat) (accRev : List UInt32) : List UInt32 :=
  match rem with
  | 0 => accRev.reverse
  | rem' + 1 => bbMontPowersAux step (bbMontMul cur step) rem' (cur :: accRev)

def bbMontPowers (step : UInt32) (n : Nat) : List UInt32 :=
  bbMontPowersAux step babyBearR n []

/-- Executes one radix-2 BabyBear NTT butterfly stage on a 16-element Montgomery-form
vector using `execGrid babyBearNttButterflyKernel 8`. -/
def runBabyBearNtt16Stage (logHalf halfMask : UInt32) (twiddles cur : List UInt32) : List UInt32 :=
  let out0 : List UInt32 := List.replicate 16 0
  let mem' := execGrid babyBearNttButterflyKernel 8 [logHalf, halfMask] [cur, twiddles, out0]
  (mem'[2]?).getD []

/-- Runs the 4 DIT butterfly stages of a 16-point radix-2 BabyBear NTT in Montgomery form
using `execGrid babyBearNttButterflyKernel 8`. -/
def runBabyBearNtt16Stages (omega : UInt32) (xs : List UInt32) : List UInt32 :=
  let w1 := bbToMont omega
  let w2 := bbMontMul w1 w1
  let w4 := bbMontMul w2 w2
  let tw0 := [babyBearR]
  let tw1 := [babyBearR, w4]
  let tw2 := bbMontPowers w2 4
  let tw3 := bbMontPowers w1 8
  let s0 := (bitRev16 xs).map bbToMont
  let s1 := runBabyBearNtt16Stage 0 0 tw0 s0
  let s2 := runBabyBearNtt16Stage 1 1 tw1 s1
  let s3 := runBabyBearNtt16Stage 2 3 tw2 s2
  runBabyBearNtt16Stage 3 7 tw3 s3

/-- 16-point forward radix-2 BabyBear NTT: runs 4 stages of `babyBearNttButterflyKernel`
in Montgomery form and converts back to standard form via `babyBearMontMulKernel`. -/
def runBabyBearNtt16 (coeffs : List UInt32) : List UInt32 :=
  let montOut := runBabyBearNtt16Stages babyBearOmega16 coeffs
  let ones := List.replicate 16 1
  let zeros := List.replicate 16 0
  let mem' := execGrid babyBearMontMulKernel 16 [16] [montOut, ones, zeros]
  (mem'[2]?).getD []

/-- 16-point inverse radix-2 BabyBear NTT: runs 4 inverse stages of
`babyBearNttButterflyKernel` in Montgomery form and scales by `16⁻¹` (while exiting
Montgomery form) via `execGrid babyBearMontMulKernel 16`. -/
def runBabyBearIntt16 (evals : List UInt32) : List UInt32 :=
  let montOut := runBabyBearNtt16Stages babyBearOmega16Inv evals
  let inv16s := List.replicate 16 babyBearInv16
  let zeros := List.replicate 16 0
  let mem' := execGrid babyBearMontMulKernel 16 [16] [montOut, inv16s, zeros]
  (mem'[2]?).getD []

private def bbMontMulGridAux (n : UInt32) (as bs : List UInt32)
    (cur rem : Nat) (out : List UInt32) : List UInt32 :=
  match rem with
  | 0 => out
  | rem' + 1 =>
    bbMontMulGridAux n as bs (cur + 1) rem' (bbMontMulStep (UInt32.ofNat cur) n as bs out)

private theorem execGridAux_babyBearMontMulKernel (gridX n : UInt32)
    (as bs : List UInt32) (cur rem : Nat) (out : List UInt32) :
    execGridAux babyBearMontMulKernel gridX [n] cur rem [as, bs, out] =
      [as, bs, bbMontMulGridAux n as bs cur rem out] := by
  induction rem generalizing cur out with
  | zero => rfl
  | succ rem' ih =>
    dsimp only [execGridAux, bbMontMulGridAux]
    rw [execLane_babyBearMontMulKernel_eq]
    exact ih (cur + 1) _

private def bbNttButterflyGridAux (logHalf halfMask : UInt32) (inp tws : List UInt32)
    (cur rem : Nat) (out : List UInt32) : List UInt32 :=
  match rem with
  | 0 => out
  | rem' + 1 =>
    bbNttButterflyGridAux logHalf halfMask inp tws (cur + 1) rem'
      (bbNttButterflyStep (UInt32.ofNat cur) logHalf halfMask inp tws out)

private theorem execGridAux_babyBearNttButterflyKernel (gridX logHalf halfMask : UInt32)
    (inp tws : List UInt32) (cur rem : Nat) (out : List UInt32) :
    execGridAux babyBearNttButterflyKernel gridX [logHalf, halfMask] cur rem [inp, tws, out] =
      [inp, tws, bbNttButterflyGridAux logHalf halfMask inp tws cur rem out] := by
  induction rem generalizing cur out with
  | zero => rfl
  | succ rem' ih =>
    dsimp only [execGridAux, bbNttButterflyGridAux]
    rw [babyBearNttButterflyKernel_lane_eq]
    exact ih (cur + 1) _

private theorem runBabyBearNtt16Stage_eq (logHalf halfMask : UInt32) (twiddles cur : List UInt32) :
    runBabyBearNtt16Stage logHalf halfMask twiddles cur =
      bbNttButterflyGridAux logHalf halfMask cur twiddles 0 8 (List.replicate 16 0) := by
  unfold runBabyBearNtt16Stage execGrid
  simp only [execGridAux_babyBearNttButterflyKernel,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private def bbNtt16StagesFast (omega : UInt32) (xs : List UInt32) : List UInt32 :=
  let w1 := bbToMont omega
  let w2 := bbMontMul w1 w1
  let w4 := bbMontMul w2 w2
  let tw0 := [babyBearR]
  let tw1 := [babyBearR, w4]
  let tw2 := bbMontPowers w2 4
  let tw3 := bbMontPowers w1 8
  let s0 := (bitRev16 xs).map bbToMont
  let s1 := bbNttButterflyGridAux 0 0 s0 tw0 0 8 (List.replicate 16 0)
  let s2 := bbNttButterflyGridAux 1 1 s1 tw1 0 8 (List.replicate 16 0)
  let s3 := bbNttButterflyGridAux 2 3 s2 tw2 0 8 (List.replicate 16 0)
  bbNttButterflyGridAux 3 7 s3 tw3 0 8 (List.replicate 16 0)

private theorem runBabyBearNtt16Stages_eq (omega : UInt32) (xs : List UInt32) :
    runBabyBearNtt16Stages omega xs = bbNtt16StagesFast omega xs := by
  unfold runBabyBearNtt16Stages bbNtt16StagesFast
  simp only [runBabyBearNtt16Stage_eq]

private theorem runBabyBearNtt16_eq (coeffs : List UInt32) :
    runBabyBearNtt16 coeffs =
      bbMontMulGridAux 16 (bbNtt16StagesFast babyBearOmega16 coeffs)
        (List.replicate 16 1) 0 16 (List.replicate 16 0) := by
  unfold runBabyBearNtt16 execGrid
  simp only [runBabyBearNtt16Stages_eq, execGridAux_babyBearMontMulKernel,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem runBabyBearIntt16_eq (evals : List UInt32) :
    runBabyBearIntt16 evals =
      bbMontMulGridAux 16 (bbNtt16StagesFast babyBearOmega16Inv evals)
        (List.replicate 16 babyBearInv16) 0 16 (List.replicate 16 0) := by
  unfold runBabyBearIntt16 execGrid
  simp only [runBabyBearNtt16Stages_eq, execGridAux_babyBearMontMulKernel,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

/-- Concrete 16-element BabyBear polynomial witness (including boundary element `p - 1`). -/
def babyBearNtt16WitnessPoly : List UInt32 :=
  [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 2013265920]

/-- Expected forward 16-point BabyBear NTT evaluations of `babyBearNtt16WitnessPoly`. -/
def babyBearNtt16WitnessEvals : List UInt32 :=
  [281, 1047592659, 289504606, 147207607, 931528460, 1339268783, 1174730937, 1268177234,
   23, 1068293857, 1304247404, 1032016051, 1081737413, 529224774, 1258048799, 1621282575]

private theorem babyBearNtt16_fwd_witness :
    runBabyBearNtt16 babyBearNtt16WitnessPoly = babyBearNtt16WitnessEvals := by
  rw [runBabyBearNtt16_eq]
  unfold bbNtt16StagesFast
  dsimp only
  have hw1 : bbToMont babyBearOmega16 = 1594287233 := by decide
  have hw2 : bbMontMul 1594287233 1594287233 = 1032137103 := by decide
  have hw4 : bbMontMul 1032137103 1032137103 = 473486609 := by decide
  have htw2 : bbMontPowers 1032137103 4 = [268435454, 1032137103, 473486609, 1964242958] := by decide
  have htw3 : bbMontPowers 1594287233 8 =
      [268435454, 1594287233, 1032137103, 1173759574, 473486609, 1844575452, 1964242958, 270522423] := by
    decide
  have hs0 : (bitRev16 babyBearNtt16WitnessPoly).map bbToMont =
      [268435454, 1073741784, 1879048178, 1879048114, 805306362, 1744830403, 1476394981, 1476394917,
       536870908, 134217679, 939524073, 939524009, 1342177270, 268435390, 536870876, 1744830467] := by
    decide
  rw [hw1, hw2, hw4, htw2, htw3, hs0]
  have hs1 : bbNttButterflyGridAux 0 0
      [268435454, 1073741784, 1879048178, 1879048114, 805306362, 1744830403, 1476394981, 1476394917,
       536870908, 134217679, 939524073, 939524009, 1342177270, 268435390, 536870876, 1744830467]
      [babyBearR] 0 8 (List.replicate 16 0) =
      [1342177238, 1207959591, 1744830371, 64, 536870844, 1073741880, 939523977, 64,
       671088587, 402653229, 1879048082, 64, 1610612660, 1073741880, 268435422, 805306330] := by
    decide
  rw [hs1]
  have hs2 : bbNttButterflyGridAux 1 1
      [1342177238, 1207959591, 1744830371, 64, 536870844, 1073741880, 939523977, 64,
       671088587, 402653229, 1879048082, 64, 1610612660, 1073741880, 268435422, 805306330]
      [babyBearR, 473486609] 0 8 (List.replicate 16 0) =
      [1073741688, 1096222768, 1610612788, 1319696414, 1476394821, 962005057, 1610612788, 1185478703,
       536870748, 290916406, 805306426, 514390052, 1879048082, 1543437158, 1342177238, 604046602] := by
    decide
  rw [hs2]
  have hs3 : bbNttButterflyGridAux 2 3
      [1073741688, 1096222768, 1610612788, 1319696414, 1476394821, 962005057, 1610612788, 1185478703,
       536870748, 290916406, 805306426, 514390052, 1879048082, 1543437158, 1342177238, 604046602]
      [268435454, 1032137103, 473486609, 1964242958] 0 8 (List.replicate 16 0) =
      [536870588, 1903803953, 313263777, 1829169177, 1610612788, 288641583, 894695878, 810223651,
       402652909, 758661288, 208709001, 234795734, 671088587, 1836437445, 1401903851, 793984370] := by
    decide
  rw [hs3]
  have hs4 : bbNttButterflyGridAux 3 7
      [536870588, 1903803953, 313263777, 1829169177, 1610612788, 288641583, 894695878, 810223651,
       402652909, 758661288, 208709001, 234795734, 671088587, 1836437445, 1401903851, 793984370]
      [268435454, 1594287233, 1032137103, 1173759574, 473486609, 1844575452, 1964242958, 270522423]
      0 8 (List.replicate 16 0) =
      [939523497, 181054766, 1664091551, 1565005298, 1368182487, 1303642833, 715132808, 1052651620,
       134217679, 1613287219, 975701924, 80067135, 1853043089, 1286906254, 1074258948, 567795682] := by
    decide
  rw [hs4]
  decide

private theorem babyBearNtt16_inv_witness :
    runBabyBearIntt16 babyBearNtt16WitnessEvals = babyBearNtt16WitnessPoly := by
  rw [runBabyBearIntt16_eq]
  unfold bbNtt16StagesFast
  dsimp only
  have hw1 : bbToMont babyBearOmega16Inv = 1742743498 := by decide
  have hw2 : bbMontMul 1742743498 1742743498 = 49022963 := by decide
  have hw4 : bbMontMul 49022963 49022963 = 1539779312 := by decide
  have htw2 : bbMontPowers 49022963 4 = [268435454, 49022963, 1539779312, 981128818] := by decide
  have htw3 : bbMontPowers 1742743498 8 =
      [268435454, 1742743498, 49022963, 168690469, 1539779312, 839506347, 981128818, 418978688] := by
    decide
  have hs0 : (bitRev16 babyBearNtt16WitnessEvals).map bbToMont =
      [939523497, 134217679, 1368182487, 1853043089, 1664091551, 975701924, 715132808, 1074258948,
       181054766, 1613287219, 1303642833, 1286906254, 1565005298, 80067135, 1052651620, 567795682] := by
    decide
  rw [hw1, hw2, hw4, htw2, htw3, hs0]
  have hs1 : bbNttButterflyGridAux 0 0
      [939523497, 134217679, 1368182487, 1853043089, 1664091551, 975701924, 715132808, 1074258948,
       181054766, 1613287219, 1303642833, 1286906254, 1565005298, 80067135, 1052651620, 567795682]
      [babyBearR] 0 8 (List.replicate 16 0) =
      [1073741176, 805305818, 1207959655, 1528405319, 626527554, 688389627, 1789391756, 1654139781,
       1794341985, 581033468, 577283166, 16736579, 1645072433, 1484938163, 1620447302, 484855938] := by
    decide
  rw [hs1]
  have hs2 : bbNttButterflyGridAux 1 1
      [1073741176, 805305818, 1207959655, 1528405319, 626527554, 688389627, 1789391756, 1654139781,
       1794341985, 581033468, 577283166, 16736579, 1645072433, 1484938163, 1620447302, 484855938]
      [babyBearR, 1539779312] 0 8 (List.replicate 16 0) =
      [268434910, 134217071, 1879047442, 1476394565, 402653389, 1272084452, 850401719, 104694802,
       358359230, 1078886205, 1217058819, 83180731, 1252253814, 304661937, 24625131, 651948468] := by
    decide
  rw [hs2]
  have hs3 : bbNttButterflyGridAux 2 3
      [268434910, 134217071, 1879047442, 1476394565, 402653389, 1272084452, 850401719, 104694802,
       358359230, 1078886205, 1217058819, 83180731, 1252253814, 304661937, 24625131, 651948468]
      [268435454, 49022963, 1539779312, 981128818] 0 8 (List.replicate 16 0) =
      [671088299, 1342176854, 268434910, 805305754, 1879047442, 939523209, 1476394053, 134217455,
       1610613044, 1937378270, 734936123, 1476450970, 1119371337, 220394140, 1699181515, 703176413] := by
    decide
  rw [hs3]
  have hs4 : bbNttButterflyGridAux 3 7
      [671088299, 1342176854, 268434910, 805305754, 1879047442, 939523209, 1476394053, 134217455,
       1610613044, 1937378270, 734936123, 1476450970, 1119371337, 220394140, 1699181515, 703176413]
      [268435454, 1742743498, 49022963, 168690469, 1539779312, 839506347, 981128818, 418978688]
      0 8 (List.replicate 16 0) =
      [268435422, 536870844, 805306266, 1342177110, 1879047954, 939523721, 1476394565, 536870332,
       1073741176, 134216943, 1744829475, 268434398, 1879046930, 939522697, 1476393541, 1744830499] := by
    decide
  rw [hs4]
  decide

/-- Machine-checked kernel proof that the 16-point GPU NTT followed by 16-point GPU INTT
recovers the exact input polynomial over BabyBear. -/
theorem babyBearNtt16_roundtrip_witness :
    runBabyBearIntt16 (runBabyBearNtt16 babyBearNtt16WitnessPoly) =
      babyBearNtt16WitnessPoly := by
  rw [babyBearNtt16_fwd_witness, babyBearNtt16_inv_witness]

end IxOS.GpuIR
