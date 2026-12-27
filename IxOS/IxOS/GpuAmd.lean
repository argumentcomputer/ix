import IxOS.GpuIR

/-!
# AMD ROCm / HSA AQL Packet Codec & AMDGCN LLVM IR Emitter (`IxOS.GpuAmd`)

Provides two pure-Lean AMD GPU components with zero host dependencies:

1. **Part A — 64-byte HSA AQL `kernel_dispatch_packet_t` (`HsaAqlDispatchPacket`)**:
   Exact hardware user-mode queue packet layout for AMD ROCm / KFD dispatch rings, with
   canonical little-endian codec (`encodeAqlPacket` / `decodeAqlPacket`) and machine-checked
   size (`encodeAqlPacket_size`) and roundtrip (`decodeAqlPacket_encodeAqlPacket`) theorems.
2. **Part B — AMDGCN LLVM IR Emitter (`emitAmdgcnIr`)**:
   Lowers any `"IXGP"` v1/v2 `IxOS.GpuIR.GpuKernel` into `target triple = "amdgcn-amd-amdhsa"`
   LLVM IR (`define amdgpu_kernel void @ix_kernel(...)`) lowering all 27 `"IXGP"` v1/v2
   instructions via `IxOS.GpuIR.parseStmts` with `addrspace(1)` global buffers, `addrspace(3)`
   workgroup LDS (`@ix_lds`), `addrspace(5)` private register/predicate/loop-counter allocas,
   hardware `@llvm.amdgcn.workgroup.id.x()` / `@llvm.amdgcn.workitem.id.x()` /
   `@llvm.amdgcn.dispatch.ptr()` / `@llvm.amdgcn.s.barrier()` intrinsics, predicated lane
   activity (`%active`) so workgroup barriers execute uniformly across all lanes, structured
   bounded loops, and bounds-checked memory accesses.
-/

set_option autoImplicit false

namespace IxOS.GpuAmd

open IxOS.GpuIR

/-! ## Part A: 64-Byte HSA AQL `kernel_dispatch_packet_t` -/

def aqlPacketSize : Nat := 64

/-- Standard HSA AQL packet type for kernel dispatch (`HSA_PACKET_TYPE_KERNEL_DISPATCH = 2`). -/
def hsaPacketTypeKernelDispatch : UInt16 := 2

/-- Standard HSA memory fence scopes (`NONE = 0`, `AGENT = 1`, `SYSTEM = 2`). -/
def hsaFenceScopeNone   : UInt16 := 0
def hsaFenceScopeAgent  : UInt16 := 1
def hsaFenceScopeSystem : UInt16 := 2

/-- Hardware-exact 64-byte HSA AQL `hsa_kernel_dispatch_packet_t` structure.

Byte offsets (little-endian):
- `0..1`   `header`
- `2..3`   `setup`
- `4..5`   `workgroupSizeX`
- `6..7`   `workgroupSizeY`
- `8..9`   `workgroupSizeZ`
- `10..11` `reserved0`
- `12..15` `gridSizeX`
- `16..19` `gridSizeY`
- `20..23` `gridSizeZ`
- `24..27` `privateSegmentSize`
- `28..31` `groupSegmentSize`
- `32..39` `kernelObject`
- `40..47` `kernargAddress`
- `48..55` `reserved2`
- `56..63` `completionSignal`
-/
structure HsaAqlDispatchPacket where
  header             : UInt16
  setup              : UInt16
  workgroupSizeX     : UInt16
  workgroupSizeY     : UInt16
  workgroupSizeZ     : UInt16
  reserved0          : UInt16
  gridSizeX          : UInt32
  gridSizeY          : UInt32
  gridSizeZ          : UInt32
  privateSegmentSize : UInt32
  groupSegmentSize   : UInt32
  kernelObject       : UInt64
  kernargAddress     : UInt64
  reserved2          : UInt64
  completionSignal   : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Packs the 16-bit HSA AQL packet header:
bits `[0..7]` = `packetType`, bit `8` = `barrier`,
bits `[9..10]` = `acquireScope`, bits `[11..12]` = `releaseScope`. -/
def mkAqlHeader
    (packetType   : UInt16 := hsaPacketTypeKernelDispatch)
    (barrier      : Bool   := false)
    (acquireScope : UInt16 := hsaFenceScopeSystem)
    (releaseScope : UInt16 := hsaFenceScopeSystem) : UInt16 :=
  (packetType &&& (0x00FF : UInt16)) |||
  ((if barrier then (1 : UInt16) else (0 : UInt16)) <<< (8 : UInt16)) |||
  ((acquireScope &&& (0x0003 : UInt16)) <<< (9 : UInt16)) |||
  ((releaseScope &&& (0x0003 : UInt16)) <<< (11 : UInt16))

/-- Constructs a standard HSA AQL `HSA_PACKET_TYPE_KERNEL_DISPATCH` (type `2`) packet. -/
def mkAqlDispatchPacket
    (dims               : UInt16 := 1)
    (workgroupSizeX     : UInt16)
    (workgroupSizeY     : UInt16 := 1)
    (workgroupSizeZ     : UInt16 := 1)
    (gridSizeX          : UInt32)
    (gridSizeY          : UInt32 := 1)
    (gridSizeZ          : UInt32 := 1)
    (privateSegmentSize : UInt32 := 0)
    (groupSegmentSize   : UInt32 := 0)
    (kernelObject       : UInt64)
    (kernargAddress     : UInt64)
    (completionSignal   : UInt64 := 0)
    (barrier            : Bool   := false)
    (acquireScope       : UInt16 := hsaFenceScopeSystem)
    (releaseScope       : UInt16 := hsaFenceScopeSystem) : HsaAqlDispatchPacket :=
  { header             := mkAqlHeader hsaPacketTypeKernelDispatch barrier acquireScope releaseScope
  , setup              := dims &&& (0x0003 : UInt16)
  , workgroupSizeX     := workgroupSizeX
  , workgroupSizeY     := workgroupSizeY
  , workgroupSizeZ     := workgroupSizeZ
  , reserved0          := 0
  , gridSizeX          := gridSizeX
  , gridSizeY          := gridSizeY
  , gridSizeZ          := gridSizeZ
  , privateSegmentSize := privateSegmentSize
  , groupSegmentSize   := groupSegmentSize
  , kernelObject       := kernelObject
  , kernargAddress     := kernargAddress
  , reserved2          := 0
  , completionSignal   := completionSignal }

def putU64LE (v : UInt64) : List UInt8 :=
  putU32LE (UInt32.ofNat (v.toNat % 4294967296)) ++
  putU32LE (UInt32.ofNat (v.toNat / 4294967296))

def getU64LE (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match getU32LE bs with
  | none => none
  | some (lo, r1) =>
    match getU32LE r1 with
    | none => none
    | some (hi, r2) =>
      some (UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat), r2)

def encodeAqlPacketBytes (p : HsaAqlDispatchPacket) : List UInt8 :=
  putU16LE p.header ++
  putU16LE p.setup ++
  putU16LE p.workgroupSizeX ++
  putU16LE p.workgroupSizeY ++
  putU16LE p.workgroupSizeZ ++
  putU16LE p.reserved0 ++
  putU32LE p.gridSizeX ++
  putU32LE p.gridSizeY ++
  putU32LE p.gridSizeZ ++
  putU32LE p.privateSegmentSize ++
  putU32LE p.groupSegmentSize ++
  putU64LE p.kernelObject ++
  putU64LE p.kernargAddress ++
  putU64LE p.reserved2 ++
  putU64LE p.completionSignal

/-- Encodes a 64-byte HSA AQL kernel dispatch packet in little-endian byte order. -/
def encodeAqlPacket (p : HsaAqlDispatchPacket) : ByteArray :=
  ByteArray.mk (encodeAqlPacketBytes p).toArray

/-- Decodes an exact 64-byte little-endian HSA AQL kernel dispatch packet. -/
def decodeAqlPacket (bs : ByteArray) : Option HsaAqlDispatchPacket :=
  if bs.size == aqlPacketSize then
    match getU16LE bs.data.toList with
    | none => none
    | some (hdr, r1) =>
      match getU16LE r1 with
      | none => none
      | some (stp, r2) =>
        match getU16LE r2 with
        | none => none
        | some (wgX, r3) =>
          match getU16LE r3 with
          | none => none
          | some (wgY, r4) =>
            match getU16LE r4 with
            | none => none
            | some (wgZ, r5) =>
              match getU16LE r5 with
              | none => none
              | some (res0, r6) =>
                match getU32LE r6 with
                | none => none
                | some (gX, r7) =>
                  match getU32LE r7 with
                  | none => none
                  | some (gY, r8) =>
                    match getU32LE r8 with
                    | none => none
                    | some (gZ, r9) =>
                      match getU32LE r9 with
                      | none => none
                      | some (privSz, r10) =>
                        match getU32LE r10 with
                        | none => none
                        | some (grpSz, r11) =>
                          match getU64LE r11 with
                          | none => none
                          | some (kObj, r12) =>
                            match getU64LE r12 with
                            | none => none
                            | some (kArg, r13) =>
                              match getU64LE r13 with
                              | none => none
                              | some (res2, r14) =>
                                match getU64LE r14 with
                                | some (sig, []) =>
                                  some { header             := hdr
                                       , setup              := stp
                                       , workgroupSizeX     := wgX
                                       , workgroupSizeY     := wgY
                                       , workgroupSizeZ     := wgZ
                                       , reserved0          := res0
                                       , gridSizeX          := gX
                                       , gridSizeY          := gY
                                       , gridSizeZ          := gZ
                                       , privateSegmentSize := privSz
                                       , groupSegmentSize   := grpSz
                                       , kernelObject       := kObj
                                       , kernargAddress     := kArg
                                       , reserved2          := res2
                                       , completionSignal   := sig }
                                | _ => none
  else
    none

/-! ### Part A Machine-Checked Proofs -/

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

private theorem getU64LE_putU64LE (v : UInt64) (rest : List UInt8) :
    getU64LE (putU64LE v ++ rest) = some (v, rest) := by
  unfold putU64LE getU64LE
  rw [List.append_assoc, getU32LE_putU32LE]
  dsimp only
  rw [getU32LE_putU32LE]
  dsimp only
  congr 1; congr 1
  apply UInt64.toNat_inj.mp
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  simp only [UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 4294967296 < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 4294967296 < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem encodeAqlPacket_size (p : HsaAqlDispatchPacket) :
    (encodeAqlPacket p).size = 64 := by
  simp [encodeAqlPacket, ByteArray.size, encodeAqlPacketBytes, putU16LE, putU32LE, putU64LE]

theorem decodeAqlPacket_encodeAqlPacket (p : HsaAqlDispatchPacket) :
    decodeAqlPacket (encodeAqlPacket p) = some p := by
  rcases p with ⟨hdr, stp, wgX, wgY, wgZ, res0, gX, gY, gZ, privSz, grpSz, kObj, kArg, res2, sig⟩
  unfold decodeAqlPacket
  rw [encodeAqlPacket_size]
  simp only [aqlPacketSize, beq_self_eq_true, ↓reduceIte]
  have hdata :
      (encodeAqlPacket ⟨hdr, stp, wgX, wgY, wgZ, res0, gX, gY, gZ, privSz, grpSz,
        kObj, kArg, res2, sig⟩).data.toList =
      encodeAqlPacketBytes ⟨hdr, stp, wgX, wgY, wgZ, res0, gX, gY, gZ, privSz, grpSz,
        kObj, kArg, res2, sig⟩ := by
    simp [encodeAqlPacket]
  rw [hdata]
  unfold encodeAqlPacketBytes
  have hnil : putU64LE sig = putU64LE sig ++ [] := (List.append_nil _).symm
  rw [hnil]
  simp only [List.append_assoc, getU16LE_putU16LE, getU32LE_putU32LE, getU64LE_putU64LE]

/-! ## Part B: AMD AMDGCN LLVM IR Emitter (`emitAmdgcnIr`) -/

private def regSlot (nRegs : Nat) (r : UInt8) : String :=
  let idx := if nRegs > 0 then r.toNat % nRegs else 0
  "%r" ++ toString idx

private def bindSlot (nBinds : Nat) (b : UInt8) : Nat :=
  if nBinds > 0 then b.toNat % nBinds else 0

private def joinComma : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ ", " ++ joinComma xs

private def emitAmdParams (k : GpuKernel) (nBinds nPush : Nat) : String :=
  let bindParams : List String :=
    (List.range nBinds).flatMap fun i =>
      let roAttr := if bindingIsRw k.bindingRwMask (UInt8.ofNat i) then "" else "readonly "
      [ "ptr addrspace(1) " ++ roAttr ++ "%buf_" ++ toString i
      , "i32 %len_" ++ toString i ]
  let pushParams : List String :=
    (List.range nPush).map fun j =>
      "i32 %push_" ++ toString j
  joinComma (bindParams ++ pushParams)

private def emitAmdAllocas (nRegs : Nat) (extraAllocas : String) : String :=
  let activeAlloc := "  %active = alloca i1, align 1, addrspace(5)\n"
  let regAllocs := String.join ((List.range nRegs).map fun i =>
    "  %r" ++ toString i ++ " = alloca i32, align 4, addrspace(5)\n")
  let activeInit := "  store i1 true, ptr addrspace(5) %active, align 1\n"
  let regInits := String.join ((List.range nRegs).map fun i =>
    "  store i32 0, ptr addrspace(5) %r" ++ toString i ++ ", align 4\n")
  activeAlloc ++ regAllocs ++ extraAllocas ++ activeInit ++ regInits

private structure AmdEmitState where
  nextId     : Nat
  allocasRev : List String
  bodyRev    : List String

private def freshAmdId (st : AmdEmitState) : Nat × AmdEmitState :=
  (st.nextId, { st with nextId := st.nextId + 1 })

private def pushAmdBody (st : AmdEmitState) (s : String) : AmdEmitState :=
  { st with bodyRev := s :: st.bodyRev }

private def pushAmdAlloca (st : AmdEmitState) (s : String) : AmdEmitState :=
  { st with allocasRev := s :: st.allocasRev }

private def lowerBinAmd (nRegs : Nat) (id : Nat) (llvmOp : String) (dst a b : UInt8) : String :=
  let p := "%t_" ++ toString id
  let reg := regSlot nRegs
  "  " ++ p ++ "_a = load i32, ptr addrspace(5) " ++ reg a ++ ", align 4\n" ++
  "  " ++ p ++ "_b = load i32, ptr addrspace(5) " ++ reg b ++ ", align 4\n" ++
  "  " ++ p ++ "_r = " ++ llvmOp ++ " i32 " ++ p ++ "_a, " ++ p ++ "_b\n" ++
  "  store i32 " ++ p ++ "_r, ptr addrspace(5) " ++ reg dst ++ ", align 4\n"

private def lowerShiftAmd (nRegs : Nat) (id : Nat) (llvmOp : String) (dst a b : UInt8) : String :=
  let p := "%t_" ++ toString id
  let reg := regSlot nRegs
  "  " ++ p ++ "_a = load i32, ptr addrspace(5) " ++ reg a ++ ", align 4\n" ++
  "  " ++ p ++ "_b = load i32, ptr addrspace(5) " ++ reg b ++ ", align 4\n" ++
  "  " ++ p ++ "_sh = and i32 " ++ p ++ "_b, 31\n" ++
  "  " ++ p ++ "_r = " ++ llvmOp ++ " i32 " ++ p ++ "_a, " ++ p ++ "_sh\n" ++
  "  store i32 " ++ p ++ "_r, ptr addrspace(5) " ++ reg dst ++ ", align 4\n"

private def lowerCmpAmd (nRegs : Nat) (id : Nat) (pred : String) (dst a b : UInt8) : String :=
  let p := "%t_" ++ toString id
  let reg := regSlot nRegs
  "  " ++ p ++ "_a = load i32, ptr addrspace(5) " ++ reg a ++ ", align 4\n" ++
  "  " ++ p ++ "_b = load i32, ptr addrspace(5) " ++ reg b ++ ", align 4\n" ++
  "  " ++ p ++ "_c = icmp " ++ pred ++ " i32 " ++ p ++ "_a, " ++ p ++ "_b\n" ++
  "  " ++ p ++ "_r = zext i1 " ++ p ++ "_c to i32\n" ++
  "  store i32 " ++ p ++ "_r, ptr addrspace(5) " ++ reg dst ++ ", align 4\n"

private def lowerOpAmd (nRegs nBinds nPush wgX ldsWords : Nat)
    (st : AmdEmitState) (op : GpuOp) : AmdEmitState :=
  let (id, st) := freshAmdId st
  let p := "%t_" ++ toString id
  let reg := regSlot nRegs
  match op with
  | .nop =>
    pushAmdBody st "  ; nop\n"
  | .constU32 dst imm =>
    pushAmdBody st ("  store i32 " ++ toString imm.toNat ++
      ", ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .getGlobalIdX dst =>
    pushAmdBody st (
      "  " ++ p ++ "_wg = call i32 @llvm.amdgcn.workgroup.id.x()\n" ++
      "  " ++ p ++ "_wi = call i32 @llvm.amdgcn.workitem.id.x()\n" ++
      "  " ++ p ++ "_mul = mul i32 " ++ p ++ "_wg, " ++ toString wgX ++ "\n" ++
      "  " ++ p ++ "_gid = add i32 " ++ p ++ "_mul, " ++ p ++ "_wi\n" ++
      "  store i32 " ++ p ++ "_gid, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .getLocalIdX dst =>
    pushAmdBody st (
      "  " ++ p ++ "_wi = call i32 @llvm.amdgcn.workitem.id.x()\n" ++
      "  store i32 " ++ p ++ "_wi, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .getGroupIdX dst =>
    pushAmdBody st (
      "  " ++ p ++ "_wg = call i32 @llvm.amdgcn.workgroup.id.x()\n" ++
      "  store i32 " ++ p ++ "_wg, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .getGridSizeX dst =>
    pushAmdBody st (
      "  " ++ p ++ "_dp = call align 4 ptr addrspace(4) @llvm.amdgcn.dispatch.ptr()\n" ++
      "  " ++ p ++ "_gp = getelementptr i8, ptr addrspace(4) " ++ p ++ "_dp, i64 12\n" ++
      "  " ++ p ++ "_gx = load i32, ptr addrspace(4) " ++ p ++ "_gp, align 4\n" ++
      "  store i32 " ++ p ++ "_gx, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .loadPushConst dst idx =>
    if idx.toNat < nPush then
      pushAmdBody st ("  store i32 %push_" ++ toString idx.toNat ++
        ", ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
    else
      pushAmdBody st ("  store i32 0, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .addU32 dst a b   => pushAmdBody st (lowerBinAmd nRegs id "add" dst a b)
  | .subU32 dst a b   => pushAmdBody st (lowerBinAmd nRegs id "sub" dst a b)
  | .mulLoU32 dst a b => pushAmdBody st (lowerBinAmd nRegs id "mul" dst a b)
  | .mulHiU32 dst a b =>
    pushAmdBody st (
      "  " ++ p ++ "_a = load i32, ptr addrspace(5) " ++ reg a ++ ", align 4\n" ++
      "  " ++ p ++ "_b = load i32, ptr addrspace(5) " ++ reg b ++ ", align 4\n" ++
      "  " ++ p ++ "_a64 = zext i32 " ++ p ++ "_a to i64\n" ++
      "  " ++ p ++ "_b64 = zext i32 " ++ p ++ "_b to i64\n" ++
      "  " ++ p ++ "_p64 = mul i64 " ++ p ++ "_a64, " ++ p ++ "_b64\n" ++
      "  " ++ p ++ "_hi64 = lshr i64 " ++ p ++ "_p64, 32\n" ++
      "  " ++ p ++ "_r = trunc i64 " ++ p ++ "_hi64 to i32\n" ++
      "  store i32 " ++ p ++ "_r, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .andU32 dst a b   => pushAmdBody st (lowerBinAmd nRegs id "and" dst a b)
  | .orU32 dst a b    => pushAmdBody st (lowerBinAmd nRegs id "or" dst a b)
  | .xorU32 dst a b   => pushAmdBody st (lowerBinAmd nRegs id "xor" dst a b)
  | .shlU32 dst a b   => pushAmdBody st (lowerShiftAmd nRegs id "shl" dst a b)
  | .shrU32 dst a b   => pushAmdBody st (lowerShiftAmd nRegs id "lshr" dst a b)
  | .cmpLtU32 dst a b => pushAmdBody st (lowerCmpAmd nRegs id "ult" dst a b)
  | .cmpEqU32 dst a b => pushAmdBody st (lowerCmpAmd nRegs id "eq" dst a b)
  | .selectU32 dst a b cond =>
    pushAmdBody st (
      "  " ++ p ++ "_a = load i32, ptr addrspace(5) " ++ reg a ++ ", align 4\n" ++
      "  " ++ p ++ "_b = load i32, ptr addrspace(5) " ++ reg b ++ ", align 4\n" ++
      "  " ++ p ++ "_c = load i32, ptr addrspace(5) " ++ reg cond ++ ", align 4\n" ++
      "  " ++ p ++ "_nz = icmp ne i32 " ++ p ++ "_c, 0\n" ++
      "  " ++ p ++ "_r = select i1 " ++ p ++ "_nz, i32 " ++ p ++ "_a, i32 " ++ p ++ "_b\n" ++
      "  store i32 " ++ p ++ "_r, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .loadU32 dst binding idxReg =>
    let b := toString (bindSlot nBinds binding)
    let lThen := "L_" ++ toString id ++ "_then"
    let lElse := "L_" ++ toString id ++ "_else"
    let lMerge := "L_" ++ toString id ++ "_merge"
    pushAmdBody st (
      "  " ++ p ++ "_idx = load i32, ptr addrspace(5) " ++ reg idxReg ++ ", align 4\n" ++
      "  " ++ p ++ "_inb = icmp ult i32 " ++ p ++ "_idx, %len_" ++ b ++ "\n" ++
      "  br i1 " ++ p ++ "_inb, label %" ++ lThen ++ ", label %" ++ lElse ++ "\n" ++
      lThen ++ ":\n" ++
      "  " ++ p ++ "_idx64 = zext i32 " ++ p ++ "_idx to i64\n" ++
      "  " ++ p ++ "_ptr = getelementptr inbounds i32, ptr addrspace(1) %buf_" ++ b ++
        ", i64 " ++ p ++ "_idx64\n" ++
      "  " ++ p ++ "_val = load i32, ptr addrspace(1) " ++ p ++ "_ptr, align 4\n" ++
      "  store i32 " ++ p ++ "_val, ptr addrspace(5) " ++ reg dst ++ ", align 4\n" ++
      "  br label %" ++ lMerge ++ "\n" ++
      lElse ++ ":\n" ++
      "  store i32 0, ptr addrspace(5) " ++ reg dst ++ ", align 4\n" ++
      "  br label %" ++ lMerge ++ "\n" ++
      lMerge ++ ":\n")
  | .storeU32 binding idxReg valReg =>
    let b := toString (bindSlot nBinds binding)
    let lThen := "L_" ++ toString id ++ "_then"
    let lMerge := "L_" ++ toString id ++ "_merge"
    pushAmdBody st (
      "  " ++ p ++ "_idx = load i32, ptr addrspace(5) " ++ reg idxReg ++ ", align 4\n" ++
      "  " ++ p ++ "_val = load i32, ptr addrspace(5) " ++ reg valReg ++ ", align 4\n" ++
      "  " ++ p ++ "_act = load i1, ptr addrspace(5) %active, align 1\n" ++
      "  " ++ p ++ "_inb = icmp ult i32 " ++ p ++ "_idx, %len_" ++ b ++ "\n" ++
      "  " ++ p ++ "_do = and i1 " ++ p ++ "_act, " ++ p ++ "_inb\n" ++
      "  br i1 " ++ p ++ "_do, label %" ++ lThen ++ ", label %" ++ lMerge ++ "\n" ++
      lThen ++ ":\n" ++
      "  " ++ p ++ "_idx64 = zext i32 " ++ p ++ "_idx to i64\n" ++
      "  " ++ p ++ "_ptr = getelementptr inbounds i32, ptr addrspace(1) %buf_" ++ b ++
        ", i64 " ++ p ++ "_idx64\n" ++
      "  store i32 " ++ p ++ "_val, ptr addrspace(1) " ++ p ++ "_ptr, align 4\n" ++
      "  br label %" ++ lMerge ++ "\n" ++
      lMerge ++ ":\n")
  | .guardLt a b =>
    pushAmdBody st (
      "  " ++ p ++ "_a = load i32, ptr addrspace(5) " ++ reg a ++ ", align 4\n" ++
      "  " ++ p ++ "_b = load i32, ptr addrspace(5) " ++ reg b ++ ", align 4\n" ++
      "  " ++ p ++ "_ok = icmp ult i32 " ++ p ++ "_a, " ++ p ++ "_b\n" ++
      "  " ++ p ++ "_act = load i1, ptr addrspace(5) %active, align 1\n" ++
      "  " ++ p ++ "_nact = and i1 " ++ p ++ "_act, " ++ p ++ "_ok\n" ++
      "  store i1 " ++ p ++ "_nact, ptr addrspace(5) %active, align 1\n")
  | .ldsLoadU32 dst idxReg =>
    if ldsWords > 0 then
      let ldsTy := "[" ++ toString ldsWords ++ " x i32]"
      let lThen := "L_" ++ toString id ++ "_then"
      let lElse := "L_" ++ toString id ++ "_else"
      let lMerge := "L_" ++ toString id ++ "_merge"
      pushAmdBody st (
        "  " ++ p ++ "_idx = load i32, ptr addrspace(5) " ++ reg idxReg ++ ", align 4\n" ++
        "  " ++ p ++ "_inb = icmp ult i32 " ++ p ++ "_idx, " ++ toString ldsWords ++ "\n" ++
        "  br i1 " ++ p ++ "_inb, label %" ++ lThen ++ ", label %" ++ lElse ++ "\n" ++
        lThen ++ ":\n" ++
        "  " ++ p ++ "_ptr = getelementptr inbounds " ++ ldsTy ++
          ", ptr addrspace(3) @ix_lds, i32 0, i32 " ++ p ++ "_idx\n" ++
        "  " ++ p ++ "_val = load i32, ptr addrspace(3) " ++ p ++ "_ptr, align 4\n" ++
        "  store i32 " ++ p ++ "_val, ptr addrspace(5) " ++ reg dst ++ ", align 4\n" ++
        "  br label %" ++ lMerge ++ "\n" ++
        lElse ++ ":\n" ++
        "  store i32 0, ptr addrspace(5) " ++ reg dst ++ ", align 4\n" ++
        "  br label %" ++ lMerge ++ "\n" ++
        lMerge ++ ":\n")
    else
      pushAmdBody st ("  store i32 0, ptr addrspace(5) " ++ reg dst ++ ", align 4\n")
  | .ldsStoreU32 idxReg valReg =>
    if ldsWords > 0 then
      let ldsTy := "[" ++ toString ldsWords ++ " x i32]"
      let lThen := "L_" ++ toString id ++ "_then"
      let lMerge := "L_" ++ toString id ++ "_merge"
      pushAmdBody st (
        "  " ++ p ++ "_idx = load i32, ptr addrspace(5) " ++ reg idxReg ++ ", align 4\n" ++
        "  " ++ p ++ "_val = load i32, ptr addrspace(5) " ++ reg valReg ++ ", align 4\n" ++
        "  " ++ p ++ "_act = load i1, ptr addrspace(5) %active, align 1\n" ++
        "  " ++ p ++ "_inb = icmp ult i32 " ++ p ++ "_idx, " ++ toString ldsWords ++ "\n" ++
        "  " ++ p ++ "_do = and i1 " ++ p ++ "_act, " ++ p ++ "_inb\n" ++
        "  br i1 " ++ p ++ "_do, label %" ++ lThen ++ ", label %" ++ lMerge ++ "\n" ++
        lThen ++ ":\n" ++
        "  " ++ p ++ "_ptr = getelementptr inbounds " ++ ldsTy ++
          ", ptr addrspace(3) @ix_lds, i32 0, i32 " ++ p ++ "_idx\n" ++
        "  store i32 " ++ p ++ "_val, ptr addrspace(3) " ++ p ++ "_ptr, align 4\n" ++
        "  br label %" ++ lMerge ++ "\n" ++
        lMerge ++ ":\n")
    else
      pushAmdBody st "  ; ldsStoreU32 (ldsWords=0 no-op)\n"
  | .barrier =>
    pushAmdBody st "  call void @llvm.amdgcn.s.barrier()\n"
  | .forBegin _ _ | .forEnd =>
    pushAmdBody st "  ; nop\n"

mutual
  private def lowerStmtAmd (nRegs nBinds nPush wgX ldsWords : Nat)
      (st : AmdEmitState) : Stmt → AmdEmitState
    | .op o => lowerOpAmd nRegs nBinds nPush wgX ldsWords st o
    | .loop idxReg tripCount body =>
      let (id, st) := freshAmdId st
      let reg := regSlot nRegs idxReg
      let cntVar := "%loop_i_" ++ toString id
      let curVal := "%loop_v_" ++ toString id
      let cmpVal := "%loop_cmp_" ++ toString id
      let nxtVal := "%loop_next_" ++ toString id
      let lHdr := "loop_hdr_" ++ toString id
      let lBody := "loop_body_" ++ toString id
      let lEnd := "loop_end_" ++ toString id
      let st := pushAmdAlloca st ("  " ++ cntVar ++ " = alloca i32, align 4, addrspace(5)\n")
      let st := pushAmdBody st (
        "  store i32 0, ptr addrspace(5) " ++ cntVar ++ ", align 4\n" ++
        "  br label %" ++ lHdr ++ "\n" ++
        lHdr ++ ":\n" ++
        "  " ++ curVal ++ " = load i32, ptr addrspace(5) " ++ cntVar ++ ", align 4\n" ++
        "  " ++ cmpVal ++ " = icmp ult i32 " ++ curVal ++ ", " ++ toString tripCount ++ "\n" ++
        "  br i1 " ++ cmpVal ++ ", label %" ++ lBody ++ ", label %" ++ lEnd ++ "\n" ++
        lBody ++ ":\n" ++
        "  store i32 " ++ curVal ++ ", ptr addrspace(5) " ++ reg ++ ", align 4\n")
      let st := lowerStmtsAmd nRegs nBinds nPush wgX ldsWords st body
      pushAmdBody st (
        "  " ++ nxtVal ++ " = add i32 " ++ curVal ++ ", 1\n" ++
        "  store i32 " ++ nxtVal ++ ", ptr addrspace(5) " ++ cntVar ++ ", align 4\n" ++
        "  br label %" ++ lHdr ++ "\n" ++
        lEnd ++ ":\n")

  private def lowerStmtsAmd (nRegs nBinds nPush wgX ldsWords : Nat)
      (st : AmdEmitState) : List Stmt → AmdEmitState
    | [] => st
    | s :: rest =>
      lowerStmtsAmd nRegs nBinds nPush wgX ldsWords
        (lowerStmtAmd nRegs nBinds nPush wgX ldsWords st s) rest
end

private def emitAmdgcnBody (k : GpuKernel) : String :=
  let nRegs := if k.numRegs.toNat == 0 then 1 else k.numRegs.toNat
  let nBinds := if k.numBindings.toNat == 0 then 1 else k.numBindings.toNat
  let nPush := k.numPushConsts.toNat
  let wgX := if k.wgSizeX.toNat == 0 then 1 else k.wgSizeX.toNat
  let ldsWords := k.ldsWords.toNat
  let ldsGlobal :=
    if ldsWords > 0 then
      "@ix_lds = internal addrspace(3) global [" ++ toString ldsWords ++
        " x i32] undef, align 4\n\n"
    else ""
  let stmts := (parseStmts k.instrs).getD []
  let stFinal := lowerStmtsAmd nRegs nBinds nPush wgX ldsWords
    { nextId := 0, allocasRev := [], bodyRev := [] } stmts
  let extraAllocas := String.join stFinal.allocasRev.reverse
  let bodyIr := String.join stFinal.bodyRev.reverse
  "\ndeclare i32 @llvm.amdgcn.workgroup.id.x()\n" ++
  "declare i32 @llvm.amdgcn.workitem.id.x()\n" ++
  "declare align 4 ptr addrspace(4) @llvm.amdgcn.dispatch.ptr()\n" ++
  "declare void @llvm.amdgcn.s.barrier() nounwind convergent\n\n" ++
  ldsGlobal ++
  "define amdgpu_kernel void @ix_kernel(" ++ emitAmdParams k nBinds nPush ++ ") {\n" ++
  "entry:\n" ++
  emitAmdAllocas nRegs extraAllocas ++
  bodyIr ++
  "  br label %L_exit\n" ++
  "L_exit:\n" ++
  "  ret void\n" ++
  "}\n"

/-- Emits AMD AMDGCN LLVM IR targeting `amdgcn-amd-amdhsa` for kernel `k`. -/
def emitAmdgcnIr (k : GpuKernel) : String :=
  "target triple = \"amdgcn-amd-amdhsa\"\n" ++ emitAmdgcnBody k

/-! ### Part B Machine-Checked Proof -/

theorem emitAmdgcnIr_has_triple (k : GpuKernel) :
    (emitAmdgcnIr k).startsWith "target triple = \"amdgcn-amd-amdhsa\"\n" = true := by
  unfold emitAmdgcnIr
  simp only [String.startsWith_string_iff, String.toList_append, List.prefix_append]

end IxOS.GpuAmd
