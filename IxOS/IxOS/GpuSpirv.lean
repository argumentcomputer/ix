import IxOS.GpuIR

/-!
# Pure-Lean SPIR-V 1.3 Compute Shader Emitter (`IxOS.GpuSpirv`)

Lowers any portable `"IXGP"` v1/v2 `IxOS.GpuIR.GpuKernel` into a self-contained, spec-compliant
**SPIR-V 1.3** binary module (`emitSpirvWords` / `emitSpirvBytes`) targeting Vulkan compute
pipelines (`ExecutionModel.GLCompute`, entry point `"ix_main"`).

## Emitted Module Structure (Khronos SPIR-V 1.3 Logical Layout)

1. **5-Word Header**: `[0x07230203, 0x00010300, 0x49584750, idBound, 0]`
   (`spirvMagic`, SPIR-V 1.3, generator ID `"IXGP"`, strict upper bound on SSA IDs, schema `0`).
2. **Capabilities & Memory Model**: `OpCapability Shader`, `OpMemoryModel Logical GLSL450`.
3. **Entry Point & Execution Mode**:
   `OpEntryPoint GLCompute %main "ix_main" %gl_gid %gl_lid %gl_grp %gl_nwg`
   (SPIR-V 1.3 lists only `Input`/`Output` variables in `OpEntryPoint`; `Workgroup` variables are
   module-scope globals), `OpExecutionMode %main LocalSize wgSizeX 1 1`.
4. **Decorations**: `BuiltIn` on invocation/workgroup inputs, `ArrayStride 4`, `BufferBlock`,
   `MemberDecorate Offset 0`, `DescriptorSet 0`, `Binding i`, `NonWritable` on read-only bindings,
   and `Block`/`Offset` on push constants.
5. **Types, Constants & Global Variables** (strict def-before-use order): `void`, `bool`, `u32`,
   `uvec3`, runtime `u32` array, storage buffer struct, `(u32, u32)` pair struct for
   `OpUMulExtended`, push-constant block, `OpConstantTrue`, deduplicated `OpConstant` table,
   optional `Workgroup` LDS array (`OpTypeArray %u32 %const_ldsWords`, `OpTypePointer Workgroup`),
   and `Input` / `Uniform` / `PushConstant` / `Workgroup` globals.
6. **Function `%main`**: Function-local `OpVariable` lane-active predicate `%active_var`
   (initialized to `OpConstantTrue`) and register slots `r0..r_{numRegs-1}` (initialized to `0`),
   lowering all 27 `"IXGP"` v1/v2 instructions via `IxOS.GpuIR.parseStmts` with:
   - predicated `guardLt` (`%active_var := %active_var && (a < b)`) guarding `storeU32` and
     `ldsStoreU32` so workgroup `OpControlBarrier` never deadlocks;
   - `OpArrayLength` bounds checks on `loadU32`/`storeU32` and `ldsWords` bounds checks on
     `ldsLoadU32`/`ldsStoreU32`;
   - `OpControlBarrier Workgroup Workgroup (AcquireRelease | WorkgroupMemory)` for `.barrier`;
   - structured `OpPhi` + `OpLoopMerge` + `OpBranchConditional` loops for `.loop`.
-/

set_option autoImplicit false

namespace IxOS.GpuSpirv

open IxOS.GpuIR

/-! ## 1. SPIR-V 1.3 Constants & Opcodes -/

def spirvMagic : UInt32 := 0x07230203
def spirvVersion13 : UInt32 := 0x00010300
def spirvGeneratorIxgp : UInt32 := 0x49584750 -- ASCII "IXGP"

-- SPIR-V 1.3 Opcodes
def opNop               : UInt32 := 0
def opMemoryModel       : UInt32 := 14
def opEntryPoint        : UInt32 := 15
def opExecutionMode     : UInt32 := 16
def opCapability        : UInt32 := 17
def opTypeVoid          : UInt32 := 19
def opTypeBool          : UInt32 := 20
def opTypeInt           : UInt32 := 21
def opTypeVector        : UInt32 := 23
def opTypeArray         : UInt32 := 28
def opTypeRuntimeArray  : UInt32 := 29
def opTypeStruct        : UInt32 := 30
def opTypePointer       : UInt32 := 32
def opTypeFunction      : UInt32 := 33
def opConstantTrue      : UInt32 := 41
def opConstant          : UInt32 := 43
def opFunction          : UInt32 := 54
def opFunctionEnd       : UInt32 := 56
def opVariable          : UInt32 := 59
def opLoad              : UInt32 := 61
def opStore             : UInt32 := 62
def opAccessChain       : UInt32 := 65
def opArrayLength       : UInt32 := 68
def opDecorate          : UInt32 := 71
def opMemberDecorate    : UInt32 := 72
def opCompositeExtract  : UInt32 := 81
def opIAdd              : UInt32 := 128
def opISub              : UInt32 := 130
def opIMul              : UInt32 := 132
def opUMulExtended      : UInt32 := 151
def opLogicalAnd        : UInt32 := 167
def opSelect            : UInt32 := 169
def opIEqual            : UInt32 := 170
def opINotEqual         : UInt32 := 171
def opULessThan         : UInt32 := 176
def opShiftRightLogical : UInt32 := 194
def opShiftLeftLogical  : UInt32 := 196
def opBitwiseOr         : UInt32 := 197
def opBitwiseXor        : UInt32 := 198
def opBitwiseAnd        : UInt32 := 199
def opControlBarrier    : UInt32 := 224
def opPhi               : UInt32 := 245
def opLoopMerge         : UInt32 := 246
def opSelectionMerge    : UInt32 := 247
def opLabel             : UInt32 := 248
def opBranch            : UInt32 := 249
def opBranchConditional : UInt32 := 250
def opReturn            : UInt32 := 253

-- Enumerants
def capShader                 : UInt32 := 1
def addrModelLogical          : UInt32 := 0
def memModelGLSL450           : UInt32 := 1
def execModelGLCompute        : UInt32 := 5
def execModeLocalSize         : UInt32 := 17
def scInput                   : UInt32 := 1
def scUniform                 : UInt32 := 2
def scWorkgroup               : UInt32 := 4
def scFunction                : UInt32 := 7
def scPushConstant            : UInt32 := 9
def decBlock                  : UInt32 := 2
def decBufferBlock            : UInt32 := 3
def decArrayStride            : UInt32 := 6
def decBuiltIn                : UInt32 := 11
def decNonWritable            : UInt32 := 24
def decBinding                : UInt32 := 33
def decDescriptorSet          : UInt32 := 34
def decOffset                 : UInt32 := 35
def builtInNumWorkgroups      : UInt32 := 24
def builtInWorkgroupId        : UInt32 := 26
def builtInLocalInvocationId  : UInt32 := 27
def builtInGlobalInvocationId : UInt32 := 28
def scopeWorkgroup            : UInt32 := 2
def memSemWorkgroupAcqRel     : UInt32 := 264 -- AcquireRelease (0x8) | WorkgroupMemory (0x100)
def funcCtrlNone              : UInt32 := 0
def loopCtrlNone              : UInt32 := 0
def selCtrlNone               : UInt32 := 0

/-- Encodes a single SPIR-V instruction word stream: `((wordCount << 16) | opcode) :: operands`. -/
def spvInst (opcode : UInt32) (operands : List UInt32) : List UInt32 :=
  let wc : UInt32 := (operands.length + 1).toUInt32
  ((wc <<< 16) ||| opcode) :: operands

/-- Entry point name `"ix_main"` null-terminated and packed into 2 little-endian `UInt32` words. -/
def entryNameWords : List UInt32 :=
  [ 0x6D5F7869 -- 'i' 'x' '_' 'm'
  , 0x006E6961 -- 'a' 'i' 'n' '\0'
  ]

/-! ## 2. SSA ID Allocation & Constant Table -/

/-- Adds `v` to a deduplicated list of constants if not already present. -/
private def insertUniqueU32 (xs : List UInt32) (v : UInt32) : List UInt32 :=
  if xs.contains v then xs else xs ++ [v]

/-- Collects all `UInt32` constant literals needed in the global constant section. -/
private def collectConstants (k : GpuKernel) (nPush : Nat) (wgX ldsWords : UInt32) :
    List UInt32 :=
  let base : List UInt32 := [0, 1, scopeWorkgroup, 31, memSemWorkgroupAcqRel]
  let withWg := insertUniqueU32 base wgX
  let withLds := if ldsWords > 0 then insertUniqueU32 withWg ldsWords else withWg
  let withPush := (List.range nPush).foldl (fun acc j => insertUniqueU32 acc j.toUInt32) withLds
  k.instrs.foldl
    (fun acc op =>
      match op with
      | .constU32 _ imm => insertUniqueU32 acc imm
      | .forBegin _ tripCount => insertUniqueU32 acc tripCount
      | _ => acc)
    withPush

/-- Allocates `n` sequential SSA IDs starting at `start`. -/
private def allocRange (start : UInt32) (n : Nat) : List UInt32 × UInt32 :=
  ((List.range n).map (fun i => start + i.toUInt32), start + n.toUInt32)

/-- Static SSA ID layout for module-level declarations, types, globals, constants, and registers. -/
private structure ModuleIds where
  idMain          : UInt32
  idEntryLabel    : UInt32
  tVoid           : UInt32
  tBool           : UInt32
  tU32            : UInt32
  tUVec3          : UInt32
  tArrU32         : UInt32
  tSsboStruct     : UInt32
  tU32Pair        : UInt32
  tFnVoid         : UInt32
  tPtrInUVec3     : UInt32
  tPtrInU32       : UInt32
  tPtrFnU32       : UInt32
  tPtrFnBool      : UInt32
  tPtrSsboStruct  : UInt32
  tPtrSsboU32     : UInt32
  glGid           : UInt32
  glLid           : UInt32
  glGrp           : UInt32
  glNwg           : UInt32
  cTrue           : UInt32
  activeVar       : UInt32
  tPushStruct     : UInt32
  tPtrPushStruct  : UInt32
  tPtrPushU32     : UInt32
  pushVar         : UInt32
  ldsWords        : UInt32
  tLdsArr         : UInt32
  tPtrWgArr       : UInt32
  tPtrWgU32       : UInt32
  ldsVar          : UInt32
  nRegs           : Nat
  nBinds          : Nat
  nPush           : Nat
  wgX             : UInt32
  bufIds          : List UInt32
  regIds          : List UInt32
  constTable      : List (UInt32 × UInt32)
  nextId          : UInt32

private def lookupConst (ids : ModuleIds) (v : UInt32) : UInt32 :=
  match ids.constTable.find? (fun p => p.1 == v) with
  | some (_, cid) => cid
  | none =>
    match ids.constTable with
    | (_, cid) :: _ => cid
    | [] => 1

private def regId (ids : ModuleIds) (r : UInt8) : UInt32 :=
  let idx := if ids.nRegs > 0 then r.toNat % ids.nRegs else 0
  (ids.regIds[idx]?).getD 1

private def bufId (ids : ModuleIds) (b : UInt8) : UInt32 :=
  let idx := if ids.nBinds > 0 then b.toNat % ids.nBinds else 0
  (ids.bufIds[idx]?).getD 1

private def allocateModuleIds (k : GpuKernel) : ModuleIds :=
  let nRegs := if k.numRegs.toNat == 0 then 1 else k.numRegs.toNat
  let nBinds := if k.numBindings.toNat == 0 then 1 else k.numBindings.toNat
  let nPush := k.numPushConsts.toNat
  let wgX : UInt32 := if k.wgSizeX == 0 then 1 else k.wgSizeX.toUInt32
  let ldsWords : UInt32 := k.ldsWords.toUInt32
  let idMain          : UInt32 := 1
  let idEntryLabel    : UInt32 := 2
  let tVoid           : UInt32 := 3
  let tBool           : UInt32 := 4
  let tU32            : UInt32 := 5
  let tUVec3          : UInt32 := 6
  let tArrU32         : UInt32 := 7
  let tSsboStruct     : UInt32 := 8
  let tU32Pair        : UInt32 := 9
  let tFnVoid         : UInt32 := 10
  let tPtrInUVec3     : UInt32 := 11
  let tPtrInU32       : UInt32 := 12
  let tPtrFnU32       : UInt32 := 13
  let tPtrFnBool      : UInt32 := 14
  let tPtrSsboStruct  : UInt32 := 15
  let tPtrSsboU32     : UInt32 := 16
  let glGid           : UInt32 := 17
  let glLid           : UInt32 := 18
  let glGrp           : UInt32 := 19
  let glNwg           : UInt32 := 20
  let cTrue           : UInt32 := 21
  let activeVar       : UInt32 := 22
  let (tPushStruct, tPtrPushStruct, tPtrPushU32, pushVar, cur0) :=
    if nPush > 0 then
      (23, 24, 25, 26, (27 : UInt32))
    else
      (0, 0, 0, 0, (23 : UInt32))
  let (tLdsArr, tPtrWgArr, tPtrWgU32, ldsVar, cur1) :=
    if ldsWords > 0 then
      (cur0, cur0 + 1, cur0 + 2, cur0 + 3, cur0 + 4)
    else
      (0, 0, 0, 0, cur0)
  let (bufIds, cur2) := allocRange cur1 nBinds
  let (regIds, cur3) := allocRange cur2 nRegs
  let constVals := collectConstants k nPush wgX ldsWords
  let (constIds, cur4) := allocRange cur3 constVals.length
  let constTable := constVals.zip constIds
  { idMain, idEntryLabel, tVoid, tBool, tU32, tUVec3, tArrU32, tSsboStruct, tU32Pair
  , tFnVoid, tPtrInUVec3, tPtrInU32, tPtrFnU32, tPtrFnBool, tPtrSsboStruct, tPtrSsboU32
  , glGid, glLid, glGrp, glNwg, cTrue, activeVar
  , tPushStruct, tPtrPushStruct, tPtrPushU32, pushVar
  , ldsWords, tLdsArr, tPtrWgArr, tPtrWgU32, ldsVar
  , nRegs, nBinds, nPush, wgX, bufIds, regIds, constTable, nextId := cur4 }

/-! ## 3. Instruction & Structured Statement Lowering -/

private structure EmitState where
  nextId   : UInt32
  curLabel : UInt32
  words    : List UInt32

private def freshId (st : EmitState) : UInt32 × EmitState :=
  (st.nextId, { st with nextId := st.nextId + 1 })

private def emit (st : EmitState) (opcode : UInt32) (ops : List UInt32) : EmitState :=
  { st with words := st.words ++ spvInst opcode ops }

private def emitLabel (st : EmitState) (lbl : UInt32) : EmitState :=
  { st with curLabel := lbl, words := st.words ++ spvInst opLabel [lbl] }

private def lowerBinOp (ids : ModuleIds) (st : EmitState) (spvOp : UInt32)
    (dst a b : UInt8) : EmitState :=
  let (va, st) := freshId st
  let (vb, st) := freshId st
  let (vr, st) := freshId st
  let st := emit st opLoad [ids.tU32, va, regId ids a]
  let st := emit st opLoad [ids.tU32, vb, regId ids b]
  let st := emit st spvOp [ids.tU32, vr, va, vb]
  emit st opStore [regId ids dst, vr]

private def lowerShiftOp (ids : ModuleIds) (st : EmitState) (spvOp : UInt32)
    (dst a b : UInt8) : EmitState :=
  let c31 := lookupConst ids 31
  let (va, st) := freshId st
  let (vb, st) := freshId st
  let (vsh, st) := freshId st
  let (vr, st) := freshId st
  let st := emit st opLoad [ids.tU32, va, regId ids a]
  let st := emit st opLoad [ids.tU32, vb, regId ids b]
  let st := emit st opBitwiseAnd [ids.tU32, vsh, vb, c31]
  let st := emit st spvOp [ids.tU32, vr, va, vsh]
  emit st opStore [regId ids dst, vr]

private def lowerCmpOp (ids : ModuleIds) (st : EmitState) (spvCmp : UInt32)
    (dst a b : UInt8) : EmitState :=
  let c0 := lookupConst ids 0
  let c1 := lookupConst ids 1
  let (va, st) := freshId st
  let (vb, st) := freshId st
  let (vc, st) := freshId st
  let (vr, st) := freshId st
  let st := emit st opLoad [ids.tU32, va, regId ids a]
  let st := emit st opLoad [ids.tU32, vb, regId ids b]
  let st := emit st spvCmp [ids.tBool, vc, va, vb]
  let st := emit st opSelect [ids.tU32, vr, vc, c1, c0]
  emit st opStore [regId ids dst, vr]

private def lowerBuiltInX (ids : ModuleIds) (st : EmitState) (glVar : UInt32)
    (dst : UInt8) : EmitState :=
  let c0 := lookupConst ids 0
  let (ptr, st) := freshId st
  let (val, st) := freshId st
  let st := emit st opAccessChain [ids.tPtrInU32, ptr, glVar, c0]
  let st := emit st opLoad [ids.tU32, val, ptr]
  emit st opStore [regId ids dst, val]

/-- Lowers a single atomic `GpuOp` into SPIR-V 1.3 instructions inside `%main`. -/
private def lowerOp (ids : ModuleIds) (st : EmitState) (op : GpuOp) : EmitState :=
  let c0 := lookupConst ids 0
  match op with
  | .nop =>
    emit st opNop []
  | .constU32 dst imm =>
    emit st opStore [regId ids dst, lookupConst ids imm]
  | .getGlobalIdX dst =>
    lowerBuiltInX ids st ids.glGid dst
  | .getLocalIdX dst =>
    lowerBuiltInX ids st ids.glLid dst
  | .getGroupIdX dst =>
    lowerBuiltInX ids st ids.glGrp dst
  | .getGridSizeX dst =>
    let cWg := lookupConst ids ids.wgX
    let (ptr, st) := freshId st
    let (nwg, st) := freshId st
    let (tot, st) := freshId st
    let st := emit st opAccessChain [ids.tPtrInU32, ptr, ids.glNwg, c0]
    let st := emit st opLoad [ids.tU32, nwg, ptr]
    let st := emit st opIMul [ids.tU32, tot, nwg, cWg]
    emit st opStore [regId ids dst, tot]
  | .loadPushConst dst idx =>
    if idx.toNat < ids.nPush then
      let cIdx := lookupConst ids idx.toUInt32
      let (ptr, st) := freshId st
      let (val, st) := freshId st
      let st := emit st opAccessChain [ids.tPtrPushU32, ptr, ids.pushVar, cIdx]
      let st := emit st opLoad [ids.tU32, val, ptr]
      emit st opStore [regId ids dst, val]
    else
      emit st opStore [regId ids dst, c0]
  | .addU32 dst a b   => lowerBinOp ids st opIAdd dst a b
  | .subU32 dst a b   => lowerBinOp ids st opISub dst a b
  | .mulLoU32 dst a b => lowerBinOp ids st opIMul dst a b
  | .mulHiU32 dst a b =>
    let (va, st) := freshId st
    let (vb, st) := freshId st
    let (vpair, st) := freshId st
    let (vhi, st) := freshId st
    let st := emit st opLoad [ids.tU32, va, regId ids a]
    let st := emit st opLoad [ids.tU32, vb, regId ids b]
    let st := emit st opUMulExtended [ids.tU32Pair, vpair, va, vb]
    let st := emit st opCompositeExtract [ids.tU32, vhi, vpair, 1]
    emit st opStore [regId ids dst, vhi]
  | .andU32 dst a b   => lowerBinOp ids st opBitwiseAnd dst a b
  | .orU32 dst a b    => lowerBinOp ids st opBitwiseOr dst a b
  | .xorU32 dst a b   => lowerBinOp ids st opBitwiseXor dst a b
  | .shlU32 dst a b   => lowerShiftOp ids st opShiftLeftLogical dst a b
  | .shrU32 dst a b   => lowerShiftOp ids st opShiftRightLogical dst a b
  | .cmpLtU32 dst a b => lowerCmpOp ids st opULessThan dst a b
  | .cmpEqU32 dst a b => lowerCmpOp ids st opIEqual dst a b
  | .selectU32 dst a b cond =>
    let (va, st) := freshId st
    let (vb, st) := freshId st
    let (vc, st) := freshId st
    let (vnz, st) := freshId st
    let (vr, st) := freshId st
    let st := emit st opLoad [ids.tU32, va, regId ids a]
    let st := emit st opLoad [ids.tU32, vb, regId ids b]
    let st := emit st opLoad [ids.tU32, vc, regId ids cond]
    let st := emit st opINotEqual [ids.tBool, vnz, vc, c0]
    let st := emit st opSelect [ids.tU32, vr, vnz, va, vb]
    emit st opStore [regId ids dst, vr]
  | .loadU32 dst binding idxReg =>
    let bVar := bufId ids binding
    let (vIdx, st) := freshId st
    let (vLen, st) := freshId st
    let (vInb, st) := freshId st
    let (lThen, st) := freshId st
    let (lElse, st) := freshId st
    let (lMerge, st) := freshId st
    let (vPtr, st) := freshId st
    let (vVal, st) := freshId st
    let st := emit st opLoad [ids.tU32, vIdx, regId ids idxReg]
    let st := emit st opArrayLength [ids.tU32, vLen, bVar, 0]
    let st := emit st opULessThan [ids.tBool, vInb, vIdx, vLen]
    let st := emit st opSelectionMerge [lMerge, selCtrlNone]
    let st := emit st opBranchConditional [vInb, lThen, lElse]
    let st := emitLabel st lThen
    let st := emit st opAccessChain [ids.tPtrSsboU32, vPtr, bVar, c0, vIdx]
    let st := emit st opLoad [ids.tU32, vVal, vPtr]
    let st := emit st opStore [regId ids dst, vVal]
    let st := emit st opBranch [lMerge]
    let st := emitLabel st lElse
    let st := emit st opStore [regId ids dst, c0]
    let st := emit st opBranch [lMerge]
    emitLabel st lMerge
  | .storeU32 binding idxReg valReg =>
    let bVar := bufId ids binding
    let (vIdx, st) := freshId st
    let (vVal, st) := freshId st
    let (vAct, st) := freshId st
    let (vLen, st) := freshId st
    let (vInb, st) := freshId st
    let (vDo, st) := freshId st
    let (lThen, st) := freshId st
    let (lMerge, st) := freshId st
    let (vPtr, st) := freshId st
    let st := emit st opLoad [ids.tU32, vIdx, regId ids idxReg]
    let st := emit st opLoad [ids.tU32, vVal, regId ids valReg]
    let st := emit st opLoad [ids.tBool, vAct, ids.activeVar]
    let st := emit st opArrayLength [ids.tU32, vLen, bVar, 0]
    let st := emit st opULessThan [ids.tBool, vInb, vIdx, vLen]
    let st := emit st opLogicalAnd [ids.tBool, vDo, vAct, vInb]
    let st := emit st opSelectionMerge [lMerge, selCtrlNone]
    let st := emit st opBranchConditional [vDo, lThen, lMerge]
    let st := emitLabel st lThen
    let st := emit st opAccessChain [ids.tPtrSsboU32, vPtr, bVar, c0, vIdx]
    let st := emit st opStore [vPtr, vVal]
    let st := emit st opBranch [lMerge]
    emitLabel st lMerge
  | .guardLt a b =>
    let (va, st) := freshId st
    let (vb, st) := freshId st
    let (vOk, st) := freshId st
    let (vAct, st) := freshId st
    let (vNewAct, st) := freshId st
    let st := emit st opLoad [ids.tU32, va, regId ids a]
    let st := emit st opLoad [ids.tU32, vb, regId ids b]
    let st := emit st opULessThan [ids.tBool, vOk, va, vb]
    let st := emit st opLoad [ids.tBool, vAct, ids.activeVar]
    let st := emit st opLogicalAnd [ids.tBool, vNewAct, vAct, vOk]
    emit st opStore [ids.activeVar, vNewAct]
  | .ldsLoadU32 dst idxReg =>
    if ids.ldsWords > 0 then
      let cLdsLen := lookupConst ids ids.ldsWords
      let (vIdx, st) := freshId st
      let (vInb, st) := freshId st
      let (lThen, st) := freshId st
      let (lElse, st) := freshId st
      let (lMerge, st) := freshId st
      let (vPtr, st) := freshId st
      let (vVal, st) := freshId st
      let st := emit st opLoad [ids.tU32, vIdx, regId ids idxReg]
      let st := emit st opULessThan [ids.tBool, vInb, vIdx, cLdsLen]
      let st := emit st opSelectionMerge [lMerge, selCtrlNone]
      let st := emit st opBranchConditional [vInb, lThen, lElse]
      let st := emitLabel st lThen
      let st := emit st opAccessChain [ids.tPtrWgU32, vPtr, ids.ldsVar, vIdx]
      let st := emit st opLoad [ids.tU32, vVal, vPtr]
      let st := emit st opStore [regId ids dst, vVal]
      let st := emit st opBranch [lMerge]
      let st := emitLabel st lElse
      let st := emit st opStore [regId ids dst, c0]
      let st := emit st opBranch [lMerge]
      emitLabel st lMerge
    else
      emit st opStore [regId ids dst, c0]
  | .ldsStoreU32 idxReg valReg =>
    if ids.ldsWords > 0 then
      let cLdsLen := lookupConst ids ids.ldsWords
      let (vIdx, st) := freshId st
      let (vVal, st) := freshId st
      let (vAct, st) := freshId st
      let (vInb, st) := freshId st
      let (vDo, st) := freshId st
      let (lThen, st) := freshId st
      let (lMerge, st) := freshId st
      let (vPtr, st) := freshId st
      let st := emit st opLoad [ids.tU32, vIdx, regId ids idxReg]
      let st := emit st opLoad [ids.tU32, vVal, regId ids valReg]
      let st := emit st opLoad [ids.tBool, vAct, ids.activeVar]
      let st := emit st opULessThan [ids.tBool, vInb, vIdx, cLdsLen]
      let st := emit st opLogicalAnd [ids.tBool, vDo, vAct, vInb]
      let st := emit st opSelectionMerge [lMerge, selCtrlNone]
      let st := emit st opBranchConditional [vDo, lThen, lMerge]
      let st := emitLabel st lThen
      let st := emit st opAccessChain [ids.tPtrWgU32, vPtr, ids.ldsVar, vIdx]
      let st := emit st opStore [vPtr, vVal]
      let st := emit st opBranch [lMerge]
      emitLabel st lMerge
    else
      emit st opNop []
  | .barrier =>
    let cWg := lookupConst ids scopeWorkgroup
    let cSem := lookupConst ids memSemWorkgroupAcqRel
    emit st opControlBarrier [cWg, cWg, cSem]
  | .forBegin _ _ | .forEnd =>
    emit st opNop []

mutual
  /-- Lowers a single structured `Stmt` (atomic op or bounded `OpLoopMerge` loop). -/
  private def lowerStmt (ids : ModuleIds) (st : EmitState) : Stmt → EmitState
    | .op o => lowerOp ids st o
    | .loop idxReg tripCount body =>
      let c0 := lookupConst ids 0
      let c1 := lookupConst ids 1
      let cTrip := lookupConst ids (UInt32.ofNat tripCount)
      let predLbl := st.curLabel
      let (lHdr, st) := freshId st
      let (vIdx, st) := freshId st
      let (vCmp, st) := freshId st
      let (lBody, st) := freshId st
      let (lCont, st) := freshId st
      let (vNext, st) := freshId st
      let (lMerge, st) := freshId st
      let st := emit st opBranch [lHdr]
      let st := emitLabel st lHdr
      let st := emit st opPhi [ids.tU32, vIdx, c0, predLbl, vNext, lCont]
      let st := emit st opULessThan [ids.tBool, vCmp, vIdx, cTrip]
      let st := emit st opLoopMerge [lMerge, lCont, loopCtrlNone]
      let st := emit st opBranchConditional [vCmp, lBody, lMerge]
      let st := emitLabel st lBody
      let st := emit st opStore [regId ids idxReg, vIdx]
      let st := lowerStmts ids st body
      let st := emit st opBranch [lCont]
      let st := emitLabel st lCont
      let st := emit st opIAdd [ids.tU32, vNext, vIdx, c1]
      let st := emit st opBranch [lHdr]
      emitLabel st lMerge

  /-- Lowers a list of structured `Stmt`s sequentially. -/
  private def lowerStmts (ids : ModuleIds) (st : EmitState) : List Stmt → EmitState
    | [] => st
    | s :: rest => lowerStmts ids (lowerStmt ids st s) rest
end

/-! ## 4. Module Assembly (`emitSpirvWords` / `emitSpirvBytes`) -/

private def emitHeaderSections (k : GpuKernel) (ids : ModuleIds) : List UInt32 :=
  -- 1. Capability + MemoryModel + EntryPoint + ExecutionMode
  let prologue : List UInt32 :=
    spvInst opCapability [capShader] ++
    spvInst opMemoryModel [addrModelLogical, memModelGLSL450] ++
    spvInst opEntryPoint
      ([execModelGLCompute, ids.idMain] ++ entryNameWords ++
       [ids.glGid, ids.glLid, ids.glGrp, ids.glNwg]) ++
    spvInst opExecutionMode [ids.idMain, execModeLocalSize, ids.wgX, 1, 1]
  -- 2. Decorations
  let builtInDecs : List UInt32 :=
    spvInst opDecorate [ids.glGid, decBuiltIn, builtInGlobalInvocationId] ++
    spvInst opDecorate [ids.glLid, decBuiltIn, builtInLocalInvocationId] ++
    spvInst opDecorate [ids.glGrp, decBuiltIn, builtInWorkgroupId] ++
    spvInst opDecorate [ids.glNwg, decBuiltIn, builtInNumWorkgroups] ++
    spvInst opDecorate [ids.tArrU32, decArrayStride, 4] ++
    spvInst opDecorate [ids.tSsboStruct, decBufferBlock] ++
    spvInst opMemberDecorate [ids.tSsboStruct, 0, decOffset, 0]
  let bufDecs : List UInt32 :=
    (List.range ids.nBinds).flatMap fun i =>
      let bid := (ids.bufIds[i]?).getD 1
      spvInst opDecorate [bid, decDescriptorSet, 0] ++
      spvInst opDecorate [bid, decBinding, i.toUInt32] ++
      (if bindingIsRw k.bindingRwMask (UInt8.ofNat i) then []
       else spvInst opDecorate [bid, decNonWritable])
  let pushDecs : List UInt32 :=
    if ids.nPush > 0 then
      spvInst opDecorate [ids.tPushStruct, decBlock] ++
      (List.range ids.nPush).flatMap fun j =>
        spvInst opMemberDecorate [ids.tPushStruct, j.toUInt32, decOffset, (4 * j).toUInt32]
    else []
  -- 3. Base Types & Push-Constant Types
  let baseTypes : List UInt32 :=
    spvInst opTypeVoid [ids.tVoid] ++
    spvInst opTypeBool [ids.tBool] ++
    spvInst opTypeInt [ids.tU32, 32, 0] ++
    spvInst opTypeVector [ids.tUVec3, ids.tU32, 3] ++
    spvInst opTypeRuntimeArray [ids.tArrU32, ids.tU32] ++
    spvInst opTypeStruct [ids.tSsboStruct, ids.tArrU32] ++
    spvInst opTypeStruct [ids.tU32Pair, ids.tU32, ids.tU32] ++
    spvInst opTypeFunction [ids.tFnVoid, ids.tVoid] ++
    spvInst opTypePointer [ids.tPtrInUVec3, scInput, ids.tUVec3] ++
    spvInst opTypePointer [ids.tPtrInU32, scInput, ids.tU32] ++
    spvInst opTypePointer [ids.tPtrFnU32, scFunction, ids.tU32] ++
    spvInst opTypePointer [ids.tPtrFnBool, scFunction, ids.tBool] ++
    spvInst opTypePointer [ids.tPtrSsboStruct, scUniform, ids.tSsboStruct] ++
    spvInst opTypePointer [ids.tPtrSsboU32, scUniform, ids.tU32]
  let pushTypes : List UInt32 :=
    if ids.nPush > 0 then
      spvInst opTypeStruct (ids.tPushStruct :: List.replicate ids.nPush ids.tU32) ++
      spvInst opTypePointer [ids.tPtrPushStruct, scPushConstant, ids.tPushStruct] ++
      spvInst opTypePointer [ids.tPtrPushU32, scPushConstant, ids.tU32]
    else []
  -- 4. Constants (defined before OpTypeArray so %const_ldsWords obeys def-before-use)
  let consts : List UInt32 :=
    spvInst opConstantTrue [ids.tBool, ids.cTrue] ++
    ids.constTable.flatMap fun (val, cid) =>
      spvInst opConstant [ids.tU32, cid, val]
  -- 5. Optional Workgroup LDS Array & Pointer Types
  let ldsTypes : List UInt32 :=
    if ids.ldsWords > 0 then
      let cLdsLen := lookupConst ids ids.ldsWords
      spvInst opTypeArray [ids.tLdsArr, ids.tU32, cLdsLen] ++
      spvInst opTypePointer [ids.tPtrWgArr, scWorkgroup, ids.tLdsArr] ++
      spvInst opTypePointer [ids.tPtrWgU32, scWorkgroup, ids.tU32]
    else []
  -- 6. Global Variables
  let globals : List UInt32 :=
    spvInst opVariable [ids.tPtrInUVec3, ids.glGid, scInput] ++
    spvInst opVariable [ids.tPtrInUVec3, ids.glLid, scInput] ++
    spvInst opVariable [ids.tPtrInUVec3, ids.glGrp, scInput] ++
    spvInst opVariable [ids.tPtrInUVec3, ids.glNwg, scInput] ++
    ids.bufIds.flatMap (fun bid => spvInst opVariable [ids.tPtrSsboStruct, bid, scUniform]) ++
    (if ids.nPush > 0 then
       spvInst opVariable [ids.tPtrPushStruct, ids.pushVar, scPushConstant]
     else []) ++
    (if ids.ldsWords > 0 then
       spvInst opVariable [ids.tPtrWgArr, ids.ldsVar, scWorkgroup]
     else [])
  prologue ++ builtInDecs ++ bufDecs ++ pushDecs ++ baseTypes ++ pushTypes ++ consts ++
    ldsTypes ++ globals

private def emitFunctionBody (k : GpuKernel) (ids : ModuleIds) : List UInt32 × UInt32 :=
  let c0 := lookupConst ids 0
  let fnPrologue : List UInt32 :=
    spvInst opFunction [ids.tVoid, ids.idMain, funcCtrlNone, ids.tFnVoid] ++
    spvInst opLabel [ids.idEntryLabel] ++
    spvInst opVariable [ids.tPtrFnBool, ids.activeVar, scFunction, ids.cTrue] ++
    ids.regIds.flatMap (fun rid => spvInst opVariable [ids.tPtrFnU32, rid, scFunction, c0])
  let st0 : EmitState := { nextId := ids.nextId, curLabel := ids.idEntryLabel, words := fnPrologue }
  let stmts := (parseStmts k.instrs).getD []
  let st1 := lowerStmts ids st0 stmts
  let st2 := emit st1 opReturn []
  let st3 := emit st2 opFunctionEnd []
  (st3.words, st3.nextId)

/-- Emits a complete SPIR-V 1.3 binary module as a list of `UInt32` words. -/
def emitSpirvWords (k : GpuKernel) : List UInt32 :=
  let ids := allocateModuleIds k
  let declWords := emitHeaderSections k ids
  let (fnWords, idBound) := emitFunctionBody k ids
  [spirvMagic, spirvVersion13, spirvGeneratorIxgp, idBound, 0] ++ declWords ++ fnWords

/-- Tail-recursive O(n) little-endian encoder for a reversed list of `UInt32` words. -/
def encodeWordsLEAux (revWords : List UInt32) (acc : List UInt8) : List UInt8 :=
  match revWords with
  | [] => acc
  | w :: rest => encodeWordsLEAux rest (putU32LE w ++ acc)

def encodeWordsLE (ws : List UInt32) : List UInt8 :=
  encodeWordsLEAux ws.reverse []

/-- Emits a complete SPIR-V 1.3 binary module as a little-endian `ByteArray`. -/
def emitSpirvBytes (k : GpuKernel) : ByteArray :=
  ByteArray.mk (encodeWordsLE (emitSpirvWords k)).toArray

/-! ## 5. Machine-Checked Proofs -/

theorem emitSpirvWords_header (k : GpuKernel) :
    (emitSpirvWords k).take 2 = [0x07230203, 0x00010300] := by
  rfl

theorem emitSpirvWords_min_len (k : GpuKernel) :
    5 ≤ (emitSpirvWords k).length := by
  unfold emitSpirvWords
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem encodeWordsLEAux_eq (revWords : List UInt32) (acc : List UInt8) :
    encodeWordsLEAux revWords acc = revWords.reverse.flatMap putU32LE ++ acc := by
  induction revWords generalizing acc with
  | nil => simp [encodeWordsLEAux]
  | cons w rest ih =>
    simp only [encodeWordsLEAux, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem encodeWordsLE_length (ws : List UInt32) :
    (encodeWordsLE ws).length = 4 * ws.length := by
  unfold encodeWordsLE
  rw [encodeWordsLEAux_eq, List.reverse_reverse, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, putU32LE, List.length_cons, List.length_nil, ih]
    omega

theorem emitSpirvBytes_size (k : GpuKernel) :
    (emitSpirvBytes k).size = 4 * (emitSpirvWords k).length := by
  simp only [emitSpirvBytes, ByteArray.size, List.size_toArray, encodeWordsLE_length]

end IxOS.GpuSpirv
