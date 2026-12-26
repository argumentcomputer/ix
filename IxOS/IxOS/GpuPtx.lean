import IxOS.GpuIR

/-!
# Pure-Lean NVIDIA PTX 8.0 Compute Kernel Emitter (`IxOS.GpuPtx`)

Lowers any portable `"IXGP"` v1 `IxOS.GpuIR.GpuKernel` into NVIDIA **PTX 8.0** virtual ISA
assembly (`emitPtx`) targeting SM 8.0+ GPUs (`sm_80` default; configurable via `targetSm`).

## ABI & Lowering Conventions

- Kernel entry point: `.visible .entry ix_kernel(...)`
- Parameters:
  - For each binding `i ∈ [0, numBindings)`: `.param .u64 buf_i`, `.param .u32 len_i`
  - For each push constant `j ∈ [0, numPushConsts)`: `.param .u32 push_j`
- Virtual registers:
  - `.reg .u32 %r<N>;` (zero-initialized kernel register file)
  - `.reg .u32 %rt<4>;` (scratch temporaries)
  - `.reg .pred %p<4>;` (predicate flags)
  - `.reg .u64 %rd<4>;` (64-bit address arithmetic)
- All 22 `GpuOp` instructions are lowered with explicit 5-bit shift masking (`and.b32 %rt0, ..., 31`),
  bounds-checked global memory accesses (`ld.global.u32` returning `0` if OOB, `st.global.u32`
  no-op if OOB), and early lane termination (`@!%p0 bra L_exit;`) on `guardLt`.
-/

set_option autoImplicit false

namespace IxOS.GpuPtx

open IxOS.GpuIR

private def regStr (nRegs : Nat) (r : UInt8) : String :=
  let idx := if nRegs > 0 then r.toNat % nRegs else 0
  "%r" ++ toString idx

private def bindIdx (nBinds : Nat) (b : UInt8) : Nat :=
  if nBinds > 0 then b.toNat % nBinds else 0

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

private def emitParams (nBinds nPush : Nat) : String :=
  let bindParams : List String :=
    (List.range nBinds).flatMap fun i =>
      [ ".param .u64 buf_" ++ toString i
      , ".param .u32 len_" ++ toString i ]
  let pushParams : List String :=
    (List.range nPush).map fun j =>
      ".param .u32 push_" ++ toString j
  "  " ++ joinWith ",\n  " (bindParams ++ pushParams)

private def emitRegInits (nRegs : Nat) : String :=
  String.join ((List.range nRegs).map fun i => "  mov.u32 %r" ++ toString i ++ ", 0;\n")

private def lowerOpPtx (nRegs nBinds nPush : Nat) (pc : Nat) (op : GpuOp) : String :=
  let reg := regStr nRegs
  match op with
  | .nop =>
    "  // nop\n"
  | .constU32 dst imm =>
    "  mov.u32 " ++ reg dst ++ ", " ++ toString imm.toNat ++ ";\n"
  | .getGlobalIdX dst =>
    "  mov.u32 %rt0, %ctaid.x;\n" ++
    "  mov.u32 %rt1, %ntid.x;\n" ++
    "  mov.u32 %rt2, %tid.x;\n" ++
    "  mad.lo.u32 " ++ reg dst ++ ", %rt0, %rt1, %rt2;\n"
  | .getLocalIdX dst =>
    "  mov.u32 " ++ reg dst ++ ", %tid.x;\n"
  | .getGroupIdX dst =>
    "  mov.u32 " ++ reg dst ++ ", %ctaid.x;\n"
  | .getGridSizeX dst =>
    "  mov.u32 %rt0, %nctaid.x;\n" ++
    "  mov.u32 %rt1, %ntid.x;\n" ++
    "  mul.lo.u32 " ++ reg dst ++ ", %rt0, %rt1;\n"
  | .loadPushConst dst idx =>
    if idx.toNat < nPush then
      "  ld.param.u32 " ++ reg dst ++ ", [push_" ++ toString idx.toNat ++ "];\n"
    else
      "  mov.u32 " ++ reg dst ++ ", 0;\n"
  | .addU32 dst a b =>
    "  add.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .subU32 dst a b =>
    "  sub.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .mulLoU32 dst a b =>
    "  mul.lo.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .mulHiU32 dst a b =>
    "  mul.hi.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .andU32 dst a b =>
    "  and.b32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .orU32 dst a b =>
    "  or.b32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .xorU32 dst a b =>
    "  xor.b32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n"
  | .shlU32 dst a b =>
    "  and.b32 %rt0, " ++ reg b ++ ", 31;\n" ++
    "  shl.b32 " ++ reg dst ++ ", " ++ reg a ++ ", %rt0;\n"
  | .shrU32 dst a b =>
    "  and.b32 %rt0, " ++ reg b ++ ", 31;\n" ++
    "  shr.u32 " ++ reg dst ++ ", " ++ reg a ++ ", %rt0;\n"
  | .cmpLtU32 dst a b =>
    "  setp.lt.u32 %p0, " ++ reg a ++ ", " ++ reg b ++ ";\n" ++
    "  selp.u32 " ++ reg dst ++ ", 1, 0, %p0;\n"
  | .cmpEqU32 dst a b =>
    "  setp.eq.u32 %p0, " ++ reg a ++ ", " ++ reg b ++ ";\n" ++
    "  selp.u32 " ++ reg dst ++ ", 1, 0, %p0;\n"
  | .selectU32 dst a b cond =>
    "  setp.ne.u32 %p0, " ++ reg cond ++ ", 0;\n" ++
    "  selp.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ", %p0;\n"
  | .loadU32 dst binding idxReg =>
    let b := toString (bindIdx nBinds binding)
    let lbl := "L_load_done_" ++ toString pc
    "  ld.param.u32 %rt0, [len_" ++ b ++ "];\n" ++
    "  setp.lt.u32 %p0, " ++ reg idxReg ++ ", %rt0;\n" ++
    "  mov.u32 %rt1, 0;\n" ++
    "  @!%p0 bra " ++ lbl ++ ";\n" ++
    "  ld.param.u64 %rd0, [buf_" ++ b ++ "];\n" ++
    "  mul.wide.u32 %rd1, " ++ reg idxReg ++ ", 4;\n" ++
    "  add.u64 %rd2, %rd0, %rd1;\n" ++
    "  ld.global.u32 %rt1, [%rd2];\n" ++
    lbl ++ ":\n" ++
    "  mov.u32 " ++ reg dst ++ ", %rt1;\n"
  | .storeU32 binding idxReg valReg =>
    let b := toString (bindIdx nBinds binding)
    let lbl := "L_store_done_" ++ toString pc
    "  ld.param.u32 %rt0, [len_" ++ b ++ "];\n" ++
    "  setp.lt.u32 %p0, " ++ reg idxReg ++ ", %rt0;\n" ++
    "  @!%p0 bra " ++ lbl ++ ";\n" ++
    "  ld.param.u64 %rd0, [buf_" ++ b ++ "];\n" ++
    "  mul.wide.u32 %rd1, " ++ reg idxReg ++ ", 4;\n" ++
    "  add.u64 %rd2, %rd0, %rd1;\n" ++
    "  st.global.u32 [%rd2], " ++ reg valReg ++ ";\n" ++
    lbl ++ ":\n"
  | .guardLt a b =>
    "  setp.lt.u32 %p0, " ++ reg a ++ ", " ++ reg b ++ ";\n" ++
    "  @!%p0 bra L_exit;\n"

private def emitOpsPtxAux (nRegs nBinds nPush : Nat) (pc : Nat)
    (ops : List GpuOp) (accRev : List String) : String :=
  match ops with
  | [] => String.join accRev.reverse
  | op :: rest =>
    emitOpsPtxAux nRegs nBinds nPush (pc + 1) rest (lowerOpPtx nRegs nBinds nPush pc op :: accRev)

private def emitPtxBody (k : GpuKernel) (targetSm : String) : String :=
  let nRegs := if k.numRegs.toNat == 0 then 1 else k.numRegs.toNat
  let nBinds := if k.numBindings.toNat == 0 then 1 else k.numBindings.toNat
  let nPush := k.numPushConsts.toNat
  ".target " ++ targetSm ++ "\n" ++
  ".address_size 64\n\n" ++
  ".visible .entry ix_kernel(\n" ++
  emitParams nBinds nPush ++ "\n" ++
  ")\n{\n" ++
  "  .reg .u32 %r<" ++ toString nRegs ++ ">;\n" ++
  "  .reg .u32 %rt<4>;\n" ++
  "  .reg .pred %p<4>;\n" ++
  "  .reg .u64 %rd<4>;\n" ++
  emitRegInits nRegs ++
  emitOpsPtxAux nRegs nBinds nPush 0 k.instrs [] ++
  "L_exit:\n" ++
  "  ret;\n" ++
  "}\n"

/-- Emits a complete NVIDIA PTX 8.0 compute kernel for `k`. -/
def emitPtx (k : GpuKernel) (targetSm : String := "sm_80") : String :=
  ".version 8.0\n" ++ emitPtxBody k targetSm

/-! ## Machine-Checked Proof -/

theorem emitPtx_starts_with_version (k : GpuKernel) (sm : String) :
    (emitPtx k sm).startsWith ".version 8.0\n" = true := by
  unfold emitPtx
  simp only [String.startsWith_string_iff, String.toList_append, List.prefix_append]

end IxOS.GpuPtx
