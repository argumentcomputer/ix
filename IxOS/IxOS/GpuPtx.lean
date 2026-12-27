import IxOS.GpuIR

/-!
# Pure-Lean NVIDIA PTX 8.0 Compute Kernel Emitter (`IxOS.GpuPtx`)

Lowers any portable `"IXGP"` v1/v2 `IxOS.GpuIR.GpuKernel` into NVIDIA **PTX 8.0** virtual ISA
assembly (`emitPtx`) targeting SM 8.0+ GPUs (`sm_80` default; configurable via `targetSm`).

## ABI & Lowering Conventions

- Kernel entry point: `.visible .entry ix_kernel(...)`
- Parameters:
  - For each binding `i ∈ [0, numBindings)`: `.param .u64 buf_i`, `.param .u32 len_i`
  - For each push constant `j ∈ [0, numPushConsts)`: `.param .u32 push_j`
- Virtual registers & shared memory:
  - `.reg .u32 %r<N>;` (zero-initialized kernel register file)
  - `.reg .u32 %rt<4>;` (scratch temporaries)
  - `.reg .pred %p<4>;` (scratch predicate flags)
  - `.reg .pred %p_act;` (predicated lane-active flag, initialized `setp.eq.u32 %p_act, 0, 0;`)
  - `.reg .u64 %rd<4>;` (64-bit address arithmetic)
  - When `k.ldsWords > 0`: `.shared .align 4 .u32 lds[<ldsWords>];` and `.reg .u32 %lds_off;`
- All 27 `"IXGP"` v1/v2 instructions are lowered via `IxOS.GpuIR.parseStmts` with explicit 5-bit
  shift masking (`and.b32 %rt0, ..., 31`), bounds-checked global and `.shared` memory accesses
  (`ld.global.u32` / `ld.shared.u32` returning `0` if OOB; `st.global.u32` / `st.shared.u32`
  predicated on `@%p_act` and bounds check), predicated `guardLt` (`and.pred %p_act, %p_act, %p0;`)
  so `bar.sync 0;` is never skipped by inactive lanes, and structured bounded loops.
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
  "  setp.eq.u32 %p_act, 0, 0;\n" ++
  String.join ((List.range nRegs).map fun i => "  mov.u32 %r" ++ toString i ++ ", 0;\n")

private structure PtxEmitState where
  nextLbl  : Nat
  declsRev : List String
  outRev   : List String

private def pushPtx (st : PtxEmitState) (s : String) : PtxEmitState :=
  { st with outRev := s :: st.outRev }

private def pushPtxDecl (st : PtxEmitState) (s : String) : PtxEmitState :=
  { st with declsRev := s :: st.declsRev }

private def freshLbl (st : PtxEmitState) : Nat × PtxEmitState :=
  (st.nextLbl, { st with nextLbl := st.nextLbl + 1 })

private def lowerOpPtx (nRegs nBinds nPush ldsWords : Nat)
    (st : PtxEmitState) (op : GpuOp) : PtxEmitState :=
  let reg := regStr nRegs
  match op with
  | .nop =>
    pushPtx st "  // nop\n"
  | .constU32 dst imm =>
    pushPtx st ("  mov.u32 " ++ reg dst ++ ", " ++ toString imm.toNat ++ ";\n")
  | .getGlobalIdX dst =>
    pushPtx st (
      "  mov.u32 %rt0, %ctaid.x;\n" ++
      "  mov.u32 %rt1, %ntid.x;\n" ++
      "  mov.u32 %rt2, %tid.x;\n" ++
      "  mad.lo.u32 " ++ reg dst ++ ", %rt0, %rt1, %rt2;\n")
  | .getLocalIdX dst =>
    pushPtx st ("  mov.u32 " ++ reg dst ++ ", %tid.x;\n")
  | .getGroupIdX dst =>
    pushPtx st ("  mov.u32 " ++ reg dst ++ ", %ctaid.x;\n")
  | .getGridSizeX dst =>
    pushPtx st (
      "  mov.u32 %rt0, %nctaid.x;\n" ++
      "  mov.u32 %rt1, %ntid.x;\n" ++
      "  mul.lo.u32 " ++ reg dst ++ ", %rt0, %rt1;\n")
  | .loadPushConst dst idx =>
    if idx.toNat < nPush then
      pushPtx st ("  ld.param.u32 " ++ reg dst ++ ", [push_" ++ toString idx.toNat ++ "];\n")
    else
      pushPtx st ("  mov.u32 " ++ reg dst ++ ", 0;\n")
  | .addU32 dst a b =>
    pushPtx st ("  add.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .subU32 dst a b =>
    pushPtx st ("  sub.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .mulLoU32 dst a b =>
    pushPtx st ("  mul.lo.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .mulHiU32 dst a b =>
    pushPtx st ("  mul.hi.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .andU32 dst a b =>
    pushPtx st ("  and.b32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .orU32 dst a b =>
    pushPtx st ("  or.b32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .xorU32 dst a b =>
    pushPtx st ("  xor.b32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ";\n")
  | .shlU32 dst a b =>
    pushPtx st (
      "  and.b32 %rt0, " ++ reg b ++ ", 31;\n" ++
      "  shl.b32 " ++ reg dst ++ ", " ++ reg a ++ ", %rt0;\n")
  | .shrU32 dst a b =>
    pushPtx st (
      "  and.b32 %rt0, " ++ reg b ++ ", 31;\n" ++
      "  shr.u32 " ++ reg dst ++ ", " ++ reg a ++ ", %rt0;\n")
  | .cmpLtU32 dst a b =>
    pushPtx st (
      "  setp.lt.u32 %p0, " ++ reg a ++ ", " ++ reg b ++ ";\n" ++
      "  selp.u32 " ++ reg dst ++ ", 1, 0, %p0;\n")
  | .cmpEqU32 dst a b =>
    pushPtx st (
      "  setp.eq.u32 %p0, " ++ reg a ++ ", " ++ reg b ++ ";\n" ++
      "  selp.u32 " ++ reg dst ++ ", 1, 0, %p0;\n")
  | .selectU32 dst a b cond =>
    pushPtx st (
      "  setp.ne.u32 %p0, " ++ reg cond ++ ", 0;\n" ++
      "  selp.u32 " ++ reg dst ++ ", " ++ reg a ++ ", " ++ reg b ++ ", %p0;\n")
  | .loadU32 dst binding idxReg =>
    let (id, st) := freshLbl st
    let b := toString (bindIdx nBinds binding)
    let lbl := "L_load_done_" ++ toString id
    pushPtx st (
      "  ld.param.u32 %rt0, [len_" ++ b ++ "];\n" ++
      "  setp.lt.u32 %p0, " ++ reg idxReg ++ ", %rt0;\n" ++
      "  mov.u32 %rt1, 0;\n" ++
      "  @!%p0 bra " ++ lbl ++ ";\n" ++
      "  ld.param.u64 %rd0, [buf_" ++ b ++ "];\n" ++
      "  mul.wide.u32 %rd1, " ++ reg idxReg ++ ", 4;\n" ++
      "  add.u64 %rd2, %rd0, %rd1;\n" ++
      "  ld.global.u32 %rt1, [%rd2];\n" ++
      lbl ++ ":\n" ++
      "  mov.u32 " ++ reg dst ++ ", %rt1;\n")
  | .storeU32 binding idxReg valReg =>
    let (id, st) := freshLbl st
    let b := toString (bindIdx nBinds binding)
    let lbl := "L_store_done_" ++ toString id
    pushPtx st (
      "  @!%p_act bra " ++ lbl ++ ";\n" ++
      "  ld.param.u32 %rt0, [len_" ++ b ++ "];\n" ++
      "  setp.lt.u32 %p0, " ++ reg idxReg ++ ", %rt0;\n" ++
      "  @!%p0 bra " ++ lbl ++ ";\n" ++
      "  ld.param.u64 %rd0, [buf_" ++ b ++ "];\n" ++
      "  mul.wide.u32 %rd1, " ++ reg idxReg ++ ", 4;\n" ++
      "  add.u64 %rd2, %rd0, %rd1;\n" ++
      "  @%p_act st.global.u32 [%rd2], " ++ reg valReg ++ ";\n" ++
      lbl ++ ":\n")
  | .guardLt a b =>
    pushPtx st (
      "  setp.lt.u32 %p0, " ++ reg a ++ ", " ++ reg b ++ ";\n" ++
      "  and.pred %p_act, %p_act, %p0;\n")
  | .ldsLoadU32 dst idxReg =>
    if ldsWords > 0 then
      let (id, st) := freshLbl st
      let lbl := "L_lds_load_done_" ++ toString id
      pushPtx st (
        "  setp.lt.u32 %p0, " ++ reg idxReg ++ ", " ++ toString ldsWords ++ ";\n" ++
        "  mov.u32 %rt1, 0;\n" ++
        "  @!%p0 bra " ++ lbl ++ ";\n" ++
        "  mov.u64 %rd0, lds;\n" ++
        "  shl.b32 %lds_off, " ++ reg idxReg ++ ", 2;\n" ++
        "  cvt.u64.u32 %rd1, %lds_off;\n" ++
        "  add.u64 %rd0, %rd0, %rd1;\n" ++
        "  ld.shared.u32 %rt1, [%rd0];\n" ++
        lbl ++ ":\n" ++
        "  mov.u32 " ++ reg dst ++ ", %rt1;\n")
    else
      pushPtx st ("  mov.u32 " ++ reg dst ++ ", 0;\n")
  | .ldsStoreU32 idxReg valReg =>
    if ldsWords > 0 then
      let (id, st) := freshLbl st
      let lbl := "L_lds_store_done_" ++ toString id
      pushPtx st (
        "  @!%p_act bra " ++ lbl ++ ";\n" ++
        "  setp.lt.u32 %p0, " ++ reg idxReg ++ ", " ++ toString ldsWords ++ ";\n" ++
        "  @!%p0 bra " ++ lbl ++ ";\n" ++
        "  mov.u64 %rd0, lds;\n" ++
        "  shl.b32 %lds_off, " ++ reg idxReg ++ ", 2;\n" ++
        "  cvt.u64.u32 %rd1, %lds_off;\n" ++
        "  add.u64 %rd0, %rd0, %rd1;\n" ++
        "  @%p_act st.shared.u32 [%rd0], " ++ reg valReg ++ ";\n" ++
        lbl ++ ":\n")
    else
      pushPtx st "  // ldsStoreU32 (ldsWords=0 no-op)\n"
  | .barrier =>
    pushPtx st "  bar.sync 0;\n"
  | .forBegin _ _ | .forEnd =>
    pushPtx st "  // nop\n"

mutual
  private def lowerStmtPtx (nRegs nBinds nPush ldsWords : Nat)
      (st : PtxEmitState) : Stmt → PtxEmitState
    | .op o => lowerOpPtx nRegs nBinds nPush ldsWords st o
    | .loop idxReg tripCount body =>
      let reg := regStr nRegs idxReg
      let (id, st) := freshLbl st
      let cntReg := "%loop_i_" ++ toString id
      let lLoop := "L_loop_" ++ toString id
      let lEnd := "L_end_" ++ toString id
      let st := pushPtxDecl st ("  .reg .u32 " ++ cntReg ++ ";\n")
      let st := pushPtx st (
        "  mov.u32 " ++ cntReg ++ ", 0;\n" ++
        lLoop ++ ":\n" ++
        "  setp.lt.u32 %p0, " ++ cntReg ++ ", " ++ toString tripCount ++ ";\n" ++
        "  @!%p0 bra " ++ lEnd ++ ";\n" ++
        "  mov.u32 " ++ reg ++ ", " ++ cntReg ++ ";\n")
      let st := lowerStmtsPtx nRegs nBinds nPush ldsWords st body
      pushPtx st (
        "  add.u32 " ++ cntReg ++ ", " ++ cntReg ++ ", 1;\n" ++
        "  bra " ++ lLoop ++ ";\n" ++
        lEnd ++ ":\n")

  private def lowerStmtsPtx (nRegs nBinds nPush ldsWords : Nat)
      (st : PtxEmitState) : List Stmt → PtxEmitState
    | [] => st
    | s :: rest =>
      lowerStmtsPtx nRegs nBinds nPush ldsWords
        (lowerStmtPtx nRegs nBinds nPush ldsWords st s) rest
end

private def emitPtxBody (k : GpuKernel) (targetSm : String) : String :=
  let nRegs := if k.numRegs.toNat == 0 then 1 else k.numRegs.toNat
  let nBinds := if k.numBindings.toNat == 0 then 1 else k.numBindings.toNat
  let nPush := k.numPushConsts.toNat
  let ldsWords := k.ldsWords.toNat
  let ldsDecls :=
    if ldsWords > 0 then
      "  .shared .align 4 .u32 lds[" ++ toString ldsWords ++ "];\n" ++
      "  .reg .u32 %lds_off;\n"
    else ""
  let stmts := (parseStmts k.instrs).getD []
  let stFinal := lowerStmtsPtx nRegs nBinds nPush ldsWords
    { nextLbl := 0, declsRev := [], outRev := [] } stmts
  let loopDecls := String.join stFinal.declsRev.reverse
  ".target " ++ targetSm ++ "\n" ++
  ".address_size 64\n\n" ++
  ".visible .entry ix_kernel(\n" ++
  emitParams nBinds nPush ++ "\n" ++
  ")\n{\n" ++
  "  .reg .u32 %r<" ++ toString nRegs ++ ">;\n" ++
  "  .reg .u32 %rt<4>;\n" ++
  "  .reg .pred %p<4>;\n" ++
  "  .reg .pred %p_act;\n" ++
  "  .reg .u64 %rd<4>;\n" ++
  ldsDecls ++
  loopDecls ++
  emitRegInits nRegs ++
  String.join stFinal.outRev.reverse ++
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
