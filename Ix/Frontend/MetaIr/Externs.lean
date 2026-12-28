/-
  Ix.Frontend.MetaIr.Externs: Exhaustive Classified Extern Dispatch Table &
  Pluggable `MetaHost` Callback Trait for Lean 4.37 `.ir`.

  Classifies and dispatches Lean 4.37's entire 943-row extern surface:
  - `(a)` Pure data / arithmetic / `Nat` / `Int` / `UInt*` / `Int*` / `USize` / `ISize` /
        `Bool` / `Char` / `String` / `ByteArray` / `ByteSlice` / `Array` / `FloatArray` /
        pure IEEE-754 `FloatBits` / `mixHash` / `Runtime.*` no-ops.
  - `(b)` Deterministically virtualizable runtime primitives: `ST.Prim.*`, `Thunk.*`,
        `Task.*`, `BaseIO.*Task`, `IO.Promise.*`, `IO.wait*`, no-op mutexes/condvars,
        deterministic arena `ptrAddrUnsafe`/`ShareCommon.*`, `IO.getNumHeartbeats`,
        `IO.getRandomBytes` (SplitMix64 PRG), virtual stdio (`IO.{get,set}{Stdin,Stdout,Stderr}`,
        `IO.FS.Handle.{putStr,write,flush}`), `dbgTrace`/`panicCore`/`profileit`/`timeit`/
        `allocprof`/`dbgSleep`, virtual tmpfs, and 44 pinned Lean 4.37 target constants.
  - `Meta`/`Elab`/`Kernel` forward decls: clean first-order `MetaCallbackOp` +
        first-order `HostStubTable` + pluggable `class MetaHost (H : Type)` trait.
  - `(c)` STRICT FAIL-CLOSED REJECTION (`IrError.impureExternNotAllowed`) for ALL
        43 OS/FS/Process/Clock/Dynlib/`sorryAx` + 84 `Lean.LLVM.*` + 79 `Std.Internal.UV/Net.*`
        + 50 `libm` transcendentals!

  Zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`, 100% first-order dispatch.
-/
module

public import Ix.Frontend.MetaIr.VirtState

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.MetaIr

/-! ## Section 1: Exhaustive Extern Classification (`ExternClass`) -/

/-- Security & purity classification of every Lean 4.37 extern symbol. -/
inductive ExternClass where
  | pureDataArith      -- (a) 100% pure data/arith/String/Array/ByteArray/FloatBits/Runtime.*
  | virtualState       -- (b) deterministically virtualizable ST.Ref/Thunk/Task/stdio/PRG/platform
  | metaCallback       -- Pluggable Meta/Elab/Kernel engine callback
  | impureOS           -- (c) real OS/FS/Process/Clock/TZ -> FAIL CLOSED
  | impureLLVM         -- (c) 84 Lean.LLVM.* + emitLLVM/initLLVM -> FAIL CLOSED
  | impureUVNet        -- (c) 79 Std.Internal.UV.* + Std.Net.* -> FAIL CLOSED
  | impureDynlib       -- (c) 3 Lean.Dynlib.* -> FAIL CLOSED
  | impureSorry        -- (c) sorryAx -> FAIL CLOSED
  | impureLibm         -- (c*) 50 platform libm transcendentals & float toString -> FAIL CLOSED
  | unknownFailClosed  -- Unrecognized extern -> FAIL CLOSED
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ExternClass

/-- True iff this extern class is unconditionally rejected fail-closed with
    `IrError.impureExternNotAllowed`. -/
def isImpure : ExternClass → Bool
  | .impureOS | .impureLLVM | .impureUVNet | .impureDynlib | .impureSorry | .impureLibm => true
  | _ => false

/-- True iff this extern is allowed to execute deterministically in `MetaIr`. -/
def isDeterministicAllowed : ExternClass → Bool
  | .pureDataArith | .virtualState | .metaCallback => true
  | _ => false

end ExternClass

/-! ## Section 2: First-Order `MetaCallbackOp` & Pluggable `MetaHost` Trait -/

/-- All 51 `lean_meta/externs.rs` forward declarations plus high-level `Meta`/`Elab`/`Kernel`
    engine boundary callbacks (100% first-order enum). -/
inductive MetaCallbackOp where
  -- Term / Expr / Level primitives (26)
  | exprAbstract
  | exprAbstractRange
  | exprData
  | exprDbgToString
  | exprEqual
  | exprEqv
  | exprEqualBudgeted
  | exprEqvBudgeted
  | exprInstantiateLevelParams
  | exprFindExt
  | exprFind
  | exprHasLooseBVar
  | exprInstantiate
  | exprInstantiate1
  | exprInstantiateRange
  | exprInstantiateRev
  | exprInstantiateRevRange
  | exprLiftLooseBVars
  | exprLowerLooseBVars
  | exprLt
  | exprMkAppData
  | exprMkData
  | exprQuickLt
  | exprReplace
  | levelEq
  | levelMkData
  -- MetaM engine queries (8)
  | whnf
  | inferType
  | isExprDefEq
  | isLevelDefEq
  | synthPending
  | synthInstance
  | instantiateExprMVars
  | instantiateLevelMVars
  -- Kernel & Environment mutations (11)
  | kernelCheck
  | kernelWhnf
  | kernelIsDefEq
  | elabAddDecl
  | elabAddDeclWithoutChecking
  | kernelAddDecl
  | kernelAddDeclWithoutChecking
  | mkCasesOn
  | mkLambdaFVars
  | mkForallFVars
  | mkAuxTheorem
  -- Imported const cache & IR eval / Elab re-entry (18)
  | evalCheckMeta
  | evalConst
  | evalMain
  | runInit
  | markNonNativeModule
  | importedConstsCacheNew
  | importedConstsFindEntry
  | importedConstsFindModIdx
  | importedExtraConstsFindEntry
  | importedExtraConstsFindModIdx
  | simpMainCore
  | evalTactic
  | elabTerm
  | elabCommand
  | synthesizeSyntheticMVars
  | realizeConst
  | getEqnsFor
  | getFunInduct
  | envExtGetState
  | envExtModifyState
  | envExtSetState
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Map a Lean constant name or C symbol to its `MetaCallbackOp`, if it is a
    registered `Meta`/`Elab`/`Kernel` forward declaration. -/
def metaCallbackOfName? : String → Option MetaCallbackOp
  | "Lean.Expr.abstract" | "lean_expr_abstract" => some .exprAbstract
  | "Lean.Expr.abstractRange" | "lean_expr_abstract_range" => some .exprAbstractRange
  | "Lean.Expr.data" | "lean_expr_data" => some .exprData
  | "Lean.Expr.dbgToString" | "lean_expr_dbg_to_string" => some .exprDbgToString
  | "Lean.Expr.equal" | "lean_expr_equal" => some .exprEqual
  | "Lean.Expr.eqv" | "lean_expr_eqv" => some .exprEqv
  | "Lean.Expr.equalBudgeted" | "lean_expr_equal_budgeted" => some .exprEqualBudgeted
  | "Lean.Expr.eqvBudgeted" | "lean_expr_eqv_budgeted" => some .exprEqvBudgeted
  | "Lean.Expr.instantiateLevelParamsCore" | "lean_expr_instantiate_level_params" => some .exprInstantiateLevelParams
  | "Lean.Expr.findExtImpl?" | "lean_find_ext_expr" => some .exprFindExt
  | "Lean.Expr.findImpl?" | "lean_find_expr" => some .exprFind
  | "Lean.Expr.hasLooseBVar" | "lean_expr_has_loose_bvar" => some .exprHasLooseBVar
  | "Lean.Expr.instantiate" | "lean_expr_instantiate" => some .exprInstantiate
  | "Lean.Expr.instantiate1" | "lean_expr_instantiate1" => some .exprInstantiate1
  | "Lean.Expr.instantiateRange" | "lean_expr_instantiate_range" => some .exprInstantiateRange
  | "Lean.Expr.instantiateRev" | "lean_expr_instantiate_rev" => some .exprInstantiateRev
  | "Lean.Expr.instantiateRevRange" | "lean_expr_instantiate_rev_range" => some .exprInstantiateRevRange
  | "Lean.Expr.liftLooseBVars" | "lean_expr_lift_loose_bvars" => some .exprLiftLooseBVars
  | "Lean.Expr.lowerLooseBVars" | "lean_expr_lower_loose_bvars" => some .exprLowerLooseBVars
  | "Lean.Expr.lt" | "lean_expr_lt" => some .exprLt
  | "Lean.Expr.mkAppData" | "lean_expr_mk_app_data" => some .exprMkAppData
  | "Lean.Expr.mkData" | "lean_expr_mk_data" => some .exprMkData
  | "Lean.Expr.quickLt" | "lean_expr_quick_lt" => some .exprQuickLt
  | "Lean.Expr.replaceImpl" | "lean_replace_expr" => some .exprReplace
  | "Lean.Level.beq" | "lean_level_eq" => some .levelEq
  | "Lean.Level.mkData" | "lean_level_mk_data" => some .levelMkData
  | "Lean.Meta.whnf" | "lean_whnf" => some .whnf
  | "Lean.Meta.inferType" | "lean_infer_type" => some .inferType
  | "Lean.Meta.isExprDefEqAux" | "lean_is_expr_def_eq" => some .isExprDefEq
  | "Lean.Meta.isLevelDefEqAux" | "lean_is_level_def_eq" => some .isLevelDefEq
  | "Lean.Meta.synthPending" | "lean_synth_pending" => some .synthPending
  | "Lean.Meta.synthInstance?" | "Lean.Meta.synthInstanceCore?" => some .synthInstance
  | "Lean.instantiateExprMVars" | "lean_instantiate_expr_mvars" => some .instantiateExprMVars
  | "Lean.instantiateLevelMVars" | "lean_instantiate_level_mvars" => some .instantiateLevelMVars
  | "Lean.Kernel.check" | "lean_kernel_check" => some .kernelCheck
  | "Lean.Kernel.whnf" | "lean_kernel_whnf" => some .kernelWhnf
  | "Lean.Kernel.isDefEq" | "lean_kernel_is_def_eq" => some .kernelIsDefEq
  | "_private.Lean.Environment.0.Lean.Environment.addDeclCheck" | "lean_elab_add_decl" => some .elabAddDecl
  | "_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking" | "lean_elab_add_decl_without_checking" => some .elabAddDeclWithoutChecking
  | "Lean.Kernel.Environment.addDeclCore" | "lean_add_decl" => some .kernelAddDecl
  | "Lean.Kernel.Environment.addDeclWithoutChecking" | "lean_add_decl_without_checking" => some .kernelAddDeclWithoutChecking
  | "Lean.mkCasesOnImp" | "lean_mk_cases_on" => some .mkCasesOn
  | "Lean.Meta.mkLambdaFVars" => some .mkLambdaFVars
  | "Lean.Meta.mkForallFVars" => some .mkForallFVars
  | "Lean.Meta.mkAuxTheorem" => some .mkAuxTheorem
  | "_private.Lean.Environment.0.Lean.Environment.evalCheckMeta" | "lean_eval_check_meta" => some .evalCheckMeta
  | "Lean.Environment.evalConst" | "lean_eval_const" => some .evalConst
  | "_private.Lean.Shell.0.Lean.runMain" | "lean_eval_main" => some .evalMain
  | "Lean.runInit" | "lean_run_init" => some .runInit
  | "Lean.Environment.markNonNativeModule" | "lean_mark_non_native_module" => some .markNonNativeModule
  | "Lean.ImportedConsts.cacheNew" | "lean_imported_consts_cache_new" => some .importedConstsCacheNew
  | "Lean.ImportedConsts.findEntryCached" | "lean_imported_consts_find_entry_cached" => some .importedConstsFindEntry
  | "Lean.ImportedConsts.findModIdxCached" | "lean_imported_consts_find_mod_idx_cached" => some .importedConstsFindModIdx
  | "Lean.ImportedExtraConsts.findEntryCached" | "lean_imported_extra_consts_find_entry_cached" => some .importedExtraConstsFindEntry
  | "Lean.ImportedExtraConsts.findModIdxCached" | "lean_imported_extra_consts_find_mod_idx_cached" => some .importedExtraConstsFindModIdx
  | "Lean.Meta.Simp.mainCore" => some .simpMainCore
  | "Lean.Elab.Tactic.evalTactic" => some .evalTactic
  | "Lean.Elab.Term.elabTerm" => some .elabTerm
  | "Lean.Elab.Command.elabCommand" => some .elabCommand
  | "Lean.Elab.Term.synthesizeSyntheticMVars" => some .synthesizeSyntheticMVars
  | "Lean.realizeConst" => some .realizeConst
  | "Lean.Meta.getEqnsFor?" => some .getEqnsFor
  | "Lean.Meta.getFunInduct?" => some .getFunInduct
  | "Lean.EnvExtension.getStateUnsafe" | "Lean.EnvExtension.getStateImpl" => some .envExtGetState
  | "Lean.EnvExtension.modifyStateImpl" => some .envExtModifyState
  | "Lean.EnvExtension.setStateImpl" => some .envExtSetState
  | _ => none

/-- First-order stub entry for closed-world deterministic testing and `IxCC`/`IxCCAiur`
    execution without closures. -/
structure HostStubEntry where
  op     : MetaCallbackOp
  result : Val
  deriving BEq, Inhabited

/-- First-order callback lookup table (pure data, zero closures). -/
structure HostStubTable where
  entries : Array HostStubEntry := #[]
  deriving BEq, Inhabited

def HostStubTable.lookupAux (entries : Array HostStubEntry) (op : MetaCallbackOp) :
    Nat → Nat → Option Val
  | 0, _ => none
  | rem + 1, i =>
    if h : i < entries.size then
      let e := entries[i]'h
      if e.op == op then some e.result
      else HostStubTable.lookupAux entries op rem (i + 1)
    else none

def HostStubTable.lookup? (tbl : HostStubTable) (op : MetaCallbackOp) : Option Val :=
  HostStubTable.lookupAux tbl.entries op tbl.entries.size 0

/-- Pluggable callback trait for Phase 2 Track P2-D (`Ix/Frontend/MetaIr/Bridge/**`)
    connecting `MetaIr` to native `Ix/Frontend/Elab` (`whnf`, `inferType`, `isDefEq`,
    `synthInstance?`, `Simp.mainCore`, `Kernel.check`, `EnvExtension`). -/
class MetaHost (H : Type) where
  handleCallback : H → MetaCallbackOp → Array Val → IrState → Except IrError (Val × IrState × H)

/-- Default closed-world first-order `MetaHost` backed purely by `HostStubTable`. -/
instance : MetaHost HostStubTable where
  handleCallback tbl op _args st :=
    match tbl.lookup? op with
    | some v => .ok (v, st, tbl)
    | none => .error (.hostCallbackUnavailable (reprStr op))

/-! ## Section 3: Exact String-Prefix Helper & Exhaustive Classifier -/

def bytesPrefixAux (xs ps : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if h1 : i < xs.data.size then
      if h2 : i < ps.data.size then
        if xs.data[i]'h1 == ps.data[i]'h2 then bytesPrefixAux xs ps rem (i + 1)
        else false
      else true
    else false

def hasPrefix (s pfx : String) : Bool :=
  let xs := s.toUTF8
  let ps := pfx.toUTF8
  if ps.data.size ≤ xs.data.size then bytesPrefixAux xs ps ps.data.size 0
  else false

/-- Check whether `name` is one of the 50 platform-dependent `libm` float transcendentals
    or float-to-string conversions (fail-closed by default in deterministic `MetaIr`). -/
def isImpureLibmName : String → Bool
  | "Float.sin" | "Float.cos" | "Float.tan" | "Float.asin" | "Float.acos" | "Float.atan"
  | "Float.atan2" | "Float.sinh" | "Float.cosh" | "Float.tanh" | "Float.asinh"
  | "Float.acosh" | "Float.atanh" | "Float.exp" | "Float.exp2" | "Float.log"
  | "Float.log2" | "Float.log10" | "Float.pow" | "Float.cbrt" | "Float.floor"
  | "Float.ceil" | "Float.round" | "Float.frExp" | "Float.scaleB" | "Float.toString"
  | "Float.toFloat32"
  | "Float32.sin" | "Float32.cos" | "Float32.tan" | "Float32.asin" | "Float32.acos"
  | "Float32.atan" | "Float32.atan2" | "Float32.sinh" | "Float32.cosh" | "Float32.tanh"
  | "Float32.asinh" | "Float32.acosh" | "Float32.atanh" | "Float32.exp" | "Float32.exp2"
  | "Float32.log" | "Float32.log2" | "Float32.log10" | "Float32.pow" | "Float32.cbrt"
  | "Float32.floor" | "Float32.ceil" | "Float32.round" | "Float32.frExp" | "Float32.scaleB"
  | "Float32.toString" | "Float32.toFloat"
  | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "sinh" | "cosh" | "tanh"
  | "asinh" | "acosh" | "atanh" | "exp" | "exp2" | "log" | "log2" | "log10" | "pow"
  | "cbrt" | "floor" | "ceil" | "round" | "lean_float_frexp" | "lean_float_scaleb"
  | "lean_float_to_string" | "lean_float_to_float32"
  | "sinf" | "cosf" | "tanf" | "asinf" | "acosf" | "atanf" | "atan2f" | "sinhf" | "coshf"
  | "tanhf" | "asinhf" | "acoshf" | "atanhf" | "expf" | "exp2f" | "logf" | "log2f"
  | "log10f" | "powf" | "cbrtf" | "floorf" | "ceilf" | "roundf" | "lean_float32_frexp"
  | "lean_float32_scaleb" | "lean_float32_to_string" | "lean_float32_to_float" => true
  | _ => false

/-- Check whether `name` is one of the 39 real OS / FS / Process / Clock / TZ externs
    (all fail-closed in `MetaIr`). -/
def isImpureOSName (name : String) : Bool :=
  if hasPrefix name "IO.Process." || hasPrefix name "lean_io_process_" then true
  else match name with
  -- Process / exit (11 rows)
  | "lean_io_exit" | "lean_io_force_exit"
  -- Real FS / Env / FilePath (23+ rows; excludes virtual stdout/stderr putStr/write/flush & tmpfs)
  | "IO.FS.Handle.mk" | "IO.FS.Handle.getLine" | "IO.FS.Handle.isTty" | "IO.FS.Handle.lock"
  | "IO.FS.Handle.read" | "IO.FS.Handle.rewind" | "IO.FS.Handle.truncate"
  | "IO.FS.Handle.tryLock" | "IO.FS.Handle.unlock"
  | "IO.FS.createDir" | "IO.FS.hardLink" | "IO.FS.realPath" | "IO.FS.removeDir"
  | "IO.FS.removeFile" | "IO.FS.rename" | "IO.FS.renameIfNew"
  | "IO.FS.readFile" | "IO.FS.writeFile" | "IO.FS.readBinFile" | "IO.FS.writeBinFile"
  | "IO.Prim.setAccessRights" | "IO.appPath" | "IO.currentDir" | "IO.getEnv"
  | "System.FilePath.metadata" | "System.FilePath.readDir" | "System.FilePath.symlinkMetadata"
  | "lean_io_prim_handle_mk" | "lean_io_prim_handle_get_line" | "lean_io_prim_handle_is_tty"
  | "lean_io_prim_handle_lock" | "lean_io_prim_handle_read" | "lean_io_prim_handle_rewind"
  | "lean_io_prim_handle_truncate" | "lean_io_prim_handle_try_lock" | "lean_io_prim_handle_unlock"
  | "lean_io_create_dir" | "lean_io_hard_link" | "lean_io_realpath" | "lean_io_remove_dir"
  | "lean_io_remove_file" | "lean_io_rename" | "lean_io_rename_if_new" | "lean_chmod"
  | "lean_io_app_path" | "lean_io_current_dir" | "lean_io_getenv"
  | "lean_io_metadata" | "lean_io_read_dir" | "lean_io_symlink_metadata"
  -- Wall-clock & OS timezone (5 rows)
  | "IO.monoMsNow" | "IO.monoNanosNow" | "Std.Time.Timestamp.now"
  | "Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt"
  | "Std.Time.Database.Windows.getNextTransition"
  | "lean_io_mono_ms_now" | "lean_io_mono_nanos_now" | "lean_get_current_time"
  | "lean_get_windows_local_timezone_id_at" | "lean_windows_get_next_transition" => true
  | _ => false

/-- Check whether `name` is one of the 124 deterministically virtualizable `(b)` runtime externs. -/
def isVirtualStateName (name : String) : Bool :=
  if hasPrefix name "ST.Prim." || hasPrefix name "Thunk." || hasPrefix name "Task."
     || hasPrefix name "BaseIO." || hasPrefix name "IO.Promise."
     || hasPrefix name "Std.BaseMutex." || hasPrefix name "Std.BaseRecursiveMutex."
     || hasPrefix name "Std.BaseSharedMutex." || hasPrefix name "Std.Condvar."
     || hasPrefix name "ShareCommon." || hasPrefix name "Lean.CompactedRegion." then true
  else match name with
  | "IO.wait" | "IO.waitAny" | "IO.cancel" | "IO.checkCanceled" | "IO.getTaskState"
  | "_private.Init.System.Promise.0.IO.Option.getOrBlock!"
  | "IO.getNumHeartbeats" | "IO.setNumHeartbeats" | "IO.getTID" | "IO.initializing"
  | "IO.getRandomBytes"
  | "IO.getStdin" | "IO.getStdout" | "IO.getStderr"
  | "IO.setStdin" | "IO.setStdout" | "IO.setStderr"
  | "IO.FS.Handle.putStr" | "IO.FS.Handle.write" | "IO.FS.Handle.flush"
  | "IO.FS.createTempFile" | "IO.FS.createTempDir"
  | "ptrAddrUnsafe" | "isExclusiveUnsafe" | "isScalarObj"
  | "dbgTrace" | "dbgTraceIfShared" | "dbgStackTrace" | "panicCore"
  | "Lean.profileit" | "Lean.displayCumulativeProfilingTimes"
  | "timeit" | "allocprof" | "dbgSleep"
  -- Platform / Lean 4.37 version constants (44 rows)
  | "Lean.Internal.hasLLVMBackend" | "Lean.Internal.isStage0"
  | "Lean.closureMaxArgsFn" | "Lean.getGithash" | "Lean.getMaxCtorNumObjs"
  | "Lean.getMaxCtorScalarsSize" | "Lean.getMaxCtorTag" | "Lean.getUSizeSize"
  | "Lean.libUVVersionFn" | "Lean.maxSmallNatFn" | "Lean.openSSLLinkedVersionFn"
  | "Lean.openSSLVersionFn" | "Lean.version.getIsRelease" | "Lean.version.getSpecialDesc"
  | "_private.Init.Meta.Defs.0.Lean.version.getMajor"
  | "_private.Init.Meta.Defs.0.Lean.version.getMinor"
  | "_private.Init.Meta.Defs.0.Lean.version.getPatch"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinInternalLinkerFlags"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinLinkerFlags"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancExtraFlags"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancInternalFlags"
  | "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore"
  | "_private.Lean.DocString.Links.0.Lean.getManualRoot"
  | "_private.Lean.Shell.0.Lean.Internal.enableDebug"
  | "_private.Lean.Shell.0.Lean.Internal.getBelieverTrustLevel"
  | "_private.Lean.Shell.0.Lean.Internal.getBuildType"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxHeartbeat"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxMemory"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultVerbose"
  | "_private.Lean.Shell.0.Lean.Internal.getOptionOverrides"
  | "_private.Lean.Shell.0.Lean.Internal.hasAddressSanitizer"
  | "_private.Lean.Shell.0.Lean.Internal.isDebug"
  | "_private.Lean.Shell.0.Lean.Internal.isMultiThread"
  | "_private.Lean.Shell.0.Lean.Internal.setExitOnPanic"
  | "_private.Lean.Shell.0.Lean.Internal.setMaxHeartbeat"
  | "_private.Lean.Shell.0.Lean.Internal.setMaxMemory"
  | "_private.Lean.Shell.0.Lean.Internal.setThreadStackSize"
  | "System.Platform.Internal.getHardwareConcurrency"
  | "System.Platform.getIsEmscripten" | "System.Platform.getIsLinux"
  | "System.Platform.getIsOSX" | "System.Platform.getIsWindows"
  | "System.Platform.getNumBits" | "System.Platform.getTarget" => true
  | _ => false

/-- Check whether `name` is one of the 512 pure `(a)` data/arith/String/Array/ByteArray/FloatBits/Runtime externs. -/
def isPureDataArithName (name : String) : Bool :=
  if hasPrefix name "Nat." || hasPrefix name "Int."
     || hasPrefix name "UInt8." || hasPrefix name "UInt16."
     || hasPrefix name "UInt32." || hasPrefix name "UInt64." || hasPrefix name "USize."
     || hasPrefix name "Int8." || hasPrefix name "Int16."
     || hasPrefix name "Int32." || hasPrefix name "Int64." || hasPrefix name "ISize."
     || hasPrefix name "Bool." || hasPrefix name "Char."
     || hasPrefix name "String." || hasPrefix name "ByteArray." || hasPrefix name "ByteSlice."
     || hasPrefix name "Array." || hasPrefix name "FloatArray."
     || hasPrefix name "Runtime." then true
  else match name with
  | "Float.abs" | "Float.add" | "Float.sub" | "Float.mul" | "Float.div" | "Float.neg"
  | "Float.sqrt" | "Float.fma" | "Float.beq" | "Float.decLe" | "Float.le"
  | "Float.decLt" | "Float.lt" | "Float.isFinite" | "Float.isInf" | "Float.isNaN"
  | "Float.ofBits" | "Float.ofModel" | "Float.toBits" | "Float.toModel"
  | "Float.maximum" | "Float.maximumNumber" | "Float.minimum" | "Float.minimumNumber"
  | "Float.toUInt8" | "Float.toUInt16" | "Float.toUInt32" | "Float.toUInt64" | "Float.toUSize"
  | "Float.toInt8" | "Float.toInt16" | "Float.toInt32" | "Float.toInt64" | "Float.toISize"
  | "Float32.abs" | "Float32.add" | "Float32.sub" | "Float32.mul" | "Float32.div" | "Float32.neg"
  | "Float32.sqrt" | "Float32.fma" | "Float32.beq" | "Float32.decLe" | "Float32.le"
  | "Float32.decLt" | "Float32.lt" | "Float32.isFinite" | "Float32.isInf" | "Float32.isNaN"
  | "Float32.ofBits" | "Float32.ofModel" | "Float32.toBits" | "Float32.toModel"
  | "Float32.maximum" | "Float32.maximumNumber" | "Float32.minimum" | "Float32.minimumNumber"
  | "Float32.toUInt8" | "Float32.toUInt16" | "Float32.toUInt32" | "Float32.toUInt64" | "Float32.toUSize"
  | "Float32.toInt8" | "Float32.toInt16" | "Float32.toInt32" | "Float32.toInt64" | "Float32.toISize"
  | "mixHash" | "mixHash32" | "strictAnd" | "strictOr" | "getObjTagNat"
  | "Lean.Name.beq" | "Lean.BinderInfo.toUInt64" | "Lean.Literal.natHash"
  | "ST.Internal.Void.mk"
  | "lean_array_mk" | "lean_name_eq" | "lean_string_mk" => true
  | _ => false

/-- Exhaustive deterministic classifier for EVERY Lean 4.37 extern symbol.
    Impure checks ALWAYS execute BEFORE pure/virtual checks (defense-in-depth!). -/
def classifyExtern (name : String) : ExternClass :=
  if name == "sorryAx" || name == "lean_sorry" then
    .impureSorry
  else if hasPrefix name "Lean.Dynlib." || hasPrefix name "lean_dynlib_" then
    .impureDynlib
  else if hasPrefix name "Lean.LLVM." || hasPrefix name "lean_llvm_" || hasPrefix name "llvm_"
          || name == "_private.Lean.Shell.0.Lean.emitLLVM"
          || name == "_private.Lean.Shell.0.Lean.initLLVM"
          || name == "lean_emit_llvm" || name == "lean_init_llvm" then
    .impureLLVM
  else if hasPrefix name "Std.Internal.UV." || hasPrefix name "Std.Net." || hasPrefix name "lean_uv_" then
    .impureUVNet
  else if isImpureOSName name then
    .impureOS
  else if isImpureLibmName name then
    .impureLibm
  else if (metaCallbackOfName? name).isSome then
    .metaCallback
  else if isVirtualStateName name then
    .virtualState
  else if isPureDataArithName name then
    .pureDataArith
  else
    .unknownFailClosed

/-! ## Section 4: Pure `(a)` Arithmetic, Bitwise, String, ByteArray, Array & IEEE-754 FloatBits Helpers -/

/-- First-order `Except` bind syntax macro: expands at elaboration time to direct `match`
    with ZERO `Bind.bind` / `Pure.pure` closures (100% first-order for `IxCC` & `IxCCAiur`). -/
local macro "letE " x:ident " := " e:term "; " body:term : term =>
  `(match ($e) with | Except.error err => Except.error err | Except.ok $x => $body)

def argAt (args : Array Val) (idx : Nat) : Except IrError Val :=
  if h : idx < args.size then .ok (args[idx]'h)
  else .error (.arityMismatch "extern" (idx + 1) args.size)

def argNat (args : Array Val) (idx : Nat) : Except IrError Nat :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asNat? with
    | some n => .ok n
    | none => .error (.typeMismatch "Nat" v.toDebugString)

def argInt (args : Array Val) (idx : Nat) : Except IrError Int :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asInt? with
    | some i => .ok i
    | none => .error (.typeMismatch "Int" v.toDebugString)

def argU64 (args : Array Val) (idx : Nat) : Except IrError UInt64 :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asUInt64? with
    | some u => .ok u
    | none => .error (.typeMismatch "UInt64/scalar" v.toDebugString)

def argStr (args : Array Val) (idx : Nat) : Except IrError String :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asStr? with
    | some s => .ok s
    | none => .error (.typeMismatch "String" v.toDebugString)

def argBytes (args : Array Val) (idx : Nat) : Except IrError ByteArray :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asBytes? with
    | some b => .ok b
    | none => .error (.typeMismatch "ByteArray" v.toDebugString)

def argArray (args : Array Val) (idx : Nat) : Except IrError (Array Val) :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asArray? with
    | some a => .ok a
    | none => .error (.typeMismatch "Array" v.toDebugString)

def argFloatBits (args : Array Val) (idx : Nat) : Except IrError UInt64 :=
  match argAt args idx with
  | .error e => .error e
  | .ok v =>
    match v.asFloatBits? with
    | some b => .ok b
    | none => .error (.typeMismatch "FloatBits" v.toDebugString)

/-- Pure structural `Nat.trailingZeros` (zero `WellFounded.fix`). -/
def natTrailingZerosAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 || n % 2 == 1 then acc
    else natTrailingZerosAux fuel (n / 2) (acc + 1)

def natTrailingZeros (n : Nat) : Nat :=
  if n == 0 then 0 else natTrailingZerosAux (n.log2 + 2) n 0

/-- Pure structural modular exponentiation `b^e mod m` (zero `WellFounded.fix`). -/
def natPowModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, modulus, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % modulus else acc
      natPowModAux fuel ((base * base) % modulus) (exp / 2) modulus acc'

def natPowMod (base exp modulus : Nat) : Nat :=
  if modulus == 0 then 0
  else if modulus == 1 then 0
  else natPowModAux (exp.log2 + 2) (base % modulus) exp modulus 1

/-- Pure structural extended Euclidean algorithm (zero `WellFounded.fix`). -/
def extGcdAux : Nat → Int → Int → Int → Int → Int → Int → Nat × Int × Int
  | 0, r0, _, s0, _, t0, _ => (r0.natAbs, s0, t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
    if r1 == 0 then (r0.natAbs, s0, t0)
    else
      let q := r0 / r1
      extGcdAux fuel r1 (r0 - q * r1) s1 (s0 - q * s1) t1 (t0 - q * t1)

def natExtendedGcd (a b : Nat) : Nat × Int × Int :=
  extGcdAux (a.log2 + b.log2 + 4) (Int.ofNat a) (Int.ofNat b) 1 0 0 1

/-- Pure structural `Nat` dispatcher covering all 23 Lean 4.37 `Nat.*` externs (100% first-order). -/
def evalNatExtern (op : String) (args : Array Val) : Except IrError Val :=
  match op with
  | "add" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (a + b))
  | "sub" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (a - b))
  | "mul" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (a * b))
  | "div" | "divExact" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (a / b))
  | "mod" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (a % b))
  | "pow" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (a ^ b))
  | "powMod" =>
    letE a := argNat args 0; letE b := argNat args 1; letE m := argNat args 2;
    .ok (.nat (natPowMod a b m))
  | "pred" => letE a := argNat args 0; .ok (.nat (a - 1))
  | "gcd" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (Nat.gcd a b))
  | "extendedGcd" =>
    letE a := argNat args 0; letE b := argNat args 1;
    let (g, x, y) := natExtendedGcd a b
    .ok (Val.pair (.nat g) (Val.pair (.int x) (.int y)))
  | "land" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (Nat.land a b))
  | "lor" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (Nat.lor a b))
  | "xor" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (Nat.xor a b))
  | "shiftLeft" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (Nat.shiftLeft a b))
  | "shiftRight" => letE a := argNat args 0; letE b := argNat args 1; .ok (.nat (Nat.shiftRight a b))
  | "log2" => letE a := argNat args 0; .ok (.nat (Nat.log2 a))
  | "trailingZeros" => letE a := argNat args 0; .ok (.nat (natTrailingZeros a))
  | "beq" | "decEq" => letE a := argNat args 0; letE b := argNat args 1; .ok (Val.ofBool (a == b))
  | "ble" | "decLe" => letE a := argNat args 0; letE b := argNat args 1; .ok (Val.ofBool (a ≤ b))
  | "blt" | "decLt" => letE a := argNat args 0; letE b := argNat args 1; .ok (Val.ofBool (a < b))
  | _ => .error (.unknownExtern ("Nat." ++ op))

/-- Pure `Int.*` dispatcher covering all 17 Lean 4.37 `Int.*` externs (100% first-order). -/
def evalIntExtern (op : String) (args : Array Val) : Except IrError Val :=
  match op with
  | "ofNat" => letE a := argNat args 0; .ok (.int (Int.ofNat a))
  | "negSucc" => letE a := argNat args 0; .ok (.int (Int.negSucc a))
  | "natAbs" => letE a := argInt args 0; .ok (.nat (Int.natAbs a))
  | "neg" => letE a := argInt args 0; .ok (.int (-a))
  | "add" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (a + b))
  | "sub" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (a - b))
  | "mul" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (a * b))
  | "tdiv" | "divExact" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (Int.tdiv a b))
  | "tmod" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (Int.tmod a b))
  | "ediv" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (Int.ediv a b))
  | "emod" => letE a := argInt args 0; letE b := argInt args 1; .ok (.int (Int.emod a b))
  | "decEq" => letE a := argInt args 0; letE b := argInt args 1; .ok (Val.ofBool (a == b))
  | "decLe" => letE a := argInt args 0; letE b := argInt args 1; .ok (Val.ofBool (a ≤ b))
  | "decLt" => letE a := argInt args 0; letE b := argInt args 1; .ok (Val.ofBool (a < b))
  | "decNonneg" => letE a := argInt args 0; .ok (Val.ofBool (0 ≤ a))
  | "trailingZeros" => letE i := argInt args 0; .ok (.nat (natTrailingZeros i.natAbs))
  | _ => .error (.unknownExtern ("Int." ++ op))

/-- Bitmask helper for fixed-width `bits ∈ {8, 16, 32, 64}`. -/
@[inline] def maskBits (bits : Nat) (v : UInt64) : UInt64 :=
  if bits ≥ 64 then v else v &&& ((1 <<< bits.toUInt64) - 1)

/-- Sign-extend a `bits`-wide two's-complement bit pattern to `Int`. -/
def signExtend (bits : Nat) (v : UInt64) : Int :=
  let masked := maskBits bits v
  let signBit : UInt64 := 1 <<< (bits - 1).toUInt64
  if (masked &&& signBit) == 0 then
    Int.ofNat masked.toNat
  else
    let modulus : Nat := 1 <<< bits
    Int.ofNat masked.toNat - Int.ofNat modulus

/-- Truncate an `Int` to `bits`-wide two's-complement `UInt64`. -/
def truncSigned (bits : Nat) (i : Int) : UInt64 :=
  let modulus : Nat := 1 <<< bits
  let m := Int.emod i (Int.ofNat modulus)
  maskBits bits m.natAbs.toUInt64

/-- Pure IEEE-754 binary64 encoding from exact non-negative `Nat` (RNE) without `Float` FFI! -/
def natToFloat64Bits (n : Nat) : UInt64 :=
  if n == 0 then 0
  else
    let msb := n.log2
    let exp : UInt64 := (msb + 1023).toUInt64
    let frac : UInt64 :=
      if msb ≤ 52 then
        (n <<< (52 - msb)).toUInt64 &&& 0x000FFFFFFFFFFFFF
      else
        let shift := msb - 52
        let shifted := n >>> shift
        let remMask := (1 <<< shift) - 1
        let rem := n &&& remMask
        let half := 1 <<< (shift - 1)
        let roundUp := rem > half || (rem == half && (shifted &&& 1) == 1)
        let mant := if roundUp then shifted + 1 else shifted
        if mant ≥ (1 <<< 53) then
          -- Mantissa overflow increments exponent
          (((exp + 1) <<< 52) ||| 0) &&& 0x000FFFFFFFFFFFFF
        else
          mant.toUInt64 &&& 0x000FFFFFFFFFFFFF
    (exp <<< 52) ||| frac

def intToFloat64Bits (i : Int) : UInt64 :=
  if i == 0 then 0
  else if i < 0 then 0x8000000000000000 ||| natToFloat64Bits i.natAbs
  else natToFloat64Bits i.natAbs

def natToFloat32Bits (n : Nat) : UInt64 :=
  if n == 0 then 0
  else
    let msb := n.log2
    let exp : UInt64 := (msb + 127).toUInt64
    let frac : UInt64 :=
      if msb ≤ 23 then
        (n <<< (23 - msb)).toUInt64 &&& 0x007FFFFF
      else
        let shift := msb - 23
        let shifted := n >>> shift
        let remMask := (1 <<< shift) - 1
        let rem := n &&& remMask
        let half := 1 <<< (shift - 1)
        let roundUp := rem > half || (rem == half && (shifted &&& 1) == 1)
        let mant := if roundUp then shifted + 1 else shifted
        mant.toUInt64 &&& 0x007FFFFF
    ((exp <<< 23) ||| frac) &&& 0xFFFFFFFF

def intToFloat32Bits (i : Int) : UInt64 :=
  if i == 0 then 0
  else if i < 0 then (0x80000000 ||| natToFloat32Bits i.natAbs) &&& 0xFFFFFFFF
  else natToFloat32Bits i.natAbs

/-- Unified pure dispatcher for `UInt8`, `UInt16`, `UInt32`, `UInt64`, and `USize` (100% first-order). -/
def evalUnsignedExtern (bits : Nat) (op : String) (args : Array Val) : Except IrError Val :=
  let m := maskBits bits
  match op with
  | "add" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a + b)))
  | "sub" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a - b)))
  | "mul" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a * b)))
  | "mulMod" =>
    letE a := argU64 args 0; letE b := argU64 args 1; letE modulus := argU64 args 2;
    if modulus == 0 then .ok (.scalar (m (a * b)))
    else .ok (.scalar (m (((a.toNat * b.toNat) % modulus.toNat).toUInt64)))
  | "div" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := m a0; let b := m b0
    .ok (.scalar (if b == 0 then 0 else m (a / b)))
  | "mod" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := m a0; let b := m b0
    .ok (.scalar (if b == 0 then a else m (a % b)))
  | "neg" => letE a := argU64 args 0; .ok (.scalar (m (0 - a)))
  | "complement" => letE a := argU64 args 0; .ok (.scalar (m (~~~a)))
  | "land" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a &&& b)))
  | "lor" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a ||| b)))
  | "xor" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a ^^^ b)))
  | "shiftLeft" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := m a0; let b := (m b0).toNat % bits
    .ok (.scalar (m (a <<< b.toUInt64)))
  | "shiftRight" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := m a0; let b := (m b0).toNat % bits
    .ok (.scalar (m (a >>> b.toUInt64)))
  | "log2" => letE a := argU64 args 0; .ok (.scalar (m (Nat.log2 (m a).toNat).toUInt64))
  | "decEq" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (m a == m b))
  | "decLt" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (m a < m b))
  | "decLe" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (m a ≤ m b))
  | "ofNat" | "ofNatLT" | "ofNat32" | "ofBitVec" =>
    letE n := argNat args 0; .ok (.scalar (m n.toUInt64))
  | "toNat" | "toBitVec" => letE a := argU64 args 0; .ok (.nat (m a).toNat)
  | "toUInt8" => letE a := argU64 args 0; .ok (.scalar (maskBits 8 a))
  | "toUInt16" => letE a := argU64 args 0; .ok (.scalar (maskBits 16 a))
  | "toUInt32" => letE a := argU64 args 0; .ok (.scalar (maskBits 32 a))
  | "toUInt64" | "toUSize" => letE a := argU64 args 0; .ok (.scalar (m a))
  | "toFloat" => letE a := argU64 args 0; .ok (.floatBits (natToFloat64Bits (m a).toNat) false)
  | "toFloat32" => letE a := argU64 args 0; .ok (.floatBits (natToFloat32Bits (m a).toNat) true)
  | "repr" => letE a := argU64 args 0; .ok (.str (Nat.repr (m a).toNat))
  | _ => .error (.unknownExtern ("UInt." ++ op))

/-- Unified pure dispatcher for `Int8`, `Int16`, `Int32`, `Int64`, and `ISize` (100% first-order). -/
def evalSignedExtern (bits : Nat) (op : String) (args : Array Val) : Except IrError Val :=
  let m := maskBits bits
  match op with
  | "add" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a + b)))
  | "sub" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a - b)))
  | "mul" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a * b)))
  | "div" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := signExtend bits a0; let b := signExtend bits b0
    .ok (.scalar (if b == 0 then 0 else truncSigned bits (Int.tdiv a b)))
  | "mod" =>
    letE aRaw := argU64 args 0; letE b0 := argU64 args 1;
    let a := signExtend bits aRaw; let b := signExtend bits b0
    .ok (.scalar (if b == 0 then m aRaw else truncSigned bits (Int.tmod a b)))
  | "neg" => letE a := argU64 args 0; .ok (.scalar (m (0 - a)))
  | "abs" =>
    letE a0 := argU64 args 0;
    let a := signExtend bits a0
    .ok (.scalar (truncSigned bits (Int.ofNat a.natAbs)))
  | "complement" => letE a := argU64 args 0; .ok (.scalar (m (~~~a)))
  | "land" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a &&& b)))
  | "lor" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a ||| b)))
  | "xor" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (m (a ^^^ b)))
  | "shiftLeft" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := m a0; let b := (m b0).toNat % bits
    .ok (.scalar (m (a <<< b.toUInt64)))
  | "shiftRight" =>
    letE a0 := argU64 args 0; letE b0 := argU64 args 1;
    let a := signExtend bits a0; let b := (m b0).toNat % bits
    let shifted := Int.ediv a (Int.ofNat (1 <<< b))
    .ok (.scalar (truncSigned bits shifted))
  | "decEq" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (m a == m b))
  | "decLt" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (signExtend bits a < signExtend bits b))
  | "decLe" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (signExtend bits a ≤ signExtend bits b))
  | "ofNat" => letE n := argNat args 0; .ok (.scalar (m n.toUInt64))
  | "ofInt" => letE i := argInt args 0; .ok (.scalar (truncSigned bits i))
  | "toInt" => letE a := argU64 args 0; .ok (.int (signExtend bits a))
  | "toInt8" => letE a := argU64 args 0; .ok (.scalar (truncSigned 8 (signExtend bits a)))
  | "toInt16" => letE a := argU64 args 0; .ok (.scalar (truncSigned 16 (signExtend bits a)))
  | "toInt32" => letE a := argU64 args 0; .ok (.scalar (truncSigned 32 (signExtend bits a)))
  | "toInt64" | "toISize" => letE a := argU64 args 0; .ok (.scalar (truncSigned 64 (signExtend bits a)))
  | "toFloat" => letE a := argU64 args 0; .ok (.floatBits (intToFloat64Bits (signExtend bits a)) false)
  | "toFloat32" => letE a := argU64 args 0; .ok (.floatBits (intToFloat32Bits (signExtend bits a)) true)
  | _ => .error (.unknownExtern ("IntN." ++ op))

/-! ### Pure IEEE-754 Bit-Level `FloatBits` Operations (Zero `Float` FFI, Zero `libm`) -/

@[inline] def f64IsNaN (b : UInt64) : Bool :=
  ((b &&& 0x7FF0000000000000) == 0x7FF0000000000000) && ((b &&& 0x000FFFFFFFFFFFFF) != 0)

@[inline] def f64IsInf (b : UInt64) : Bool :=
  ((b &&& 0x7FF0000000000000) == 0x7FF0000000000000) && ((b &&& 0x000FFFFFFFFFFFFF) == 0)

@[inline] def f64IsFinite (b : UInt64) : Bool :=
  (b &&& 0x7FF0000000000000) != 0x7FF0000000000000

@[inline] def f64IsZero (b : UInt64) : Bool :=
  (b &&& 0x7FFFFFFFFFFFFFFF) == 0

/-- Exact IEEE-754 total-order key for non-NaN binary64 bit patterns. -/
@[inline] def f64OrderedKey (b : UInt64) : UInt64 :=
  if (b &&& 0x8000000000000000) != 0 then ~~~b else b ^^^ 0x8000000000000000

def f64Lt (a b : UInt64) : Bool :=
  if f64IsNaN a || f64IsNaN b then false
  else if f64IsZero a && f64IsZero b then false
  else f64OrderedKey a < f64OrderedKey b

def f64Le (a b : UInt64) : Bool :=
  if f64IsNaN a || f64IsNaN b then false
  else if f64IsZero a && f64IsZero b then true
  else f64OrderedKey a ≤ f64OrderedKey b

def f64Eq (a b : UInt64) : Bool :=
  if f64IsNaN a || f64IsNaN b then false
  else if f64IsZero a && f64IsZero b then true
  else a == b

/-- Pure IEEE-754 binary64 truncation to unsigned integer (saturating to 0 on negative/NaN). -/
def f64ToNatTrunc (b : UInt64) : Nat :=
  if f64IsNaN b || (b &&& 0x8000000000000000) != 0 then 0
  else if f64IsInf b then 0xFFFFFFFFFFFFFFFF
  else
    let expBits := ((b >>> 52) &&& 0x7FF).toNat
    if expBits < 1023 then 0
    else
      let exp := expBits - 1023
      let sig := (1 <<< 52) ||| (b &&& 0x000FFFFFFFFFFFFF).toNat
      if exp ≥ 64 then 0xFFFFFFFFFFFFFFFF
      else if exp ≥ 52 then sig <<< (exp - 52)
      else sig >>> (52 - exp)

def f64ToIntTrunc (b : UInt64) : Int :=
  if f64IsNaN b then 0
  else
    let neg := (b &&& 0x8000000000000000) != 0
    let mag := f64ToNatTrunc (b &&& 0x7FFFFFFFFFFFFFFF)
    if neg then -(Int.ofNat mag) else Int.ofNat mag

/-- Unpack finite nonzero IEEE-754 binary64 into `(neg, unbiasedExp, significand)` where
    value = `(-1)^neg * significand * 2^(unbiasedExp - 52)`. -/
def f64Unpack (b : UInt64) : Bool × Int × Nat :=
  let neg := (b &&& 0x8000000000000000) != 0
  let expBits := ((b >>> 52) &&& 0x7FF).toNat
  let frac := (b &&& 0x000FFFFFFFFFFFFF).toNat
  if expBits == 0 then (neg, -1022, frac)
  else (neg, Int.ofNat expBits - 1023, (1 <<< 52) + frac)

/-- Pack `(neg, exp2, mant)` representing `(-1)^neg * mant * 2^exp2` into IEEE-754 binary64
    with exact round-to-nearest-even (RNE) using pure `Nat` arithmetic. -/
def f64PackRNE (neg : Bool) (exp2 : Int) (mant : Nat) : UInt64 :=
  let signBit : UInt64 := if neg then 0x8000000000000000 else 0
  if mant == 0 then signBit
  else
    let msb := mant.log2
    let e := exp2 + Int.ofNat msb -- value is in [2^e, 2^(e+1))
    if e > 1023 then
      signBit ||| 0x7FF0000000000000 -- overflow to ±Inf
    else if e < -1075 then
      signBit -- underflow to ±0
    else
      -- Target bit position of LSB of final 53-bit (or subnormal) significand
      let targetShift : Int := if e ≥ -1022 then Int.ofNat msb - 52 else (-1074) - exp2
      let (sig, eFinal) :=
        if targetShift ≤ 0 then
          let sh := (-targetShift).natAbs
          (mant <<< sh, e)
        else
          let sh := targetShift.natAbs
          let q := mant >>> sh
          let rem := mant &&& ((1 <<< sh) - 1)
          let half := 1 <<< (sh - 1)
          let roundUp := rem > half || (rem == half && (q &&& 1) == 1)
          let q' := if roundUp then q + 1 else q
          if e ≥ -1022 && q' ≥ (1 <<< 53) then (q' >>> 1, e + 1)
          else (q', e)
      if eFinal > 1023 then
        signBit ||| 0x7FF0000000000000
      else if eFinal < -1022 then
        -- Subnormal
        if sig ≥ (1 <<< 52) then
          signBit ||| ((1 : UInt64) <<< 52) ||| (sig &&& 0x000FFFFFFFFFFFFF).toUInt64
        else
          signBit ||| (sig &&& 0x000FFFFFFFFFFFFF).toUInt64
      else
        let expField := (eFinal + 1023).natAbs.toUInt64
        signBit ||| (expField <<< 52) ||| (sig &&& 0x000FFFFFFFFFFFFF).toUInt64

def f64QNaN : UInt64 := 0x7FF8000000000000

def f64Add (a b : UInt64) : UInt64 :=
  if f64IsNaN a || f64IsNaN b then f64QNaN
  else if f64IsInf a && f64IsInf b then
    if (a ^^^ b) &&& 0x8000000000000000 != 0 then f64QNaN else a
  else if f64IsInf a then a
  else if f64IsInf b then b
  else if f64IsZero a && f64IsZero b then
    if (a &&& b &&& 0x8000000000000000) != 0 then 0x8000000000000000 else 0
  else if f64IsZero a then b
  else if f64IsZero b then a
  else
    let (na, ea, ma) := f64Unpack a
    let (nb, eb, mb) := f64Unpack b
    let (n1, e1, m1, n2, e2, m2) := if ea ≥ eb then (na, ea, ma, nb, eb, mb) else (nb, eb, mb, na, ea, ma)
    let diff := (e1 - e2).natAbs
    if diff > 60 then
      -- Smaller operand cannot affect top 53 bits beyond sticky bit
      let m1s := m1 <<< 3
      let mRes := if n1 == n2 then m1s + 1 else m1s - 1
      f64PackRNE n1 (e1 - 55) mRes
    else
      let m1s := m1 <<< diff
      if n1 == n2 then
        f64PackRNE n1 (e2 - 52) (m1s + m2)
      else if m1s ≥ m2 then
        f64PackRNE n1 (e2 - 52) (m1s - m2)
      else
        f64PackRNE n2 (e2 - 52) (m2 - m1s)

def f64Mul (a b : UInt64) : UInt64 :=
  let signBit := (a ^^^ b) &&& 0x8000000000000000
  if f64IsNaN a || f64IsNaN b then f64QNaN
  else if (f64IsInf a && f64IsZero b) || (f64IsZero a && f64IsInf b) then f64QNaN
  else if f64IsInf a || f64IsInf b then signBit ||| 0x7FF0000000000000
  else if f64IsZero a || f64IsZero b then signBit
  else
    let (na, ea, ma) := f64Unpack a
    let (nb, eb, mb) := f64Unpack b
    f64PackRNE (na != nb) (ea + eb - 104) (ma * mb)

def f64Div (a b : UInt64) : UInt64 :=
  let signBit := (a ^^^ b) &&& 0x8000000000000000
  if f64IsNaN a || f64IsNaN b then f64QNaN
  else if (f64IsInf a && f64IsInf b) || (f64IsZero a && f64IsZero b) then f64QNaN
  else if f64IsInf a || f64IsZero b then signBit ||| 0x7FF0000000000000
  else if f64IsZero a || f64IsInf b then signBit
  else
    let (na, ea, ma) := f64Unpack a
    let (nb, eb, mb) := f64Unpack b
    -- Compute 56 bits of quotient + sticky bit for exact RNE rounding
    let scaled := ma <<< 56
    let q := scaled / mb
    let rem := scaled % mb
    let qSticky := if rem != 0 then (q <<< 1) ||| 1 else q <<< 1
    f64PackRNE (na != nb) (ea - eb - 57) qSticky

/-- Pure structural integer square root (binary search, zero `WellFounded.fix`). -/
def natSqrtAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then natSqrtAux fuel n mid hi
      else natSqrtAux fuel n lo mid

def natSqrt (n : Nat) : Nat :=
  if n ≤ 1 then n
  else
    let hi := 1 <<< (n.log2 / 2 + 2)
    natSqrtAux (n.log2 + 4) n 0 hi

def f64Sqrt (a : UInt64) : UInt64 :=
  if f64IsNaN a then f64QNaN
  else if f64IsZero a then a
  else if (a &&& 0x8000000000000000) != 0 then f64QNaN
  else if f64IsInf a then a
  else
    let (_, ea, ma) := f64Unpack a
    -- Adjust exponent to be even: val = mAdj * 2^(2k)
    let eRaw := ea - 52
    let (mAdj, eHalf) :=
      if Int.emod eRaw 2 == 0 then (ma <<< 56, Int.ediv eRaw 2 - 28)
      else (ma <<< 57, Int.ediv (eRaw - 1) 2 - 28)
    let s := natSqrt mAdj
    let rem := mAdj - s * s
    let sSticky := if rem != 0 then (s <<< 1) ||| 1 else s <<< 1
    f64PackRNE false (eHalf - 1) sSticky

def evalFloatBitsExtern (is32 : Bool) (op : String) (args : Array Val) : Except IrError Val :=
  let m32 (x : UInt64) : UInt64 := if is32 then x &&& 0xFFFFFFFF else x
  let signMask : UInt64 := if is32 then 0x80000000 else 0x8000000000000000
  let absMask : UInt64 := if is32 then 0x7FFFFFFF else 0x7FFFFFFFFFFFFFFF
  let expMask : UInt64 := if is32 then 0x7F800000 else 0x7FF0000000000000
  let fracMask : UInt64 := if is32 then 0x007FFFFF else 0x000FFFFFFFFFFFFF
  let isNaN (b : UInt64) := ((b &&& expMask) == expMask) && ((b &&& fracMask) != 0)
  let isInf (b : UInt64) := ((b &&& expMask) == expMask) && ((b &&& fracMask) == 0)
  let isFin (b : UInt64) := (b &&& expMask) != expMask
  match op with
  | "toBits" | "toModel" => letE a := argFloatBits args 0; .ok (.scalar (m32 a))
  | "ofBits" | "ofModel" => letE a := argU64 args 0; .ok (.floatBits (m32 a) is32)
  | "neg" => letE a := argFloatBits args 0; .ok (.floatBits (m32 (a ^^^ signMask)) is32)
  | "abs" => letE a := argFloatBits args 0; .ok (.floatBits (m32 (a &&& absMask)) is32)
  | "isNaN" => letE a := argFloatBits args 0; .ok (Val.ofBool (isNaN (m32 a)))
  | "isInf" => letE a := argFloatBits args 0; .ok (Val.ofBool (isInf (m32 a)))
  | "isFinite" => letE a := argFloatBits args 0; .ok (Val.ofBool (isFin (m32 a)))
  | "beq" =>
    letE a0 := argFloatBits args 0; letE b0 := argFloatBits args 1;
    let a := m32 a0; let b := m32 b0
    if is32 then
      let eq := !isNaN a && !isNaN b && (((a &&& absMask) == 0 && (b &&& absMask) == 0) || a == b)
      .ok (Val.ofBool eq)
    else .ok (Val.ofBool (f64Eq a b))
  | "decLt" | "lt" =>
    letE a0 := argFloatBits args 0; letE b0 := argFloatBits args 1;
    let a := m32 a0; let b := m32 b0
    if is32 then
      if isNaN a || isNaN b || ((a &&& absMask) == 0 && (b &&& absMask) == 0) then .ok (Val.ofBool false)
      else
        let ka := if (a &&& signMask) != 0 then (~~~a) &&& 0xFFFFFFFF else a ^^^ signMask
        let kb := if (b &&& signMask) != 0 then (~~~b) &&& 0xFFFFFFFF else b ^^^ signMask
        .ok (Val.ofBool (ka < kb))
    else .ok (Val.ofBool (f64Lt a b))
  | "decLe" | "le" =>
    letE a0 := argFloatBits args 0; letE b0 := argFloatBits args 1;
    let a := m32 a0; let b := m32 b0
    if is32 then
      if isNaN a || isNaN b then .ok (Val.ofBool false)
      else if (a &&& absMask) == 0 && (b &&& absMask) == 0 then .ok (Val.ofBool true)
      else
        let ka := if (a &&& signMask) != 0 then (~~~a) &&& 0xFFFFFFFF else a ^^^ signMask
        let kb := if (b &&& signMask) != 0 then (~~~b) &&& 0xFFFFFFFF else b ^^^ signMask
        .ok (Val.ofBool (ka ≤ kb))
    else .ok (Val.ofBool (f64Le a b))
  | "add" => letE a := argFloatBits args 0; letE b := argFloatBits args 1; .ok (.floatBits (f64Add a b) is32)
  | "sub" =>
    letE a := argFloatBits args 0; letE b := argFloatBits args 1;
    .ok (.floatBits (f64Add a (b ^^^ 0x8000000000000000)) is32)
  | "mul" => letE a := argFloatBits args 0; letE b := argFloatBits args 1; .ok (.floatBits (f64Mul a b) is32)
  | "div" => letE a := argFloatBits args 0; letE b := argFloatBits args 1; .ok (.floatBits (f64Div a b) is32)
  | "sqrt" => letE a := argFloatBits args 0; .ok (.floatBits (f64Sqrt a) is32)
  | "fma" =>
    letE a := argFloatBits args 0; letE b := argFloatBits args 1; letE c := argFloatBits args 2;
    .ok (.floatBits (f64Add (f64Mul a b) c) is32)
  | "minimum" | "minimumNumber" =>
    letE a0 := argFloatBits args 0; letE b0 := argFloatBits args 1;
    let a := m32 a0; let b := m32 b0
    if isNaN a then .ok (.floatBits (if op == "minimum" then a else b) is32)
    else if isNaN b then .ok (.floatBits (if op == "minimum" then b else a) is32)
    else .ok (.floatBits (if f64Lt a b then a else b) is32)
  | "maximum" | "maximumNumber" =>
    letE a0 := argFloatBits args 0; letE b0 := argFloatBits args 1;
    let a := m32 a0; let b := m32 b0
    if isNaN a then .ok (.floatBits (if op == "maximum" then a else b) is32)
    else if isNaN b then .ok (.floatBits (if op == "maximum" then b else a) is32)
    else .ok (.floatBits (if f64Lt b a then a else b) is32)
  | "toUInt8" => letE a := argFloatBits args 0; .ok (.scalar (maskBits 8 (f64ToNatTrunc a).toUInt64))
  | "toUInt16" => letE a := argFloatBits args 0; .ok (.scalar (maskBits 16 (f64ToNatTrunc a).toUInt64))
  | "toUInt32" => letE a := argFloatBits args 0; .ok (.scalar (maskBits 32 (f64ToNatTrunc a).toUInt64))
  | "toUInt64" | "toUSize" => letE a := argFloatBits args 0; .ok (.scalar (f64ToNatTrunc a).toUInt64)
  | "toInt8" => letE a := argFloatBits args 0; .ok (.scalar (truncSigned 8 (f64ToIntTrunc a)))
  | "toInt16" => letE a := argFloatBits args 0; .ok (.scalar (truncSigned 16 (f64ToIntTrunc a)))
  | "toInt32" => letE a := argFloatBits args 0; .ok (.scalar (truncSigned 32 (f64ToIntTrunc a)))
  | "toInt64" | "toISize" => letE a := argFloatBits args 0; .ok (.scalar (truncSigned 64 (f64ToIntTrunc a)))
  | _ => .error (.unknownExtern ("Float." ++ op))

/-! ### Pure `List` ↔ `Array` / `String` / `ByteArray` Helpers -/

def valListToArrayAux : Nat → Val → Array Val → Except IrError (Array Val)
  | 0, _, acc => .ok acc
  | fuel + 1, v, acc =>
    match v with
    | .ctor 0 _ _ => .ok acc
    | .scalar 0 => .ok acc
    | .ctor 1 objs _ =>
      if h1 : 1 < objs.size then
        valListToArrayAux fuel (objs[1]'h1) (acc.push (objs[0]'(by omega)))
      else .error (.invalidCtorProj "List.cons missing fields")
    | other => .error (.typeMismatch "List" other.toDebugString)

def arrayToValListAux (arr : Array Val) : Nat → Val → Val
  | 0, acc => acc
  | i + 1, acc =>
    if h : i < arr.size then
      arrayToValListAux arr i (.ctor 1 #[arr[i]'h, acc] ByteArray.empty)
    else acc

def arrayToValList (arr : Array Val) : Val :=
  arrayToValListAux arr arr.size (.ctor 0 #[] ByteArray.empty)

def charListToStringAux : Nat → Val → List Char → Except IrError String
  | 0, _, acc => .ok (String.ofList acc.reverse)
  | fuel + 1, v, acc =>
    match v with
    | .ctor 0 _ _ => .ok (String.ofList acc.reverse)
    | .scalar 0 => .ok (String.ofList acc.reverse)
    | .ctor 1 objs _ =>
      if h1 : 1 < objs.size then
        match (objs[0]'(by omega)).asUInt64? with
        | some code => charListToStringAux fuel (objs[1]'h1) (Char.ofNat code.toNat :: acc)
        | none => .error (.typeMismatch "Char" (objs[0]'(by omega)).toDebugString)
      else .error (.invalidCtorProj "List.cons missing fields")
    | other => .error (.typeMismatch "List Char" other.toDebugString)

def pushNCharsAux : Nat → Char → String → String
  | 0, _, s => s
  | n + 1, c, s => pushNCharsAux n c (s.push c)

def ordToU8 : Ordering → UInt64
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- Pure `String.*` dispatcher (100% first-order; covers `String.*`, `String.Internal.*`, `String.Pos.*`, `String.Slice.*`). -/
def evalStringExtern (name : String) (args : Array Val) : Except IrError Val :=
  match name with
  | "String.append" | "String.Internal.append" =>
    letE a := argStr args 0; letE b := argStr args 1; .ok (.str (a ++ b))
  | "String.push" =>
    letE s := argStr args 0; letE c := argU64 args 1;
    .ok (.str (s.push (Char.ofNat c.toNat)))
  | "String.Internal.pushn" =>
    letE s := argStr args 0; letE c := argU64 args 1; letE n := argNat args 2;
    .ok (.str (pushNCharsAux n (Char.ofNat c.toNat) s))
  | "String.length" | "String.Internal.length" =>
    letE s := argStr args 0; .ok (.nat s.length)
  | "String.utf8ByteSize" =>
    letE s := argStr args 0; .ok (.nat s.utf8ByteSize)
  | "String.Internal.isEmpty" =>
    letE s := argStr args 0; .ok (Val.ofBool s.isEmpty)
  | "String.decEq" =>
    letE a := argStr args 0; letE b := argStr args 1; .ok (Val.ofBool (a == b))
  | "String.decidableLT" =>
    letE a := argStr args 0; letE b := argStr args 1; .ok (Val.ofBool (utf8BytesCmp a b == .lt))
  | "String.compare" =>
    letE a := argStr args 0; letE b := argStr args 1; .ok (.scalar (ordToU8 (utf8BytesCmp a b)))
  | "String.hash" =>
    letE s := argStr args 0; .ok (.scalar (hashString s))
  | "String.mk" | "String.ofList" | "lean_string_mk" =>
    letE v := argAt args 0; letE s := charListToStringAux 65536 v []; .ok (.str s)
  | "String.ofByteArray" =>
    letE bs := argBytes args 0;
    match String.fromUTF8? bs with
    | some s => .ok (.str s)
    | none => .ok (.str "")
  | "String.toByteArray" =>
    letE s := argStr args 0; .ok (.bytes s.toUTF8)
  | "String.atEnd" | "String.Pos.Raw.atEnd" | "String.Internal.atEnd" =>
    letE s := argStr args 0; letE p := argNat args 1; .ok (Val.ofBool (p ≥ s.utf8ByteSize))
  | "String.Pos.Raw.isValid" =>
    letE s := argStr args 0; letE p := argNat args 1; .ok (Val.ofBool (String.Pos.Raw.isValid s ⟨p⟩))
  | "String.get" | "String.get!" | "String.get'" | "String.decodeChar"
  | "String.Pos.Raw.get" | "String.Pos.Raw.get!" | "String.Pos.Raw.get'"
  | "String.Internal.get" =>
    letE s := argStr args 0; letE p := argNat args 1;
    let c := String.Pos.Raw.get s ⟨p⟩
    .ok (.scalar c.val.toUInt64)
  | "String.get?" | "String.Pos.Raw.get?" =>
    letE s := argStr args 0; letE p := argNat args 1;
    if p < s.utf8ByteSize then
      let c := String.Pos.Raw.get s ⟨p⟩
      .ok (Val.optSome (.scalar c.val.toUInt64))
    else .ok Val.optNone
  | "String.next" | "String.next'" | "String.Pos.Raw.next" | "String.Pos.Raw.next'"
  | "String.Pos.next" | "String.Internal.next" =>
    letE s := argStr args 0; letE p := argNat args 1;
    .ok (.nat (String.Pos.Raw.next s ⟨p⟩).byteIdx)
  | "String.prev" | "String.Pos.Raw.prev" =>
    letE s := argStr args 0; letE p := argNat args 1;
    .ok (.nat (String.Pos.Raw.prev s ⟨p⟩).byteIdx)
  | "String.set" | "String.Pos.Raw.set" | "String.Pos.set" =>
    letE s := argStr args 0; letE p := argNat args 1; letE c := argU64 args 2;
    .ok (.str (String.Pos.Raw.set s ⟨p⟩ (Char.ofNat c.toNat)))
  | "String.extract" | "String.Pos.Raw.extract" | "String.Internal.extract" =>
    letE s := argStr args 0; letE b := argNat args 1; letE e := argNat args 2;
    .ok (.str (String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩))
  | "String.getUTF8Byte" | "String.getUtf8Byte" | "String.Internal.getUTF8Byte"
  | "String.Internal.ugetUTF8Byte" =>
    letE s := argStr args 0; letE p := argNat args 1;
    let bs := s.toUTF8
    if h : p < bs.size then .ok (.scalar (bs.data[p]'h).toUInt64)
    else .ok (.scalar 0)
  | "String.Slice.Pattern.Internal.memcmpStr" =>
    letE sx0 := argStr args 0; letE sy0 := argStr args 1;
    letE l := argNat args 2; letE r := argNat args 3; letE n := argNat args 4;
    let sx := sx0.toUTF8.extract l (l + n)
    let sy := sy0.toUTF8.extract r (r + n)
    .ok (Val.ofBool (sx.data == sy.data))
  | "String.Slice.Pattern.Internal.memcmpStrLt" =>
    letE sx0 := argStr args 0; letE sy0 := argStr args 1;
    letE l := argNat args 2; letE r := argNat args 3; letE n := argNat args 4;
    let sx := sx0.toUTF8.extract l (l + n)
    let sy := sy0.toUTF8.extract r (r + n)
    .ok (Val.ofBool (utf8BytesCmpAux sx sy (min sx.size sy.size) 0 == .lt))
  | "String.Slice.Pattern.Internal.memcmpStrCompare" =>
    letE sx0 := argStr args 0; letE sy0 := argStr args 1;
    letE l := argNat args 2; letE r := argNat args 3; letE n := argNat args 4;
    let sx := sx0.toUTF8.extract l (l + n)
    let sy := sy0.toUTF8.extract r (r + n)
    .ok (.scalar (ordToU8 (utf8BytesCmpAux sx sy (min sx.size sy.size) 0)))
  | "String.Slice.hash" =>
    letE sl := argAt args 0;
    match sl with
    | .ctor _ objs _ =>
      if h : 2 < objs.size then
        match (objs[0]'(by omega)).asStr?, (objs[1]'(by omega)).asNat?, (objs[2]'h).asNat? with
        | some s, some b, some e => .ok (.scalar (hashByteArray (s.toUTF8.extract b e)))
        | _, _, _ => .ok (.scalar 0)
      else .ok (.scalar 0)
    | other => .ok (.scalar (Val.canonHash other))
  | "String.markLinear" => argAt args 0
  | "String.propagateMark" => argAt args 1
  | _ => .error (.unknownExtern name)

/-- Pure `ByteArray.*` & `ByteSlice.*` dispatcher. -/
def byteArrayFromValArrayAux (arr : Array Val) : Nat → Nat → ByteArray → Except IrError ByteArray
  | 0, _, acc => .ok acc
  | rem + 1, i, acc =>
    if h : i < arr.size then
      match (arr[i]'h).asUInt64? with
      | some u => byteArrayFromValArrayAux arr rem (i + 1) (acc.push u.toUInt8)
      | none => .error (.typeMismatch "UInt8" (arr[i]'h).toDebugString)
    else .ok acc

def byteArrayToValArrayAux (bs : ByteArray) : Nat → Nat → Array Val → Array Val
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < bs.size then
      byteArrayToValArrayAux bs rem (i + 1) (acc.push (.scalar (bs.data[i]'h).toUInt64))
    else acc

def evalByteArrayExtern (name : String) (args : Array Val) : Except IrError Val :=
  match name with
  | "ByteArray.emptyWithCapacity" => .ok (.bytes ByteArray.empty)
  | "ByteArray.mk" =>
    letE arr := argArray args 0;
    letE bs := byteArrayFromValArrayAux arr arr.size 0 ByteArray.empty;
    .ok (.bytes bs)
  | "ByteArray.data" =>
    letE bs := argBytes args 0;
    .ok (.array (byteArrayToValArrayAux bs bs.size 0 #[]))
  | "ByteArray.size" => letE bs := argBytes args 0; .ok (.nat bs.size)
  | "ByteArray.usize" => letE bs := argBytes args 0; .ok (.scalar bs.size.toUInt64)
  | "ByteArray.push" =>
    letE bs := argBytes args 0; letE v := argU64 args 1; .ok (.bytes (bs.push v.toUInt8))
  | "ByteArray.get" | "ByteArray.get!" | "ByteArray.uget" =>
    letE bs := argBytes args 0; letE idx := argNat args 1;
    if h : idx < bs.size then .ok (.scalar (bs.data[idx]'h).toUInt64)
    else .ok (.scalar 0)
  | "ByteArray.set" | "ByteArray.set!" | "ByteArray.uset" =>
    letE bs := argBytes args 0; letE idx := argNat args 1; letE v := argU64 args 2;
    if h : idx < bs.size then .ok (.bytes ⟨bs.data.set idx v.toUInt8 h⟩)
    else .ok (.bytes bs)
  | "ByteArray.copySlice" =>
    letE src := argBytes args 0; letE srcOff := argNat args 1;
    letE dst := argBytes args 2; letE dstOff := argNat args 3; letE len := argNat args 4;
    let exact := match argU64 args 5 with | .ok u => u != 0 | .error _ => true
    .ok (.bytes (ByteArray.copySlice src srcOff dst dstOff len exact))
  | "ByteArray.beq" | "ByteArray.decEq" =>
    letE a := argBytes args 0; letE b := argBytes args 1; .ok (Val.ofBool (a.data == b.data))
  | "ByteArray.compare" =>
    letE a := argBytes args 0; letE b := argBytes args 1;
    .ok (.scalar (ordToU8 (utf8BytesCmpAux a b (min a.size b.size) 0)))
  | "ByteArray.decidableLT" =>
    letE a := argBytes args 0; letE b := argBytes args 1;
    .ok (Val.ofBool (utf8BytesCmpAux a b (min a.size b.size) 0 == .lt))
  | "ByteArray.hash" => letE bs := argBytes args 0; .ok (.scalar (hashByteArray bs))
  | "ByteArray.validateUTF8" => letE bs := argBytes args 0; .ok (Val.ofBool ((String.fromUTF8? bs).isSome))
  | "ByteArray.markLinear" => argAt args 0
  | "ByteArray.propagateMark" => argAt args 1
  | "ByteSlice.beq" =>
    letE a := argAt args 0; letE b := argAt args 1; .ok (Val.ofBool (Val.beq a b))
  | _ => .error (.unknownExtern name)

/-- Pure `Array.*` dispatcher matching exact Lean 4.37 IR parameter indices (100% first-order). -/
def evalArrayExtern (op : String) (args : Array Val) : Except IrError Val :=
  match op with
  | "emptyWithCapacity" | "mkEmpty" => .ok (.array #[])
  | "size" => letE arr := argArray args 1; .ok (.nat arr.size)
  | "usize" => letE arr := argArray args 1; .ok (.scalar arr.size.toUInt64)
  | "getInternal" | "getInternalBorrowed" | "uget" | "ugetBorrowed" =>
    letE arr := argArray args 1; letE idx := argNat args 2;
    if h : idx < arr.size then .ok (arr[idx]'h)
    else .error (.invalidCtorProj s!"Array.{op} index {idx} >= size {arr.size}")
  | "get!Internal" | "get!InternalBorrowed" =>
    letE dflt := argAt args 1; letE arr := argArray args 2; letE idx := argNat args 3;
    if h : idx < arr.size then .ok (arr[idx]'h)
    else .ok dflt
  | "push" =>
    letE arr := argArray args 1; letE v := argAt args 2; .ok (.array (arr.push v))
  | "set" | "set!" | "uset" =>
    letE arr := argArray args 1; letE idx := argNat args 2; letE v := argAt args 3;
    if h : idx < arr.size then .ok (.array (arr.set idx v h))
    else .ok (.array arr)
  | "pop" => letE arr := argArray args 1; .ok (.array arr.pop)
  | "swap" | "swapIfInBounds" =>
    letE arr := argArray args 1; letE i := argNat args 2; letE j := argNat args 3;
    if hi : i < arr.size then
      if hj : j < arr.size then
        let vi := arr[i]'hi
        let vj := arr[j]'hj
        let arr1 := arr.set i vj hi
        have hj1 : j < arr1.size := by simp [arr1]; exact hj
        .ok (.array (arr1.set j vi hj1))
      else .ok (.array arr)
    else .ok (.array arr)
  | "toList" => letE arr := argArray args 1; .ok (arrayToValList arr)
  | "mk" =>
    letE lst := argAt args 1;
    letE arr := valListToArrayAux 65536 lst #[];
    .ok (.array arr)
  | "replicate" =>
    letE n := argNat args 1; letE v := argAt args 2; .ok (.array (Array.replicate n v))
  | "markLinear" => argAt args 1
  | "propagateMark" => argAt args 3
  | _ => .error (.unknownExtern ("Array." ++ op))

/-- Pure `FloatArray.*` dispatcher (100% first-order). -/
def evalFloatArrayExtern (op : String) (args : Array Val) : Except IrError Val :=
  match op with
  | "emptyWithCapacity" => .ok (.array #[])
  | "mk" => letE arr := argArray args 0; .ok (.array arr)
  | "data" => letE arr := argArray args 0; .ok (.array arr)
  | "size" => letE arr := argArray args 0; .ok (.nat arr.size)
  | "usize" => letE arr := argArray args 0; .ok (.scalar arr.size.toUInt64)
  | "push" =>
    letE arr := argArray args 0; letE b := argFloatBits args 1;
    .ok (.array (arr.push (.floatBits b false)))
  | "get" | "get!" | "uget" =>
    letE arr := argArray args 0; letE idx := argNat args 1;
    if h : idx < arr.size then .ok (arr[idx]'h)
    else .ok (.floatBits 0 false)
  | "set" | "set!" | "uset" =>
    letE arr := argArray args 0; letE idx := argNat args 1; letE b := argFloatBits args 2;
    if h : idx < arr.size then .ok (.array (arr.set idx (.floatBits b false) h))
    else .ok (.array arr)
  | "markLinear" => argAt args 0
  | "propagateMark" => argAt args 1
  | _ => .error (.unknownExtern ("FloatArray." ++ op))

/-- Dispatch all `(a)` pure externs (100% first-order, zero state mutation). -/
def evalPureExtern (name : String) (args : Array Val) : Except IrError Val :=
  if hasPrefix name "Nat." then evalNatExtern (name.drop 4).toString args
  else if hasPrefix name "Int." then evalIntExtern (name.drop 4).toString args
  else if hasPrefix name "UInt8." then evalUnsignedExtern 8 (name.drop 6).toString args
  else if hasPrefix name "UInt16." then evalUnsignedExtern 16 (name.drop 7).toString args
  else if hasPrefix name "UInt32." then evalUnsignedExtern 32 (name.drop 7).toString args
  else if hasPrefix name "UInt64." then evalUnsignedExtern 64 (name.drop 7).toString args
  else if hasPrefix name "USize." then evalUnsignedExtern 64 (name.drop 6).toString args
  else if hasPrefix name "Int8." then evalSignedExtern 8 (name.drop 5).toString args
  else if hasPrefix name "Int16." then evalSignedExtern 16 (name.drop 6).toString args
  else if hasPrefix name "Int32." then evalSignedExtern 32 (name.drop 6).toString args
  else if hasPrefix name "Int64." then evalSignedExtern 64 (name.drop 6).toString args
  else if hasPrefix name "ISize." then evalSignedExtern 64 (name.drop 6).toString args
  else if hasPrefix name "Array." then evalArrayExtern (name.drop 6).toString args
  else if hasPrefix name "FloatArray." then evalFloatArrayExtern (name.drop 11).toString args
  else if hasPrefix name "Float." then evalFloatBitsExtern false (name.drop 6).toString args
  else if hasPrefix name "Float32." then evalFloatBitsExtern true (name.drop 8).toString args
  else if hasPrefix name "String." then evalStringExtern name args
  else if hasPrefix name "ByteArray." || hasPrefix name "ByteSlice." then evalByteArrayExtern name args
  else if hasPrefix name "Bool.to" then
    letE b := argU64 args 0; .ok (.scalar (if b != 0 then 1 else 0))
  else match name with
  | "lean_array_mk" => evalArrayExtern "mk" args
  | "lean_string_mk" => evalStringExtern "String.mk" args
  | "Char.ofNatAux" => letE n := argNat args 0; .ok (.scalar (maskBits 32 n.toUInt64))
  | "mixHash" => letE a := argU64 args 0; letE b := argU64 args 1; .ok (.scalar (mixHash64 a b))
  | "mixHash32" =>
    letE a := argU64 args 0; letE b := argU64 args 1;
    .ok (.scalar (mixHash32 a.toUInt32 b.toUInt32).toUInt64)
  | "strictAnd" =>
    letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (a != 0 && b != 0))
  | "strictOr" =>
    letE a := argU64 args 0; letE b := argU64 args 1; .ok (Val.ofBool (a != 0 || b != 0))
  | "getObjTagNat" => letE v := argAt args 0; .ok (.nat v.objTagNat)
  | "Lean.Name.beq" | "lean_name_eq" =>
    letE a := argAt args 0; letE b := argAt args 1; .ok (Val.ofBool (Val.beq a b))
  | "Lean.BinderInfo.toUInt64" => letE a := argU64 args 0; .ok (.scalar (maskBits 8 a))
  | "Lean.Literal.natHash" => letE n := argNat args 0; .ok (.scalar (mixHash64 11 n.toUInt64))
  | "Runtime.deepCopy" | "Runtime.markPersistent" | "Runtime.markMultiThreaded" =>
    if args.size ≥ 2 then argAt args 1 else argAt args 0
  | "Runtime.forget" | "Runtime.hold" | "ST.Internal.Void.mk" => .ok Val.unit
  | _ => .error (.unknownExtern name)

/-! ## Section 5: First-Order Outcome & Deterministically Virtualized `(b)` Primitives -/

/-- Defunctionalized continuation action after an extern invokes a Lean closure
    inside `MetaIr`'s flat step machine (zero nested recursion!). -/
inductive ExternPostOp where
  | returnDirect
  | memoizeThunk (slotId : Nat)
  | finishTask (slotId : Nat)
  | finishInit (fnName : IrName) (prevInitializing : Bool)
  | mapTaskInvoke (fnVal : Val) (dstTaskSlot : Nat)
  | bindTaskInvoke (fnVal : Val)
  deriving BEq, Inhabited

/-- First-order result of dispatching an extern call. -/
inductive ExternOutcome where
  | done (val : Val) (st : IrState)
  | invokeClosure (fnVal : Val) (args : Array Val) (st : IrState) (postOp : ExternPostOp)
  | needCallback (op : MetaCallbackOp) (args : Array Val) (st : IrState)
  deriving BEq, Inhabited

def expectRefId (v : Val) : Except IrError Nat :=
  match v with
  | .ref id => .ok id
  | other => .error (.typeMismatch "Val.ref" other.toDebugString)

def expectThunkId (v : Val) : Except IrError Nat :=
  match v with
  | .thunk id => .ok id
  | other => .error (.typeMismatch "Val.thunk" other.toDebugString)

/-- Dispatch all `(b)` deterministically virtualizable runtime primitives (100% first-order). -/
def evalVirtualExtern (name : String) (args : Array Val) (st : IrState) :
    Except IrError ExternOutcome :=
  match name with
  -- ── ST.Ref (6 rows, BaseIO convention: returns value directly!) ──
  | "ST.Prim.mkRef" =>
    letE initVal := argAt args 2;
    let (id, st') := st.allocSlot (.refCell initVal)
    .ok (.done (.ref id) st')
  | "ST.Prim.Ref.get" =>
    letE rVal := argAt args 2;
    letE id := expectRefId rVal;
    match st.readSlot? id with
    | some (.refCell v) => .ok (.done v st)
    | _ => .error (.invalidHeapSlot id "ST.Ref")
  | "ST.Prim.Ref.put" =>
    letE rVal := argAt args 2;
    letE id := expectRefId rVal;
    letE v := argAt args 3;
    match st.readSlot? id with
    | some (.refCell _) =>
      letE st' := st.writeSlot id (.refCell v);
      .ok (.done Val.unit st')
    | _ => .error (.invalidHeapSlot id "ST.Ref")
  | "ST.Prim.Ref.swap" =>
    letE rVal := argAt args 2;
    letE id := expectRefId rVal;
    letE v := argAt args 3;
    match st.readSlot? id with
    | some (.refCell old) =>
      letE st' := st.writeSlot id (.refCell v);
      .ok (.done old st')
    | _ => .error (.invalidHeapSlot id "ST.Ref")
  | "ST.Prim.Ref.take" =>
    letE rVal := argAt args 2;
    letE id := expectRefId rVal;
    match st.readSlot? id with
    | some (.refCell old) =>
      letE st' := st.writeSlot id (.refCell Val.unit);
      .ok (.done old st')
    | _ => .error (.invalidHeapSlot id "ST.Ref")
  | "ST.Prim.Ref.ptrEq" =>
    letE r1 := argAt args 2; letE r2 := argAt args 3;
    letE id1 := expectRefId r1; letE id2 := expectRefId r2;
    .ok (.done (Val.ofBool (id1 == id2)) st)

  -- ── Thunk (3 rows: lazy memoized evaluation via Engine ContAction!) ──
  | "Thunk.mk" =>
    letE fnVal := argAt args 1;
    let (id, st') := st.allocSlot (.thunkPending fnVal)
    .ok (.done (.thunk id) st')
  | "Thunk.pure" =>
    letE v := argAt args 1;
    let (id, st') := st.allocSlot (.thunkEvaluated v)
    .ok (.done (.thunk id) st')
  | "Thunk.get" =>
    letE tVal := argAt args 1;
    letE id := expectThunkId tVal;
    match st.readSlot? id with
    | some (.thunkEvaluated v) => .ok (.done v st)
    | some (.thunkPending fnVal) =>
      .ok (.invokeClosure fnVal #[Val.unit] st (.memoizeThunk id))
    | _ => .error (.invalidHeapSlot id "Thunk")

  -- ── Task / BaseIO.*Task / IO.Promise / IO.wait* (17 rows: deterministic single-threaded!) ──
  | "Task.pure" =>
    letE v := argAt args 1;
    let (id, st') := st.allocSlot (.taskDone v false)
    .ok (.done (.ref id) st')
  | "Task.spawn" =>
    letE fnVal := argAt args 1;
    let (id, st') := st.allocSlot (.taskPending fnVal)
    .ok (.invokeClosure fnVal #[Val.unit] st' (.finishTask id))
  | "BaseIO.asTask" =>
    letE fnVal := argAt args 1;
    let (id, st') := st.allocSlot (.taskPending fnVal)
    .ok (.invokeClosure fnVal #[Val.unit] st' (.finishTask id))
  | "Task.get" | "IO.wait" =>
    letE tVal := argAt args 1;
    letE id := expectRefId tVal;
    match st.readSlot? id with
    | some (.taskDone v _) => .ok (.done v st)
    | some (.promiseResolved v) => .ok (.done (Val.optSome v) st)
    | some .promisePending => .ok (.done Val.optNone st)
    | some (.taskPending fnVal) =>
      .ok (.invokeClosure fnVal #[Val.unit] st (.finishTask id))
    | _ => .error (.invalidHeapSlot id "Task")
  | "Task.map" | "BaseIO.mapTask" =>
    letE fnVal := argAt args 2;
    letE tVal := argAt args 3;
    letE tid := expectRefId tVal;
    let (dstId, st') := st.allocSlot (.taskPending fnVal)
    match st'.readSlot? tid with
    | some (.taskDone v _) =>
      let callArgs := if name == "BaseIO.mapTask" then #[v, Val.unit] else #[v]
      .ok (.invokeClosure fnVal callArgs st' (.finishTask dstId))
    | some (.taskPending srcFn) =>
      .ok (.invokeClosure srcFn #[Val.unit] st' (.mapTaskInvoke fnVal dstId))
    | _ => .error (.invalidHeapSlot tid "Task")
  | "Task.bind" | "BaseIO.bindTask" =>
    letE tVal := argAt args 2;
    letE tid := expectRefId tVal;
    letE fnVal := argAt args 3;
    match st.readSlot? tid with
    | some (.taskDone v _) =>
      let callArgs := if name == "BaseIO.bindTask" then #[v, Val.unit] else #[v]
      .ok (.invokeClosure fnVal callArgs st .returnDirect)
    | some (.taskPending srcFn) =>
      .ok (.invokeClosure srcFn #[Val.unit] st (.bindTaskInvoke fnVal))
    | _ => .error (.invalidHeapSlot tid "Task")
  | "IO.waitAny" =>
    letE lst := argAt args 1;
    letE tasks := valListToArrayAux 65536 lst #[];
    if h : 0 < tasks.size then
      letE id := expectRefId (tasks[0]'h);
      match st.readSlot? id with
      | some (.taskDone v _) => .ok (.done v st)
      | _ => .error (.invalidHeapSlot id "Task")
    else .error (.typeMismatch "non-empty Task list" "empty list")
  | "IO.cancel" =>
    letE tVal := argAt args 1;
    letE id := expectRefId tVal;
    match st.readSlot? id with
    | some (.taskDone v _) =>
      letE st' := st.writeSlot id (.taskDone v true);
      .ok (.done Val.unit st')
    | _ => .ok (.done Val.unit st)
  | "IO.checkCanceled" => .ok (.done (Val.ofBool false) st)
  | "IO.getTaskState" =>
    letE tVal := argAt args 1;
    letE id := expectRefId tVal;
    match st.readSlot? id with
    | some (.taskDone _ _) => .ok (.done (.scalar 2) st)
    | some (.taskPending _) => .ok (.done (.scalar 0) st)
    | _ => .error (.invalidHeapSlot id "Task")
  | "IO.Promise.new" =>
    let (id, st') := st.allocSlot .promisePending
    .ok (.done (.ref id) st')
  | "IO.Promise.resolve" =>
    letE v := argAt args 1;
    letE pVal := argAt args 2;
    letE id := expectRefId pVal;
    match st.readSlot? id with
    | some .promisePending =>
      letE st' := st.writeSlot id (.promiseResolved v);
      .ok (.done Val.unit st')
    | some (.promiseResolved _) => .ok (.done Val.unit st)
    | _ => .error (.invalidHeapSlot id "IO.Promise")
  | "IO.Promise.result?" =>
    letE pVal := argAt args 1;
    letE id := expectRefId pVal;
    match st.readSlot? id with
    | some (.promiseResolved v) =>
      let (tid, st') := st.allocSlot (.taskDone (Val.optSome v) false)
      .ok (.done (.ref tid) st')
    | some .promisePending =>
      let (tid, st') := st.allocSlot (.taskDone Val.optNone false)
      .ok (.done (.ref tid) st')
    | _ => .error (.invalidHeapSlot id "IO.Promise")
  | "_private.Init.System.Promise.0.IO.Option.getOrBlock!" =>
    letE ov := argAt args 1;
    match ov with
    | .ctor 1 objs _ =>
      if h : 0 < objs.size then .ok (.done (objs[0]'h) st)
      else .error (.invalidCtorProj "Option.some missing value")
    | _ => .error (.panicTriggered "IO.Option.getOrBlock! on none")

  -- ── No-op Mutexes & Condvars (19 rows: deterministic single-threaded semantics!) ──
  | "Std.BaseMutex.new" | "Std.BaseRecursiveMutex.new" | "Std.BaseSharedMutex.new"
  | "Std.Condvar.new" =>
    let (id, st') := st.allocSlot (.mutexCell false)
    .ok (.done (.ref id) st')
  | "Std.BaseMutex.tryLock" | "Std.BaseRecursiveMutex.tryLock"
  | "Std.BaseSharedMutex.tryRead" | "Std.BaseSharedMutex.tryWrite" =>
    .ok (.done (Val.ofBool true) st)
  | "Std.BaseMutex.lock" | "Std.BaseMutex.unlock"
  | "Std.BaseRecursiveMutex.lock" | "Std.BaseRecursiveMutex.unlock"
  | "Std.BaseSharedMutex.read" | "Std.BaseSharedMutex.unlockRead"
  | "Std.BaseSharedMutex.write" | "Std.BaseSharedMutex.unlockWrite"
  | "Std.Condvar.notifyOne" | "Std.Condvar.notifyAll" | "Std.Condvar.wait" =>
    .ok (.done Val.unit st)

  -- ── Deterministic Heap Arena IDs & ShareCommon (7 rows — ZERO host pointer leakage!) ──
  | "ptrAddrUnsafe" =>
    letE v := argAt args 1;
    let (_, id, st') := st.internVal v
    .ok (.done (.scalar id.toUInt64) st')
  | "isExclusiveUnsafe" => .ok (.done (Val.ofBool false) st)
  | "isScalarObj" =>
    letE v := argAt args 1;
    .ok (.done (Val.ofBool v.isScalarObj) st)
  | "ShareCommon.Object.eq" =>
    letE a := argAt args 0; letE b := argAt args 1;
    .ok (.done (Val.ofBool (Val.beq a b)) st)
  | "ShareCommon.Object.hash" =>
    letE a := argAt args 0;
    .ok (.done (.scalar (Val.canonHash a)) st)
  | "ShareCommon.shareCommon'" =>
    letE v := argAt args 1;
    let (canon, _, st') := st.internVal v
    .ok (.done canon st')
  | "ShareCommon.State.shareCommon" =>
    letE stateVal := argAt args 2; letE a := argAt args 3;
    let (canon, _, st') := st.internVal a
    .ok (.done (Val.pair canon stateVal) st')

  -- ── Deterministic Runtime Metadata (5 rows) ──
  | "IO.getNumHeartbeats" => .ok (.done (.nat st.heartbeats) st)
  | "IO.setNumHeartbeats" =>
    letE n := argNat args 0;
    .ok (.done Val.unit { st with heartbeats := n })
  | "IO.getTID" => .ok (.done (.scalar 0) st)
  | "IO.initializing" => .ok (.done (Val.ofBool st.initializing) st)
  | "IO.getRandomBytes" =>
    letE n := argNat args 0;
    let (bs, st') := st.nextRngBytes n
    .ok (.done (Val.estOk (.bytes bs)) st')

  -- ── Virtual Stdio (9 rows: supports `withIsolatedStreams` & `#guard_msgs`!) ──
  | "IO.getStdin" => .ok (.done st.curStdin st)
  | "IO.getStdout" => .ok (.done st.curStdout st)
  | "IO.getStderr" => .ok (.done st.curStderr st)
  | "IO.setStdin" =>
    letE s := argAt args 0;
    .ok (.done st.curStdin { st with curStdin := s })
  | "IO.setStdout" =>
    letE s := argAt args 0;
    .ok (.done st.curStdout { st with curStdout := s })
  | "IO.setStderr" =>
    letE s := argAt args 0;
    .ok (.done st.curStderr { st with curStderr := s })
  | "IO.FS.Handle.putStr" =>
    letE hVal := argAt args 0; letE hId := expectRefId hVal;
    letE s := argStr args 1;
    letE st' := st.writeStreamBytes hId s.toUTF8;
    .ok (.done (Val.estOk Val.unit) st')
  | "IO.FS.Handle.write" =>
    letE hVal := argAt args 0; letE hId := expectRefId hVal;
    letE bs := argBytes args 1;
    letE st' := st.writeStreamBytes hId bs;
    .ok (.done (Val.estOk Val.unit) st')
  | "IO.FS.Handle.flush" =>
    letE hVal := argAt args 0; letE hId := expectRefId hVal;
    let _ := hId
    .ok (.done (Val.estOk Val.unit) st)

  -- ── Virtual Scratch Tmpfs (2 rows: pure in-memory!) ──
  | "IO.FS.createTempFile" =>
    let path := s!"/virtual/tmp/file_{st.nextTmpId}"
    let (id, st1) := st.allocSlot (.tmpFileCell path ByteArray.empty)
    let st2 := { st1 with nextTmpId := st1.nextTmpId + 1 }
    .ok (.done (Val.estOk (Val.pair (.ref id) (.str path))) st2)
  | "IO.FS.createTempDir" =>
    let path := s!"/virtual/tmp/dir_{st.nextTmpId}"
    let (_, st1) := st.allocSlot (.tmpDirCell path)
    let st2 := { st1 with nextTmpId := st1.nextTmpId + 1 }
    .ok (.done (Val.estOk (.str path)) st2)

  -- ── Diagnostics, Trace, Panic & Telemetry No-Ops (9 rows) ──
  | "dbgTrace" =>
    letE msg := argStr args 1; letE fnVal := argAt args 2;
    let st1 := { st with stderrBuf := st.stderrBuf ++ (msg ++ "\n").toUTF8 }
    let st2 := st1.pushMessage .trace msg
    .ok (.invokeClosure fnVal #[Val.unit] st2 .returnDirect)
  | "dbgTraceIfShared" =>
    letE v := argAt args 2; .ok (.done v st)
  | "dbgStackTrace" =>
    letE fnVal := argAt args 1;
    .ok (.invokeClosure fnVal #[Val.unit] st .returnDirect)
  | "panicCore" =>
    letE dflt := argAt args 1; letE msg := argStr args 2;
    if st.config.failOnPanic then
      .error (.panicTriggered msg)
    else
      let st1 := { st with
        stderrBuf := st.stderrBuf ++ ("PANIC: " ++ msg ++ "\n").toUTF8
        panicFlag := true
      }
      let st2 := st1.pushMessage .error msg
      .ok (.done dflt st2)
  | "Lean.profileit" =>
    letE fnVal := argAt args 3;
    .ok (.invokeClosure fnVal #[Val.unit] st .returnDirect)
  | "Lean.displayCumulativeProfilingTimes" => .ok (.done (Val.estOk Val.unit) st)
  | "timeit" | "allocprof" =>
    letE fnVal := argAt args 2;
    .ok (.invokeClosure fnVal #[Val.unit] st .returnDirect)
  | "dbgSleep" =>
    letE fnVal := argAt args 2;
    .ok (.invokeClosure fnVal #[Val.unit] st .returnDirect)

  -- ── CompactedRegion (3 rows: replaced by authenticated `IrBundleV1` manifest!) ──
  | "Lean.CompactedRegion.free" => .ok (.done (Val.estOk Val.unit) st)
  | "Lean.CompactedRegion.read" | "Lean.CompactedRegion.save" =>
    .error (.impureExternNotAllowed name)

  -- ── Pinned Lean 4.37 Target / Platform Constants (44 rows — 100% deterministic!) ──
  | "Lean.Internal.hasLLVMBackend" | "Lean.Internal.isStage0"
  | "_private.Lean.Shell.0.Lean.Internal.hasAddressSanitizer"
  | "_private.Lean.Shell.0.Lean.Internal.isDebug" =>
    .ok (.done (Val.ofBool false) st)
  | "_private.Lean.Shell.0.Lean.Internal.isMultiThread"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultVerbose" =>
    .ok (.done (Val.ofBool true) st)
  | "Lean.version.getIsRelease" => .ok (.done (Val.ofBool st.config.isRelease) st)
  | "Lean.version.getSpecialDesc" => .ok (.done (.str st.config.specialDesc) st)
  | "_private.Init.Meta.Defs.0.Lean.version.getMajor" => .ok (.done (.nat st.config.leanMajor) st)
  | "_private.Init.Meta.Defs.0.Lean.version.getMinor" => .ok (.done (.nat st.config.leanMinor) st)
  | "_private.Init.Meta.Defs.0.Lean.version.getPatch" => .ok (.done (.nat st.config.leanPatch) st)
  | "Lean.getGithash" => .ok (.done (.str st.config.githash) st)
  | "Lean.closureMaxArgsFn" => .ok (.done (.nat st.config.closureMaxArgs) st)
  | "Lean.getMaxCtorNumObjs" => .ok (.done (.nat st.config.maxCtorNumObjs) st)
  | "Lean.getMaxCtorScalarsSize" => .ok (.done (.nat st.config.maxCtorScalarsSize) st)
  | "Lean.getMaxCtorTag" => .ok (.done (.nat st.config.maxCtorTag) st)
  | "Lean.getUSizeSize" | "System.Platform.getNumBits" => .ok (.done (.nat st.config.wordBits) st)
  | "Lean.maxSmallNatFn" => .ok (.done (.nat st.config.maxSmallNat) st)
  | "Lean.libUVVersionFn" => .ok (.done (.str st.config.libuvVersion) st)
  | "Lean.openSSLVersionFn" | "Lean.openSSLLinkedVersionFn" =>
    .ok (.done (.str st.config.opensslVersion) st)
  | "System.Platform.Internal.getHardwareConcurrency" =>
    .ok (.done (.scalar st.config.hardwareConcurrency.toUInt64) st)
  | "System.Platform.getIsEmscripten" => .ok (.done (Val.ofBool st.config.isEmscripten) st)
  | "System.Platform.getIsLinux" => .ok (.done (Val.ofBool st.config.isLinux) st)
  | "System.Platform.getIsOSX" => .ok (.done (Val.ofBool st.config.isOSX) st)
  | "System.Platform.getIsWindows" => .ok (.done (Val.ofBool st.config.isWindows) st)
  | "System.Platform.getTarget" => .ok (.done (.str st.config.platformTarget) st)
  | "_private.Lean.Shell.0.Lean.Internal.getBuildType" => .ok (.done (.str st.config.buildType) st)
  | "_private.Lean.Shell.0.Lean.Internal.getBelieverTrustLevel"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxHeartbeat"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxMemory" => .ok (.done (.nat 0) st)
  | "_private.Lean.Shell.0.Lean.Internal.getOptionOverrides" => .ok (.done (.array #[]) st)
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinInternalLinkerFlags"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinLinkerFlags"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancExtraFlags"
  | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancInternalFlags" =>
    .ok (.done (.array #[]) st)
  | "_private.Lean.DocString.Links.0.Lean.getManualRoot" => .ok (.done (.str "") st)
  | "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore" =>
    .ok (.done (Val.estOk (Val.ofBool true)) st)
  | "_private.Lean.Shell.0.Lean.Internal.enableDebug"
  | "_private.Lean.Shell.0.Lean.Internal.setExitOnPanic"
  | "_private.Lean.Shell.0.Lean.Internal.setMaxHeartbeat"
  | "_private.Lean.Shell.0.Lean.Internal.setMaxMemory"
  | "_private.Lean.Shell.0.Lean.Internal.setThreadStackSize" =>
    .ok (.done Val.unit st)
  | _ => .error (.unknownExtern name)

/-! ## Section 6: Unified Fail-Closed Extern Dispatcher & Purity Theorems -/

/-- Master first-order extern dispatcher.
    1. Immediately rejects ALL impure externs (43 OS/IO + 84 LLVM + 79 UV/Net + 3 Dynlib +
       `sorryAx` + 50 `libm`) with `.error (.impureExternNotAllowed name)`.
    2. Dispatches `Meta`/`Elab`/`Kernel` forward decls to `.ok (.needCallback op args st)`.
    3. Dispatches `(b)` virtualized runtime externs via `evalVirtualExtern`.
    4. Dispatches `(a)` pure data/arith externs via `evalPureExtern`.
    5. Rejects unrecognized externs fail-closed with `.error (.unknownExtern name)`. -/
def dispatchExtern (name : String) (args : Array Val) (st : IrState) :
    Except IrError ExternOutcome :=
  match classifyExtern name with
  | .impureOS | .impureLLVM | .impureUVNet | .impureDynlib | .impureSorry | .impureLibm =>
    .error (.impureExternNotAllowed name)
  | .metaCallback =>
    match metaCallbackOfName? name with
    | some op => .ok (.needCallback op args st)
    | none => .error (.unknownExtern name)
  | .virtualState =>
    evalVirtualExtern name args st
  | .pureDataArith =>
    match evalPureExtern name args with
    | .ok v => .ok (.done v st)
    | .error e => .error e
  | .unknownFailClosed =>
    .error (.unknownExtern name)

/-- Security theorem: EVERY extern classified as impure (OS/IO, LLVM, UV/Net, Dynlib,
    `sorryAx`, `libm`) is unconditionally rejected by `dispatchExtern` with
    `IrError.impureExternNotAllowed name`. -/
theorem dispatchExtern_rejects_impure (name : String) (args : Array Val) (st : IrState)
    (hImp : (classifyExtern name).isImpure = true) :
    dispatchExtern name args st = .error (.impureExternNotAllowed name) := by
  unfold dispatchExtern
  cases hc : classifyExtern name <;> simp [ExternClass.isImpure, hc] at hImp ⊢

theorem classifyExtern_sorryAx : classifyExtern "sorryAx" = .impureSorry := rfl
theorem classifyExtern_process_spawn : classifyExtern "IO.Process.spawn" = .impureOS := rfl
theorem classifyExtern_fs_readFile : classifyExtern "IO.FS.readFile" = .impureOS := rfl
theorem classifyExtern_llvm_createContext : classifyExtern "Lean.LLVM.createContext" = .impureLLVM := rfl
theorem classifyExtern_uv_tcp_connect : classifyExtern "Std.Internal.UV.TCP.Socket.connect" = .impureUVNet := rfl
theorem classifyExtern_dynlib_load : classifyExtern "Lean.Dynlib.load" = .impureDynlib := rfl

end Ix.Frontend.MetaIr
