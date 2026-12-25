import IxCCAiurNative.ArtifactDecode
import IxCCAiurNative.ExecMir
import IxCCAiurNative.GoldilocksLir
import IxCCAiurNative.RuntimeLir
import IxCCAiurNative.LowerExec
import IxCCAiurNative.ElfEmit
import IxCCAiurNative.DifferentialParity

/-!
# `IxCCAiurNative`: Standalone Native `IxCC`-Compiled `Aiur` `0.6` MVP

Direct `Aiur → AiurExecMir → IxCC.Lir → x86-64 ProverShell ELF64 || E9 09` compiler
with ZERO Rust, ZERO libc, ZERO `Ix.*` imports, and ZERO `IxVM_A*` imports!
-/

set_option autoImplicit false

namespace IxCCAiurNative

/-- Compile a toplevel `Aiur.Modules.Program Nat` (`aiur_modules% "..."`) directly to a
certified standalone static x86-64 `ProverShell` `ELF64 || E9 09` executable. -/
def compileModulesToElf (prog : Aiur.Modules.Program Nat) (entryName : String)
    (io : NativeIOBundle := {}) (execCfg : ExecConfig := {})
    (emitCfg : EmitConfig := {}) : Except String (ExecProgram × IxCC.Lir.Program × EmittedAiurElf) := do
  let checked ← ofModulesProgram prog [entryName]
  compileCheckedToElf checked entryName io execCfg emitCfg

/-- Compile a serialized `.ixa` (`IXAIURP\0` format v2) byte array directly to a
certified standalone static x86-64 `ProverShell` `ELF64 || E9 09` executable. -/
def compileIxaToElf (ixaBytes : ByteArray) (entryName : String)
    (io : NativeIOBundle := {}) (execCfg : ExecConfig := {})
    (emitCfg : EmitConfig := {}) : Except String (ExecProgram × IxCC.Lir.Program × EmittedAiurElf) := do
  let pkg ← decodePackage ixaBytes
  compileCheckedToElf pkg.program entryName io execCfg emitCfg

end IxCCAiurNative
