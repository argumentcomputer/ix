-- Off-TCB quarantined differential oracle comparing IxCC.X86.Op.rows against
-- the vendored Apache-2.0 x86-model slice (Decode, Encode, Insn semantics).
-- ZERO TCB: never imported by Ix, IxCC, IxCCCorrect, or root lakefile.lean.
import Lake
open Lake DSL

package «x86-model-diff»

lean_lib X86 where
  srcDir := "vendor"
  leanOptions := #[⟨`autoImplicit, false⟩]
  roots := #[`X86]
  globs := #[.submodules `X86]

lean_lib IxCCX86 where
  srcDir := "../../IxCC"
  globs := #[
    .one `IxCC.X86.Types,
    .one `IxCC.X86.Memory,
    .one `IxCC.X86.State,
    .one `IxCC.X86.Basic,
    .one `IxCC.X86.Table.Op,
    .one `IxCC.X86.Table.Rows,
    .one `IxCC.X86.Table.Exec,
    .one `IxCC.X86.Table.Index,
    .one `IxCC.X86.Table.Chain,
    .one `IxCC.X86.Eval,
    .one `IxCC.X86.Encode,
    .one `IxCC.X86.Decode,
    .one `IxCC.X86.EncodeBytes,
    .one `IxCC.X86.ByteEval
  ]

lean_lib Oracle where
  globs := #[.andSubmodules `Oracle]

@[default_target]
lean_exe «x86-model-diff» where
  root := `Oracle.Main
