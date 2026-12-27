-- Off-TCB quarantined Intel SDM XML differential & formal equivalence oracle
-- for IxCC (345 Table/Op.rows + 30 Avx2 + 32 Avx512 + 8 Avx512.Ext + LDMXCSR).
-- ZERO TCB: never imported by Ix, IxCC, IxCCCorrect, IxCCGrounding, or root lakefile.lean.
--
-- Prerequisites before `lake build`:
--   ./tool/get-sdm.sh
--   python3 translate/generate.py
import Lake
open Lake DSL

package «ixcc-sdm»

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
    .one `IxCC.X86.EncodeFields,
    .one `IxCC.X86.EncodeMemory,
    .one `IxCC.X86.Encode,
    .one `IxCC.X86.Decode,
    .one `IxCC.X86.EncodeBytes,
    .one `IxCC.X86.Fp.Syntax,
    .one `IxCC.X86.Fp.Decode,
    .one `IxCC.X86.Fp.Semantics,
    .one `IxCC.X86.ByteEval,
    .one `IxCC.X86.Spec.Syntax,
    .one `IxCC.X86.Spec.Deterministic,
    .one `IxCC.X86.Avx2.Syntax,
    .one `IxCC.X86.Avx2.Semantics,
    .one `IxCC.X86.Avx2.Encode,
    .one `IxCC.X86.Avx2.Decode,
    .one `IxCC.X86.Avx2.Proof,
    .one `IxCC.X86.Avx2.Avx512.Syntax,
    .one `IxCC.X86.Avx2.Avx512.Semantics,
    .one `IxCC.X86.Avx2.Avx512.Encode,
    .one `IxCC.X86.Avx2.Avx512.Decode,
    .one `IxCC.X86.Avx2.Avx512.Proof,
    .one `IxCC.X86.Avx2.Avx512.Ext
  ]

@[default_target]
lean_lib IxCCSdm where
  leanOptions := #[⟨`autoImplicit, false⟩]
  globs := #[.andSubmodules `IxCCSdm]

@[default_target]
lean_exe «ixcc-sdm-diff» where
  root := `IxCCSdm.DiffMain
