import IxCC.X86.Table.Rows

/-! Typed Lean reference-model readiness table checked directly against the instruction table
(`IxCC.X86.Op.rows`) at compile time (zero `Lean.Data.Json`, zero runtime file parsing).

Every mnemonic constructor emitted by `IxCC.X86.Op.rows` must either be mapped by a reviewed
Sail/LNSym `coverage` entry or be listed in `tableSummary.unmappedMnemonics` (never both), and
all row counts, control/non-control splits, and mnemonic constructor counts must agree exactly. -/

namespace IxCCTests.X86.ReferenceModelTests

open IxCC.X86

/-- Pinned upstream reference model snapshot metadata. -/
structure ModelPin where
  name : String
  repository : String
  revision : Option String
  sha256 : Option String
  view : String
  deriving BEq, Repr

/-- Typed Sail-x86 + AWS LNSym mapping entry covering one instruction form group. -/
structure CoverageEntry where
  forms : List String
  mnemonics : List String
  opEn : List String
  widths : List String
  rows : Nat
  sailFile : String
  sailFn : String
  lnsymModule : String
  lnsymDef : String
  deriving BEq, Repr

/-- Typed summary of `IxCC.X86.Op.rows` checked against the live table. -/
structure TableSummary where
  totalOpRows : Nat
  standaloneNonControlRows : Nat
  controlRows : Nat
  mnemonicConstructors : Nat
  nonControlMnemonicConstructors : Nat
  mnemonics : List String
  mappedRows : Nat
  unmappedRows : Nat
  unmappedMnemonics : List String
  deriving BEq, Repr

/-- Pinned Sail x86 and AWS LNSym upstream references. -/
def modelPins : List ModelPin := [
  { name := "sail_x86"
    repository := "https://github.com/rems-project/sail-x86-from-acl2"
    revision := some "0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf"
    sha256 := some "3b4df2a26433915a8b8789cd7f4240dda82835a6bad7b8d118535e2557d0c6f6"
    view := "set64bit=1, app_view=1" },
  { name := "aws_lnsym"
    repository := "https://github.com/awslabs/LNSym"
    revision := none
    sha256 := none
    view := "x86_64 user-space application view" }
]

/-- Expected table summary matching `IxCC.X86.Op.rows`. -/
def tableSummary : TableSummary := {
  totalOpRows := 345
  standaloneNonControlRows := 318
  controlRows := 27
  mnemonicConstructors := 76
  nonControlMnemonicConstructors := 72
  mnemonics := [
    "add", "adc", "or", "and", "sub", "sbb", "xor", "cmp", "test",
    "not", "neg", "dec",
    "shl", "shr", "sar", "rol", "ror",
    "bswap", "bsr", "lzcnt", "tzcnt",
    "mov", "movzx", "movsx", "movsxd", "lea", "imul", "mul", "div", "idiv", "cdq", "cqo",
    "setcc", "cmovcc",
    "push", "pop",
    "call", "jmp", "jcc", "ret",
    "movdqu", "movdqa", "pxor", "por", "pand", "paddb", "paddd", "paddq", "psubb", "psubd",
    "pslld", "psrld", "punpckldq", "punpckhdq", "pshufd", "pcmpeqb", "pcmpeqd", "pmovmskb",
    "movd", "movq", "pshufb", "popcnt",
    "aesenc", "aesenclast", "aesdec", "aesdeclast", "aesimc", "aeskeygenassist", "pclmulqdq",
    "rorx", "shlx", "shrx", "sarx", "mulx",
    "adcx", "adox"
  ]
  mappedRows := 288
  unmappedRows := 57
  unmappedMnemonics := [
    "dec", "lzcnt", "tzcnt", "idiv", "cdq", "cqo",
    "movdqu", "movdqa", "pxor", "por", "pand", "paddb", "paddd", "paddq", "psubb", "psubd",
    "pslld", "psrld", "punpckldq", "punpckhdq", "pshufd", "pcmpeqb", "pcmpeqd", "pmovmskb",
    "movd", "movq", "pshufb", "popcnt",
    "aesenc", "aesenclast", "aesdec", "aesdeclast", "aesimc", "aeskeygenassist", "pclmulqdq",
    "rorx", "shlx", "shrx", "sarx", "mulx",
    "adcx", "adox"
  ]
}

/-- Typed reviewed Sail-x86 + LNSym coverage table (288 mapped rows). -/
def coverage : List CoverageEntry := [
  { forms := ["mov-reg", "store", "mov-mr"], mnemonics := ["mov"], opEn := ["MR"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/move.sail", sailFn := "x86_mov_op_en_mr",
    lnsymModule := "X86/Instructions/MOV.lean", lnsymDef := "exec_mov_mr" },
  { forms := ["load8", "load16", "load32", "load64", "mov-rm"], mnemonics := ["mov"], opEn := ["RM"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/move.sail", sailFn := "x86_mov_op_en_rm",
    lnsymModule := "X86/Instructions/MOV.lean", lnsymDef := "exec_mov_rm" },
  { forms := ["mov-imm", "mov-oi"], mnemonics := ["mov"], opEn := ["OI"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/move.sail", sailFn := "x86_mov_op_en_oi",
    lnsymModule := "X86/Instructions/MOV.lean", lnsymDef := "exec_mov_oi" },
  { forms := ["mov-mi"], mnemonics := ["mov"], opEn := ["MI"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/move.sail", sailFn := "x86_mov_op_en_mi",
    lnsymModule := "X86/Instructions/MOV.lean", lnsymDef := "exec_mov_mi" },
  { forms := ["load8", "load16", "movzx"], mnemonics := ["movzx"], opEn := ["RM"],
    widths := ["w32 (src: w8)", "w32 (src: w16)", "w64 (src: w8)", "w64 (src: w16)"], rows := 4,
    sailFile := "model/move.sail", sailFn := "x86_movzx",
    lnsymModule := "X86/Instructions/MOVZX.lean", lnsymDef := "exec_movzx" },
  { forms := ["movsx"], mnemonics := ["movsx"], opEn := ["RM"],
    widths := ["w16 (src: w8)", "w32 (src: w8)", "w64 (src: w8)", "w32 (src: w16)", "w64 (src: w16)"], rows := 5,
    sailFile := "model/move.sail", sailFn := "x86_movsx",
    lnsymModule := "X86/Instructions/MOVSX.lean", lnsymDef := "exec_movsx" },
  { forms := ["movsxd"], mnemonics := ["movsxd"], opEn := ["RM"],
    widths := ["w64 (src: w32)"], rows := 1,
    sailFile := "model/move.sail", sailFn := "x86_movsxd",
    lnsymModule := "X86/Instructions/MOVSX.lean", lnsymDef := "exec_movsxd" },
  { forms := ["lea"], mnemonics := ["lea"], opEn := ["RM"],
    widths := ["w64"], rows := 1,
    sailFile := "model/move.sail", sailFn := "x86_lea",
    lnsymModule := "X86/Instructions/LEA.lean", lnsymDef := "exec_lea" },
  { forms := ["alu-reg", "cmp-reg", "arith-mr"], mnemonics := ["add", "or", "and", "sub", "xor", "cmp"], opEn := ["MR"],
    widths := ["w8", "w16", "w32", "w64"], rows := 24,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_g",
    lnsymModule := "X86/Instructions/Arith.lean", lnsymDef := "exec_alu_mr" },
  { forms := ["alu-rm", "cmp-rm", "arith-rm"], mnemonics := ["add", "or", "and", "sub", "xor", "cmp"], opEn := ["RM"],
    widths := ["w8", "w16", "w32", "w64"], rows := 24,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_g_e",
    lnsymModule := "X86/Instructions/Arith.lean", lnsymDef := "exec_alu_rm" },
  { forms := ["alu-imm", "cmp-imm", "arith-mi", "arith-mi8"], mnemonics := ["add", "or", "and", "sub", "xor", "cmp"], opEn := ["MI", "MI8"],
    widths := ["w8", "w16", "w32", "w64"], rows := 42,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i",
    lnsymModule := "X86/Instructions/Arith.lean", lnsymDef := "exec_alu_mi" },
  { forms := ["not", "not-m"], mnemonics := ["not"], opEn := ["M"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_not",
    lnsymModule := "X86/Instructions/NOT.lean", lnsymDef := "exec_not" },
  { forms := ["neg", "neg-m"], mnemonics := ["neg"], opEn := ["M"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_neg",
    lnsymModule := "X86/Instructions/NEG.lean", lnsymDef := "exec_neg" },
  { forms := ["test-mr"], mnemonics := ["test"], opEn := ["MR"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_g",
    lnsymModule := "X86/Instructions/TEST.lean", lnsymDef := "exec_test_mr" },
  { forms := ["test-mi"], mnemonics := ["test"], opEn := ["MI"],
    widths := ["w8", "w16", "w32", "w64"], rows := 4,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i",
    lnsymModule := "X86/Instructions/TEST.lean", lnsymDef := "exec_test_mi" },
  { forms := ["shl-mi", "shr-mi", "sar-mi", "shl-mc", "shr-mc", "sar-mc"], mnemonics := ["shl", "shr", "sar"], opEn := ["MI", "MC"],
    widths := ["w8", "w16", "w32", "w64"], rows := 24,
    sailFile := "model/rotate_and_shift.sail", sailFn := "x86_sal_sar_shl_shr_rcl_rcr_rol_ror",
    lnsymModule := "X86/Instructions/Shift.lean", lnsymDef := "exec_shl_shr_sar" },
  { forms := ["rol-mi", "ror-mi", "rol-mc", "ror-mc"], mnemonics := ["rol", "ror"], opEn := ["MI", "MC"],
    widths := ["w8", "w16", "w32", "w64"], rows := 16,
    sailFile := "model/rotate_and_shift.sail", sailFn := "x86_sal_sar_shl_shr_rcl_rcr_rol_ror",
    lnsymModule := "X86/Instructions/Rotate.lean", lnsymDef := "exec_rol_ror" },
  { forms := ["bswap", "bswap-o"], mnemonics := ["bswap"], opEn := ["O"],
    widths := ["w32", "w64"], rows := 2,
    sailFile := "model/exchange.sail", sailFn := "x86_bswap",
    lnsymModule := "X86/Instructions/BSWAP.lean", lnsymDef := "exec_bswap" },
  { forms := ["imul", "imul-rm"], mnemonics := ["imul"], opEn := ["RM"],
    widths := ["w16", "w32", "w64"], rows := 3,
    sailFile := "model/multiply.sail", sailFn := "x86_imul_op_en_rm",
    lnsymModule := "X86/Instructions/IMUL.lean", lnsymDef := "exec_imul_rm" },
  { forms := ["imul-rmi8", "imul-rmi"], mnemonics := ["imul"], opEn := ["RMI8", "RMI"],
    widths := ["w16", "w32", "w64"], rows := 6,
    sailFile := "model/multiply.sail", sailFn := "x86_imul_op_en_rmi",
    lnsymModule := "X86/Instructions/IMUL.lean", lnsymDef := "exec_imul_rmi" },
  { forms := ["mul", "mul-m"], mnemonics := ["mul"], opEn := ["M"],
    widths := ["w32", "w64"], rows := 2,
    sailFile := "model/multiply.sail", sailFn := "x86_mul",
    lnsymModule := "X86/Instructions/MUL.lean", lnsymDef := "exec_mul" },
  { forms := ["div", "div-m"], mnemonics := ["div"], opEn := ["M"],
    widths := ["w32", "w64"], rows := 2,
    sailFile := "model/divide.sail", sailFn := "x86_div",
    lnsymModule := "X86/Instructions/DIV.lean", lnsymDef := "exec_div" },
  { forms := ["setcc"], mnemonics := ["setcc"], opEn := ["M"],
    widths := ["w8"], rows := 10,
    sailFile := "model/conditional.sail", sailFn := "x86_setcc",
    lnsymModule := "X86/Instructions/SETcc.lean", lnsymDef := "exec_setcc" },
  { forms := ["cmovcc"], mnemonics := ["cmovcc"], opEn := ["RM"],
    widths := ["w16", "w32", "w64"], rows := 30,
    sailFile := "model/conditional.sail", sailFn := "x86_cmovcc",
    lnsymModule := "X86/Instructions/CMOVcc.lean", lnsymDef := "exec_cmovcc" },
  { forms := ["push"], mnemonics := ["push"], opEn := ["O"],
    widths := ["w64"], rows := 1,
    sailFile := "model/push_and_pop.sail", sailFn := "x86_push_general_register",
    lnsymModule := "X86/Instructions/Stack.lean", lnsymDef := "exec_push" },
  { forms := ["pop"], mnemonics := ["pop"], opEn := ["O"],
    widths := ["w64"], rows := 1,
    sailFile := "model/push_and_pop.sail", sailFn := "x86_pop_general_register",
    lnsymModule := "X86/Instructions/Stack.lean", lnsymDef := "exec_pop" },
  { forms := ["jump", "tail-call", "jmp"], mnemonics := ["jmp"], opEn := ["D32"],
    widths := ["w64"], rows := 1,
    sailFile := "model/jump_and_loop.sail", sailFn := "x86_near_jmp_op_en_d",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_jmp" },
  { forms := ["conditional-branch", "jcc"], mnemonics := ["jcc"], opEn := ["D32"],
    widths := ["w64"], rows := 10,
    sailFile := "model/conditional.sail", sailFn := "x86_two_byte_jcc",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_jcc" },
  { forms := ["call", "runtime-call"], mnemonics := ["call"], opEn := ["D32"],
    widths := ["w64"], rows := 1,
    sailFile := "model/subroutine.sail", sailFn := "x86_call_e8_op_en_m",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_call" },
  { forms := ["ret"], mnemonics := ["ret"], opEn := ["ZO"],
    widths := ["w64"], rows := 1,
    sailFile := "model/subroutine.sail", sailFn := "x86_ret",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_ret" },
  { forms := ["adc-mr", "sbb-mr"], mnemonics := ["adc", "sbb"], opEn := ["MR"],
    widths := ["w8", "w16", "w32", "w64"], rows := 8,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_g",
    lnsymModule := "X86/Instructions/Arith.lean", lnsymDef := "exec_carry_alu_mr" },
  { forms := ["adc-rm", "sbb-rm"], mnemonics := ["adc", "sbb"], opEn := ["RM"],
    widths := ["w8", "w16", "w32", "w64"], rows := 8,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_g_e",
    lnsymModule := "X86/Instructions/Arith.lean", lnsymDef := "exec_carry_alu_rm" },
  { forms := ["adc-mi", "adc-mi8", "sbb-mi", "sbb-mi8"], mnemonics := ["adc", "sbb"], opEn := ["MI", "MI8"],
    widths := ["w8", "w16", "w32", "w64"], rows := 14,
    sailFile := "model/arith_and_logic.sail", sailFn := "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i",
    lnsymModule := "X86/Instructions/Arith.lean", lnsymDef := "exec_carry_alu_mi" },
  { forms := ["bsr", "bsr-rm"], mnemonics := ["bsr"], opEn := ["RM"],
    widths := ["w64"], rows := 1,
    sailFile := "model/bit.sail", sailFn := "x86_bsf_bsr",
    lnsymModule := "X86/Instructions/Bit.lean", lnsymDef := "exec_bsr" },
  { forms := ["jump-short", "jmp-rel8"], mnemonics := ["jmp"], opEn := ["D32"],
    widths := ["w8"], rows := 1,
    sailFile := "model/jump_and_loop.sail", sailFn := "x86_near_jmp_op_en_d",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_jmp_rel8" },
  { forms := ["conditional-branch-short", "jcc-rel8"], mnemonics := ["jcc"], opEn := ["D32"],
    widths := ["w8"], rows := 10,
    sailFile := "model/conditional.sail", sailFn := "x86_one_byte_jcc",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_jcc_rel8" },
  { forms := ["nop2", "nopM32", "nopM16", "multi-byte-nop"], mnemonics := ["jmp"], opEn := ["D32"],
    widths := ["w16 (src: w8)", "w32", "w16"], rows := 3,
    sailFile := "model/nop.sail", sailFn := "x86_nop",
    lnsymModule := "X86/Instructions/Control.lean", lnsymDef := "exec_nop" }
]

/-- The constructor name of a mnemonic, without its condition (`jcc`, `setcc`, `cmovcc`). -/
def mnName (m : Mnemonic) : String :=
  match ((toString (repr m)).splitOn " ").head? with
  | some s => (s.splitOn ".").getLastD s
  | none => ""

def dedup (l : List String) : List String :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def sameSet (a b : List String) : Bool :=
  a.all b.contains && b.all a.contains

/-- Rows of the table whose mnemonic constructor is in `names`. -/
def rowsOf (names : List String) : Nat :=
  (Op.rows.filter fun o => names.contains (mnName o.mn)).length

def tableNames : List String := dedup (Op.rows.map (mnName ·.mn))

/-- Every disagreement between the typed Lean reference table and `IxCC.X86.Op.rows`. -/
def disagreements (summary : TableSummary) (cov : List CoverageEntry) : List String :=
  let covered := dedup (cov.foldl (fun acc e => acc ++ e.mnemonics) [])
  let coveredRows := cov.foldl (fun acc e => acc + e.rows) 0
  let unmapped := summary.unmappedMnemonics
  let control := Op.rows.filter (·.control)
  let nonControl := Op.rows.filter (!·.control)
  let nonControlNames := dedup (nonControl.map (mnName ·.mn))
  let check (ok : Bool) (what : String) (bad : List String) : List String :=
    if ok then bad else bad ++ [what]
  let bad := []
  let bad := check (summary.totalOpRows == Op.rows.length)
    s!"totalOpRows: expected {summary.totalOpRows}, table has {Op.rows.length}" bad
  let bad := check (summary.controlRows == control.length)
    s!"controlRows: expected {summary.controlRows}, table has {control.length}" bad
  let bad := check (summary.standaloneNonControlRows == nonControl.length)
    s!"standaloneNonControlRows: expected {summary.standaloneNonControlRows}, table has {nonControl.length}" bad
  let bad := check (summary.mnemonicConstructors == tableNames.length)
    s!"mnemonicConstructors: expected {summary.mnemonicConstructors}, table has {tableNames.length}" bad
  let bad := check (summary.nonControlMnemonicConstructors == nonControlNames.length)
    s!"nonControlMnemonicConstructors: expected {summary.nonControlMnemonicConstructors}, table has {nonControlNames.length}" bad
  let bad := check (sameSet summary.mnemonics tableNames)
    s!"mnemonics differ from table: {tableNames}" bad
  let bad := check (covered.all tableNames.contains)
    s!"coverage names mnemonics the table lacks: {covered.filter (!tableNames.contains ·)}" bad
  let bad := check (unmapped.all tableNames.contains)
    s!"unmappedMnemonics names mnemonics the table lacks: {unmapped.filter (!tableNames.contains ·)}" bad
  let bad := check (unmapped.all (!covered.contains ·))
    s!"mnemonics both mapped and unmapped: {unmapped.filter covered.contains}" bad
  let bad := check (tableNames.all fun n => covered.contains n || unmapped.contains n)
    s!"mnemonics with no reference mapping and not unmapped: \
      {tableNames.filter fun n => !covered.contains n && !unmapped.contains n}" bad
  let bad := check (coveredRows == rowsOf covered && summary.mappedRows == coveredRows)
    s!"mappedRows: coverage sums {coveredRows}, table has {rowsOf covered}" bad
  let bad := check (summary.unmappedRows == rowsOf unmapped)
    s!"unmappedRows: expected {summary.unmappedRows}, table has {rowsOf unmapped}" bad
  let bad := check (summary.mappedRows + summary.unmappedRows == summary.totalOpRows)
    s!"mappedRows + unmappedRows != totalOpRows" bad
  bad

#guard tableNames.all (· != "")
#guard (Op.rows.filter (·.control)).length == 27
#guard disagreements tableSummary coverage == []
#guard modelPins.length == 2

end IxCCTests.X86.ReferenceModelTests
