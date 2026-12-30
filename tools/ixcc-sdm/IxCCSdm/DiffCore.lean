import IxCCSdm.Bridge

/-!
# Phase A Differential Oracle — Scalar & Legacy SSE/AES-NI/BMI2/ADX (`IxCC.X86.Op.rows`, 345 Rows)

Cross-checks every single row of `IxCC.X86.Op.rows` (all 345 rows, including all 57 Sail-unmapped
rows from `docs/ixcc-x86.md:94`) — encoding via `Encode.encodeOp`, decoding via `Decode.decodeAt`,
and executing via BOTH `ByteEval.execute` and `Spec.Deterministic.specExec` — directly against
Intel's official SDM XML semantics (`IxCCSdm.Spec`).
-/

set_option autoImplicit false

namespace IxCCSdm.Diff

open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Spec
open IxCCSdm.Spec

/-- Exact list of the 42 mnemonics covering the 57 Sail-unmapped rows (`IxCC/docs/x86-reference-model.json`). -/
def unmappedSailMnemonics : List String := [
  "dec", "lzcnt", "tzcnt", "idiv", "cdq", "cqo",
  "movdqu", "movdqa", "pxor", "por", "pand", "paddb", "paddd", "paddq", "psubb", "psubd",
  "pslld", "psrld", "punpckldq", "punpckhdq", "pshufd", "pcmpeqb", "pcmpeqd", "pmovmskb",
  "movd", "movq", "pshufb", "popcnt",
  "aesenc", "aesenclast", "aesdec", "aesdeclast", "aesimc", "aeskeygenassist", "pclmulqdq",
  "rorx", "shlx", "shrx", "sarx", "mulx",
  "adcx", "adox"
]

inductive Verdict where
  | exact
  | auditedRefinement
  | sdmMismatchFound
  | notInSdmXml
  deriving BEq, DecidableEq, Repr, Inhabited

def Verdict.label : Verdict → String
  | .exact => "exact"
  | .auditedRefinement => "audited_refinement"
  | .sdmMismatchFound => "sdm_mismatch_found"
  | .notInSdmXml => "not_in_sdm_xml"

def Verdict.priority : Verdict → Nat
  | .exact => 0
  | .auditedRefinement => 1
  | .notInSdmXml => 2
  | .sdmMismatchFound => 3

def Verdict.merge (a b : Verdict) : Verdict :=
  if b.priority > a.priority then b else a

structure Discrepancy where
  kind : String
  caseLabel : String
  bytesHex : String
  sdmForm : String
  ixccVal : String
  sdmVal : String
  deriving Repr, Inhabited

structure ItemResult where
  index : Nat
  family : String
  name : String
  detail : String
  isUnmappedSail : Bool := false
  casesRun : Nat
  sdmFormsMatched : List String
  verdict : Verdict
  auditNote : String := ""
  discrepancies : List Discrepancy := []
  deriving Repr, Inhabited

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def hexByte (b : UInt8) : String :=
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

def hexBytes (bs : List UInt8) : String :=
  " ".intercalate (bs.map hexByte)

def hexU64 (w : UInt64) : String :=
  let rec go : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc =>
      let nib := ((w >>> UInt64.ofNat (4 * (15 - k))) &&& 0xf).toNat
      go k (hexDigit nib :: acc)
  "0x" ++ String.ofList (go 16 [])

def hexBV {n : Nat} (v : BitVec n) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 v.toNat)

def fmtOptBool : Option Bool → String
  | some true => "1"
  | some false => "0"
  | none => "?"

def fmtFlags (f : ByteEval.Flags) : String :=
  s!"CF={fmtOptBool f.carry} ZF={fmtOptBool f.zero} SF={fmtOptBool f.sign} OF={fmtOptBool f.overflow}"

def widthName : Width → String
  | .w8 => "w8" | .w16 => "w16" | .w32 => "w32" | .w64 => "w64"

def formName : OpEn → String
  | .MR => "MR" | .RM => "RM" | .MI => "MI" | .MI8 => "MI8"
  | .M => "M" | .MC => "MC" | .OI => "OI" | .O => "O"
  | .RMI => "RMI" | .RMI8 => "RMI8" | .RMV => "RMV" | .VRM => "VRM"
  | .D32 => "D32" | .ZO => "ZO"

def gprName : GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def textBase : Word := 0x10000
def dataBase : Word := 0x20000
def dataLen : Nat := 128
def stackTop : Word := 0x40000
def stackLo : Word := 0x3FF80

def memAddr0 : MemAddr := { base := some .r14, displacement := 0 }
def memAddrDisp64 : MemAddr := { base := some .r14, displacement := 64 }
def memAddrDisp16 : MemAddr := { base := some .r14, displacement := 16 }
def memAddrSib : MemAddr := { base := some .r14, index := some .r15, scale := .two, displacement := 0 }

def encodeWordLE (w : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (w >>> UInt64.ofNat (8 * i)).toUInt8

def encodeVec128LE (v : Vec128) : List UInt8 :=
  (List.range 16).map fun i => UInt8.ofNat ((v >>> (8 * i)).toNat)

def mkMemBytesAt (base : Nat) (bs : List UInt8) : List (Nat × UInt8) :=
  bs.zipIdx.map fun p => (base + p.2, p.1)

def initialIxMem (memBytes : List (Nat × UInt8)) : Memory :=
  memBytes.foldl (fun (m : Memory) p => m.writeByte (UInt64.ofNat p.1) p.2) Memory.flat

def baseDataMem : List (Nat × UInt8) :=
  let v0 : Vec128 := BitVec.ofNat 128 0x807f0100_deadbeef_01234567_89abcdef
  let v1 : Vec128 := BitVec.ofNat 128 0x0f8100ff_11223344_55667788_89abcdef
  let v2 : Vec128 := BitVec.ofNat 128 0x11223344_55667788_99aabbcc_ddeeff00
  let v3 : Vec128 := BitVec.ofNat 128 0xfedcba98_76543210_00010203_80818283
  let data := encodeVec128LE v0 ++ encodeVec128LE v1 ++ encodeVec128LE v2 ++ encodeVec128LE v3 ++
    encodeVec128LE (v0 ^^^ v2) ++ encodeVec128LE (v1 ^^^ v3) ++
    encodeWordLE 0x123456789abcdef0 8 ++ encodeWordLE 0x0000000000000003 8 ++
    encodeWordLE 0x0000000000001F80 8 ++ encodeWordLE 0x00000000FFFF1F80 8
  let stack := encodeWordLE 0x0000000000012000 8 ++ encodeWordLE 0x0000000000014000 8 ++
    encodeWordLE 0x0000000000016000 8 ++ encodeWordLE 0x0000000000018000 8
  -- Populate full 128-byte data window and 128-byte stack window so every byte in range is mapped
  let padData := (List.range dataLen).map fun i => (dataBase.toNat + i, (data[i]?).getD (UInt8.ofNat (i * 17 + 3)))
  let padStack := (List.range 128).map fun i => (stackLo.toNat + i, (stack[i % stack.length]?).getD 0)
  let stackTopEntries := mkMemBytesAt (stackTop - 16).toNat (encodeWordLE 0x0000000000012000 8 ++ encodeWordLE 0x0000000000014000 8)
  -- Overwrite stackTop - 16 entries cleanly
  let filteredStack := padStack.filter fun p => p.1 < (stackTop - 16).toNat || p.1 ≥ stackTop.toNat
  padData ++ filteredStack ++ stackTopEntries

def gprDefaults (extras : List (GPR × Word)) : GPR → Word :=
  let base : List (GPR × Word) := [
    (.rax, 0x1122334455667788),
    (.rcx, 0x0000000000000003),
    (.rdx, 0x0102030405060708),
    (.rbx, 0x8877665544332211),
    (.rsp, stackTop - 16),
    (.rbp, 0x0000000000025000),
    (.rsi, 0x0f0e0d0c0b0a0908),
    (.rdi, 0xf0e0d0c0b0a09080),
    (.r8,  0x000000007fffffff),
    (.r9,  0x8000000000000000),
    (.r10, 0xffffffffffffffff),
    (.r11, 0x0000000000000001),
    (.r12, 0x0000000000000000),
    (.r13, 0x123456789abcdef0),
    (.r14, dataBase),
    (.r15, 0x0000000000000008)
  ]
  let merged := extras.foldl (fun acc p => (acc.filter (·.1 != p.1)) ++ [p]) base
  fun r => (merged.find? (·.1 == r)).map (·.2) |>.getD 0

def xmmDefaults (extras : List (XMM × Vec128)) : XMM → Vec128 :=
  let v0 : Vec128 := BitVec.ofNat 128 0x807f0100_deadbeef_01234567_89abcdef
  let v1 : Vec128 := BitVec.ofNat 128 0x0f8100ff_11223344_55667788_89abcdef
  let v2 : Vec128 := BitVec.ofNat 128 0xfedcba98_76543210_00010203_80818283
  let base : List (XMM × Vec128) := [
    (.xmm0, v0), (.xmm1, v1), (.xmm2, v2),
    (.xmm8, v0 ^^^ v1), (.xmm9, v1 ^^^ v2)
  ]
  let merged := extras.foldl (fun acc p => (acc.filter (·.1 != p.1)) ++ [p]) base
  fun x => (merged.find? (·.1 == x)).map (·.2) |>.getD 0

structure ScalarCase where
  label : String
  args : List Arg
  gprs : List (GPR × Word) := []
  xmms : List (XMM × Vec128) := []
  flags : ByteEval.Flags := { carry := some false, zero := some false, sign := some false, overflow := some false }

private def sampleValsForWidth : Width → List Word
  | .w8  => [0, 1, 0x7f, 0x80, 0xff]
  | .w16 => [0, 1, 0x7fff, 0x8000, 0xffff]
  | .w32 => [0, 1, 0x7fffffff, 0x80000000, 0xffffffff, 0x12345678]
  | .w64 => [0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x0123456789abcdef]

private def slotSampleArgs (o : Op) : List (List Arg) :=
  let d := desc o
  let regsDst : List GPR := [.rax, .r8, .rsi]
  match o.mn, o.form with
  | .push, .O => [[.reg .rbx], [.reg .r12]]
  | .pop, .O => [[.reg .rbx], [.reg .r13]]
  | .call, .D32 => [[.imm 0x10], [.imm 0xfffffffffffffff0]]
  | .jmp, .D32 =>
    match o.w, o.src with
    | .w8, _ => [[.imm 0x10], [.imm 0xffffffffffffffe0]]
    | .w16, .w16 => [[.mem memAddr0], [.mem memAddrDisp16]]
    | .w16, _ => [[]]
    | .w32, _ => [[.mem memAddr0], [.mem memAddrDisp16]]
    | _, _ => [[.imm 0x20], [.imm 0xffffffffffffffe0]]
  | .jcc _, .D32 =>
    match o.w with
    | .w8 => [[.imm 0x10], [.imm 0xfffffffffffffff0]]
    | _ => [[.imm 0x24], [.imm 0xffffffffffffffdc]]
  | .ret, .ZO => [[]]
  | .cdq, .ZO => [[]]
  | .cqo, .ZO => [[]]
  | .movdqu, .RM => [[.xmm .xmm0, .mem memAddr0], [.xmm .xmm8, .mem memAddrDisp16]]
  | .movdqu, .MR => [[.mem memAddr0, .xmm .xmm0], [.mem memAddrDisp16, .xmm .xmm8]]
  | .movd, .RM => [[.xmm .xmm0, .reg .rbx], [.xmm .xmm8, .mem memAddr0]]
  | .movd, .MR => [[.reg .rbx, .xmm .xmm0], [.mem memAddr0, .xmm .xmm8]]
  | .movq, .RM => [[.xmm .xmm0, .reg .rbx], [.xmm .xmm8, .mem memAddr0]]
  | .movq, .MR => [[.reg .rbx, .xmm .xmm0], [.mem memAddr0, .xmm .xmm8]]
  | .pmovmskb, .RM => [[.reg .rax, .xmm .xmm0], [.reg .r8, .xmm .xmm8]]
  | .pshufd, .RMI8 => [[.xmm .xmm0, .xmm .xmm1, .imm 0x1b], [.xmm .xmm8, .xmm .xmm9, .imm 0xffffffffffffffe4]]
  | .aeskeygenassist, .RMI8 => [[.xmm .xmm0, .xmm .xmm1, .imm 0x01], [.xmm .xmm8, .xmm .xmm9, .imm 0xffffffffffffff80]]
  | .pclmulqdq, .RMI8 =>
    [[.xmm .xmm0, .xmm .xmm1, .imm 0x00],
     [.xmm .xmm0, .xmm .xmm1, .imm 0x01],
     [.xmm .xmm0, .xmm .xmm1, .imm 0x10],
     [.xmm .xmm0, .xmm .xmm1, .imm 0x11],
     [.xmm .xmm8, .xmm .xmm9, .imm 0xfffffffffffffffe]]
  | .mulx, .VRM =>
    [[.reg .rbx, .reg .rax, .reg .rcx],
     [.reg .r8, .reg .r8, .reg .r9],
     [.reg .rbx, .reg .r10, .mem memAddr0]]
  | .shlx, .RMV | .shrx, .RMV | .sarx, .RMV =>
    [[.reg .rax, .reg .rbx, .reg .rcx],
     [.reg .r8, .mem memAddr0, .reg .r9]]
  | .rorx, .RMI8 =>
    [[.reg .rax, .reg .rbx, .imm 0],
     [.reg .rax, .reg .rbx, .imm 1],
     [.reg .rax, .reg .rbx, .imm 31],
     [.reg .r8, .mem memAddr0, .imm 63],
     [.reg .rax, .reg .rbx, .imm 64]]
  | _, .MR =>
    if d.slots.any (·.isXmm) then [[.xmm .xmm0, .xmm .xmm1]]
    else [[.reg .rax, .reg .rbx], [.reg .r8, .reg .r9], [.mem memAddr0, .reg .rbx], [.reg .rsi, .reg .rdi]]
  | _, .RM =>
    if o.mn == .lea then
      [[.reg .rax, .mem memAddr0], [.reg .r8, .mem memAddrDisp16], [.reg .rbx, .mem memAddrSib]]
    else if d.slots.all (·.isXmm) then
      [[.xmm .xmm0, .xmm .xmm1], [.xmm .xmm8, .xmm .xmm9]]
    else
      [[.reg .rax, .reg .rbx], [.reg .r8, .reg .r9], [.reg .rax, .mem memAddr0], [.reg .rsi, .reg .rdi]]
  | _, .MI =>
    [[.reg .rax, .imm 1], [.reg .r8, .imm 0], [.mem memAddr0, .imm 0x05]]
  | _, .MI8 =>
    if d.slots.any (·.isXmm) then
      [[.xmm .xmm0, .imm 0], [.xmm .xmm0, .imm 1], [.xmm .xmm0, .imm 13], [.xmm .xmm0, .imm 31], [.xmm .xmm0, .imm 32], [.xmm .xmm0, .imm 0x7f]]
    else
      [[.reg .rax, .imm 0], [.reg .rax, .imm 1], [.reg .r8, .imm 0xffffffffffffff80], [.mem memAddr0, .imm 7]]
  | _, .M =>
    [[.reg .rax], [.reg .rbx], [.reg .r8], [.mem memAddr0], [.reg .rsi]]
  | _, .MC =>
    [[.reg .rax], [.reg .r8], [.mem memAddr0]]
  | _, .OI =>
    let imm := match d.enc.imm with
      | .imm8 => (0x7f : Word)
      | .imm16 => 0x1234
      | .imm32 => 0x12345678
      | .imm64 => 0x0123456789abcdef
      | .none => 0
    regsDst.map fun r => [.reg r, .imm imm]
  | _, .O => regsDst.map fun r => [.reg r]
  | _, .RMI =>
    let imm := match d.enc.imm with
      | .imm16 => (0x1234 : Word)
      | .imm32 => 0xffffffff80000003
      | _ => 0x07
    [[.reg .rax, .reg .rbx, .imm imm], [.reg .r8, .mem memAddr0, .imm 5]]
  | _, .RMI8 =>
    [[.reg .rax, .reg .rbx, .imm 1], [.reg .r8, .mem memAddr0, .imm 0xfffffffffffffffe]]
  | _, _ => [[]]

private def buildScalarCases (o : Op) : List ScalarCase := Id.run do
  let mut cases : List ScalarCase := []
  let shapes := slotSampleArgs o
  let mut shapeIdx := 0
  for args in shapes do
    cases := cases ++ [{ label := s!"shape-{shapeIdx}", args }]
    shapeIdx := shapeIdx + 1
  match o.mn with
  | .add | .sub | .cmp | .and | .or | .xor | .test =>
    for a in (sampleValsForWidth o.w).take 4 do
      for b in [0, 1, 0x7f, 0x80, 0xffffffffffffffff] do
        cases := cases ++ [{
          label := s!"alu-{hexU64 a}-{hexU64 b}"
          args := match o.form with
            | .MR | .RM => [.reg .rax, .reg .rbx]
            | .MI => [.reg .rax, .imm (match o.w with | .w8 => 0x7f | .w16 => 0x7fff | _ => 0xffffffff80000001)]
            | .MI8 => [.reg .rax, .imm 0xffffffffffffffff]
            | _ => [.reg .rax, .reg .rbx]
          gprs := [(.rax, a), (.rbx, b)]
        }]
  | .dec =>
    for v in sampleValsForWidth o.w do
      for cf in [false, true] do
        cases := cases ++ [{
          label := s!"dec-{hexU64 v}-cf{cf}"
          args := [.reg .rax]
          gprs := [(.rax, v)]
          flags := { carry := some cf, zero := some (!cf), sign := some cf, overflow := some (!cf) }
        }]
  | .adc | .sbb =>
    let pairs : List (Word × Word) := match o.w with
      | .w8 => [(0, 0), (0xff, 1), (0x7f, 0), (0x80, 1), (0x7f, 1)]
      | .w16 => [(0, 0), (0xffff, 1), (0x7fff, 0), (0x8000, 1)]
      | .w32 => [(0, 0), (0xffffffff, 1), (0x7fffffff, 0), (0x80000000, 1)]
      | .w64 => [(0, 0), (0xffffffffffffffff, 1), (0x7fffffffffffffff, 0), (0x8000000000000000, 1)]
    for cf in [false, true] do
      for (a, b) in pairs do
        cases := cases ++ [{
          label := s!"carry-{hexU64 a}-{hexU64 b}-cf{cf}"
          args := match o.form with
            | .MR | .RM => [.reg .rax, .reg .rbx]
            | .MI => [.reg .rax, .imm 1]
            | .MI8 => [.reg .rax, .imm 0xffffffffffffffff]
            | _ => [.reg .rax, .reg .rbx]
          gprs := [(.rax, a), (.rbx, b)]
          flags := { carry := some cf, zero := some false, sign := some false, overflow := some false }
        }]
  | .adcx | .adox =>
    for cf in [false, true] do
      for of_ in [false, true] do
        for (a, b) in ([(0, 0), (0xffffffff, 0xffffffff), (0xffffffffffffffff, 0xffffffffffffffff), (0x7fffffff, 1)] : List (Word × Word)) do
          cases := cases ++ [{
            label := s!"adx-{hexU64 a}-{hexU64 b}-cf{cf}-of{of_}"
            args := [.reg .rax, .reg .rbx]
            gprs := [(.rax, a), (.rbx, b)]
            flags := { carry := some cf, zero := some true, sign := some true, overflow := some of_ }
          }]
  | .shl | .shr | .sar | .rol | .ror =>
    for c in ([0, 1, 7, 8, 15, 16, 31, 32, 63, 64] : List Word) do
      for v in ([0x8000000000000001, 0x7fffffffffffffff, 0xffffffffffffffff, 0x0000000000000080] : List Word) do
        cases := cases ++ [{
          label := s!"shift-{c}-{hexU64 v}"
          args := match o.form with | .MI => [.reg .rax, .imm c] | _ => [.reg .rax]
          gprs := [(.rax, v), (.rcx, c)]
          flags := { carry := some true, zero := some false, sign := some true, overflow := some true }
        }]
  | .shlx | .shrx | .sarx =>
    for c in ([0, 1, 31, 32, 63, 64] : List Word) do
      cases := cases ++ [{
        label := s!"vexshift-{c}"
        args := [.reg .rax, .reg .rbx, .reg .rcx]
        gprs := [(.rbx, 0x8000000080000001), (.rcx, c)]
        flags := { carry := some true, zero := some true, sign := some false, overflow := some true }
      }]
  | .mulx =>
    for (d, f) in ([(0, 0), (0xffffffff, 0xffffffff), (0xffffffffffffffff, 0xffffffffffffffff), (0x123456789abcdef0, 0xfedcba9876543210)] : List (Word × Word)) do
      cases := cases ++ [{
        label := s!"mulx-{hexU64 d}-{hexU64 f}"
        args := [.reg .rbx, .reg .rax, .reg .rcx]
        gprs := [(.rdx, d), (.rcx, f)]
        flags := { carry := some true, zero := some false, sign := some true, overflow := some false }
      }, {
        label := s!"mulx-alias-{hexU64 d}-{hexU64 f}"
        args := [.reg .r8, .reg .r8, .reg .rcx]
        gprs := [(.rdx, d), (.rcx, f)]
        flags := { carry := some false, zero := some true, sign := some false, overflow := some true }
      }]
  | .lzcnt | .tzcnt | .popcnt | .bsr =>
    for v in sampleValsForWidth o.w do
      cases := cases ++ [{
        label := s!"bit-{hexU64 v}"
        args := [.reg .rax, .reg .rbx]
        gprs := [(.rax, 0xdeadbeefdeadbeef), (.rbx, v)]
        flags := { carry := some true, zero := some true, sign := some true, overflow := some true }
      }]
  | .idiv =>
    let pairs : List (Word × Word × Word) := [
      (3, 10, 0),
      (3, 0xfffffffffffffff6, 0xffffffffffffffff),
      (0xfffffffffffffffd, 10, 0),
      (0xfffffffffffffffd, 0xfffffffffffffff6, 0xffffffffffffffff),
      (0, 10, 0),
      (0xffffffffffffffff, 0x8000000000000000, 0xffffffffffffffff),
      (0xffffffffffffffff, 0x80000000, 0xffffffff)
    ]
    for (d, lo, hi) in pairs do
      cases := cases ++ [{
        label := s!"idiv-{hexU64 hi}:{hexU64 lo}/{hexU64 d}"
        args := [.reg .rbx]
        gprs := [(.rbx, d), (.rax, lo), (.rdx, hi)]
      }]
  | .div =>
    for (d, lo, hi) in ([(3, 10, 0), (0, 10, 0), (1, 0, 1), (0xffffffffffffffff, 0xfffffffffffffffe, 0xfffffffffffffffe)] : List (Word × Word × Word)) do
      cases := cases ++ [{
        label := s!"div-{hexU64 hi}:{hexU64 lo}/{hexU64 d}"
        args := [.reg .rbx]
        gprs := [(.rbx, d), (.rax, lo), (.rdx, hi)]
      }]
  | .cdq | .cqo =>
    for v in ([0, 0x7fffffff, 0x80000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff] : List Word) do
      cases := cases ++ [{
        label := s!"sext-{hexU64 v}"
        args := []
        gprs := [(.rax, v), (.rdx, 0x5555555555555555)]
        flags := { carry := some true, zero := some false, sign := some true, overflow := some false }
      }]
  | .setcc _ | .cmovcc _ | .jcc _ =>
    for cf in [false, true] do
      for zf in [false, true] do
        for sf in [false, true] do
          for of_ in [false, true] do
            cases := cases ++ [{
              label := s!"fl-c{cf}z{zf}s{sf}o{of_}"
              args := match o.form with
                | .M => [.reg .rax]
                | .RM => [.reg .rax, .reg .rbx]
                | .D32 => [.imm 0x10]
                | _ => []
              gprs := [(.rax, 0xaaaa111122223333), (.rbx, 0xbbbb444455556666)]
              flags := { carry := some cf, zero := some zf, sign := some sf, overflow := some of_ }
            }]
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc =>
    let s : Vec128 := BitVec.ofNat 128 0x3243f6a8885a308d313198a2e0370734
    let k : Vec128 := BitVec.ofNat 128 0x2b7e151628aed2a6abf7158809cf4f3c
    cases := cases ++ [{
      label := "fips197-vec"
      args := [.xmm .xmm0, .xmm .xmm1]
      xmms := [(.xmm0, s), (.xmm1, k)]
    }]
  | .aeskeygenassist =>
    let k : Vec128 := BitVec.ofNat 128 0x2b7e151628aed2a6abf7158809cf4f3c
    for rc in ([0x01, 0x02, 0x1b, 0x36, 0xffffffffffffff80] : List Word) do
      cases := cases ++ [{
        label := s!"rcon-{hexU64 rc}"
        args := [.xmm .xmm0, .xmm .xmm1, .imm rc]
        xmms := [(.xmm1, k)]
      }]
  | .pshufb =>
    let data : Vec128 := BitVec.ofNat 128 0x0f0e0d0c0b0a09080706050403020100
    let mask : Vec128 := BitVec.ofNat 128 0x80ff0010_7f0e0d0c_81030201_000f0708
    cases := cases ++ [{
      label := "pshufb-msb-zero"
      args := [.xmm .xmm0, .xmm .xmm1]
      xmms := [(.xmm0, data), (.xmm1, mask)]
    }]
  | .pclmulqdq =>
    let a : Vec128 := BitVec.ofNat 128 0xffffffffffffffff_8000000000000001
    let b : Vec128 := BitVec.ofNat 128 0xffffffffffffffff_0123456789abcdef
    for imm in ([0x00, 0x01, 0x10, 0x11, 0x7f, 0xfffffffffffffffe] : List Word) do
      cases := cases ++ [{
        label := s!"pclmul-{hexU64 imm}"
        args := [.xmm .xmm0, .xmm .xmm1, .imm imm]
        xmms := [(.xmm0, a), (.xmm1, b)]
      }]
  | .pmovmskb =>
    for v in ([0, BitVec.ofNat 128 0x80808080808080808080808080808080,
               BitVec.ofNat 128 0x807f00ff807f00ff00807f01ff00807f] : List Vec128) do
      cases := cases ++ [{
        label := "pmovmskb-edge"
        args := [.reg .rax, .xmm .xmm0]
        gprs := [(.rax, 0xffffffffffffffff)]
        xmms := [(.xmm0, v)]
      }]
  | .bswap =>
    for v in ([0x0123456789abcdef, 0x00ff00ff00000001] : List Word) do
      cases := cases ++ [{ label := s!"bswap-{hexU64 v}", args := [.reg .rax], gprs := [(.rax, v)] }]
  | .imul =>
    for (a, b) in ([(0, 0), (0x7fffffff, 2), (0x80000000, 0xffffffff), (0x7fffffffffffffff, 2), (0xffffffffffffffff, 0xffffffffffffffff)] : List (Word × Word)) do
      cases := cases ++ [{
        label := s!"imul-{hexU64 a}-{hexU64 b}"
        args := match o.form with
          | .RM => [.reg .rax, .reg .rbx]
          | .RMI8 => [.reg .rax, .reg .rbx, .imm 0xfffffffffffffffe]
          | _ => [.reg .rax, .reg .rbx, .imm (if o.w == .w16 then 0x1002 else 0x10002)]
        gprs := [(.rax, a), (.rbx, b)]
      }]
  | .mul =>
    for (a, b) in ([(0, 0), (0xffffffff, 0xffffffff), (0xffffffffffffffff, 2), (0xffffffffffffffff, 0xffffffffffffffff)] : List (Word × Word)) do
      cases := cases ++ [{ label := s!"mul-{hexU64 a}-{hexU64 b}", args := [.reg .rbx], gprs := [(.rax, a), (.rbx, b)] }]
  | .neg =>
    for v in sampleValsForWidth o.w do
      cases := cases ++ [{ label := s!"neg-{hexU64 v}", args := [.reg .rax], gprs := [(.rax, v)] }]
  | _ => pure ()
  return cases

private def compareFlags (ix sdm : ByteEval.Flags) : Verdict × Option String :=
  let checkOne (a b : Option Bool) : Nat :=
    match a, b with
    | some x, some y => if x == y then 0 else 2
    | some _, none => 2
    | none, some _ => 1
    | none, none => 0
  let scores := [
    checkOne ix.carry sdm.carry,
    checkOne ix.zero sdm.zero,
    checkOne ix.sign sdm.sign,
    checkOne ix.overflow sdm.overflow
  ]
  if scores.contains 2 then
    (.sdmMismatchFound, some s!"ix=({fmtFlags ix}) vs sdm=({fmtFlags sdm})")
  else if scores.contains 1 then
    (.auditedRefinement, some s!"ix=({fmtFlags ix}) refines sdm=({fmtFlags sdm})")
  else
    (.exact, none)

private def isBsrZeroInput (o : Op) (args : List Arg) (gprs : GPR → Word) (mem : Memory) : Bool :=
  match o.mn, args with
  | .bsr, [_, .reg srcReg] => o.w.truncate (gprs srcReg) == 0
  | .bsr, [_, .mem addr] =>
    let base := addr.base.map gprs |>.getD 0
    let idx := addr.index.map (fun r => gprs r.gpr * addr.scale.word) |>.getD 0
    o.w.truncate (mem.read o.w (base + idx + signExtend32 addr.displacement)) == 0
  | _, _ => false

private def compareScalarState (ixRes : ByteEval.State) (sdm0 sdm1 : St)
    (formStr bytesHex caseLabel : String) : Verdict × List Discrepancy := Id.run do
  let mut v := Verdict.exact
  let mut ds : List Discrepancy := []
  if ixRes.rip.toBitVec != sdm0.rip || sdm0.rip != sdm1.rip then
    v := v.merge .sdmMismatchFound
    ds := ds ++ [{ kind := "rip", caseLabel, bytesHex, sdmForm := formStr,
                   ixccVal := hexU64 ixRes.rip, sdmVal := hexBV sdm0.rip }]
  for r in allGprs do
    let v0 := sdm0.gpr (gprIndex r)
    let v1 := sdm1.gpr (gprIndex r)
    let ixV := ixRes.core.readReg r
    if v0 != v1 then
      v := v.merge .auditedRefinement
    else if ixV.toBitVec != v0 then
      v := v.merge .sdmMismatchFound
      ds := ds ++ [{ kind := s!"gpr({gprName r})", caseLabel, bytesHex, sdmForm := formStr,
                     ixccVal := hexU64 ixV, sdmVal := hexBV v0 }]
  for x in allXmms do
    let v0 := (sdm0.zmm (xmmIndex x)).extractLsb' 0 128
    let v1 := (sdm1.zmm (xmmIndex x)).extractLsb' 0 128
    let ixV := ixRes.core.readXmm x
    if v0 != v1 then
      v := v.merge .auditedRefinement
    else if ixV != v0 then
      v := v.merge .sdmMismatchFound
      ds := ds ++ [{ kind := s!"xmm({reprStr x})", caseLabel, bytesHex, sdmForm := formStr,
                     ixccVal := hexBV ixV, sdmVal := hexBV v0 }]
  let addrs := (List.range dataLen).map (dataBase.toNat + ·) ++
    (List.range 128).map (stackLo.toNat + ·)
  for addr in addrs do
    let ixB := ixRes.core.memory.bytes (UInt64.ofNat addr)
    let sdmB0 := (sdm0.mem.get? (BitVec.ofNat 64 addr)).getD 0
    if ixB != sdmB0 then
      v := v.merge .sdmMismatchFound
      ds := ds ++ [{ kind := s!"mem({hexU64 (UInt64.ofNat addr)})", caseLabel, bytesHex, sdmForm := formStr,
                     ixccVal := s!"0x{hexByte ixB}", sdmVal := s!"0x{hexByte sdmB0}" }]
  let sdmFlags := mergeSdmFlags sdm0.rflags sdm1.rflags
  let (fv, fmsg?) := compareFlags ixRes.flags sdmFlags
  v := v.merge fv
  if fv == .sdmMismatchFound then
    if let some msg := fmsg? then
      ds := ds ++ [{ kind := "flags", caseLabel, bytesHex, sdmForm := formStr,
                     ixccVal := fmtFlags ixRes.flags, sdmVal := msg }]
  return (v, ds)

/-- Check one row of `IxCC.X86.Op.rows` against Intel SDM XML. Also verifies
`Spec.Deterministic.specExec` agrees with `ByteEval.execute` on every test case. -/
def testScalarRow (idx : FormIndex) (rowIdx : Nat) (o : Op) : ItemResult := Id.run do
  let d := desc o
  let mn := d.mnemonic
  let isUnmapped := unmappedSailMnemonics.contains mn
  let cases := buildScalarCases o
  let mut verdict := Verdict.exact
  let mut forms : List String := []
  let mut diffs : List Discrepancy := []
  let mut auditNote := ""

  for tc in cases do
    let bsBA := Encode.encodeOp o tc.args
    let bsList := bsBA.data.toList
    let bsHex := hexBytes bsList
    let gprFn := gprDefaults tc.gprs
    let xmmFn := xmmDefaults tc.xmms
    let ixMem := initialIxMem baseDataMem

    let some ixDec := Decode.decodeAt bsBA 0
      | verdict := verdict.merge .sdmMismatchFound
        if diffs.length < 8 then
          diffs := diffs ++ [{ kind := "ixcc-decode", caseLabel := tc.label, bytesHex := bsHex,
                               sdmForm := "?", ixccVal := "none", sdmVal := s!"expected {mn}" }]
        continue
    let ixCore : Core := { registers := gprFn, xmms := xmmFn, memory := ixMem }
    let ixSt : ByteEval.State := { core := ixCore, rip := textBase, flags := tc.flags }
    let ixOut := ByteEval.execute ixDec ixSt
    -- Also verify Spec.Deterministic.specExec matches ByteEval.execute
    let specOut := specExec (SpecInsn.ofDecoded ixDec) (SpecState.ofByte ixSt)
    match ixOut, specOut with
    | .ok bRes, .ok sRes =>
      if bRes.rip != sRes.rip || bRes.flags != sRes.flags ||
          !(allGprs.all fun r => bRes.core.readReg r == sRes.gprs r) ||
          !(allXmms.all fun x => bRes.core.readXmm x == sRes.xmms x) then
        verdict := verdict.merge .sdmMismatchFound
        if diffs.length < 8 then
          diffs := diffs ++ [{ kind := "spec-vs-byteeval", caseLabel := tc.label, bytesHex := bsHex,
                               sdmForm := "internal", ixccVal := "ByteEval", sdmVal := "Spec.Deterministic" }]
    | .error bf, .error sf =>
      if SpecFault.ofByte bf != sf then
        verdict := verdict.merge .sdmMismatchFound
    | _, _ =>
      verdict := verdict.merge .sdmMismatchFound

    let zmmFn : Zmm → Vec512 := fun z =>
      match z.toXmm? with
      | some x => (xmmFn x).setWidth 512
      | none => 0#512
    let sdmSt := mkSdmState gprFn zmmFn tc.flags textBase baseDataMem bsList
    match runSdmBytes idx sdmSt with
    | .noMatchingForm detail =>
      verdict := verdict.merge .notInSdmXml
      if diffs.length < 8 then
        diffs := diffs ++ [{ kind := "not-in-sdm-xml", caseLabel := tc.label, bytesHex := bsHex,
                             sdmForm := "none", ixccVal := mn, sdmVal := detail }]
    | .specFail form msg =>
      let fn := reprStr form
      if !forms.contains fn then forms := forms ++ [fn]
      verdict := verdict.merge .sdmMismatchFound
      if diffs.length < 8 then
        diffs := diffs ++ [{ kind := "sdm-spec-fail", caseLabel := tc.label, bytesHex := bsHex,
                             sdmForm := fn, ixccVal := mn, sdmVal := msg }]
    | .exc form vec =>
      let fn := reprStr form
      if !forms.contains fn then forms := forms ++ [fn]
      match ixOut with
      | .error .divideError =>
        if vec != 0 then
          verdict := verdict.merge .sdmMismatchFound
          if diffs.length < 8 then
            diffs := diffs ++ [{ kind := "fault-kind", caseLabel := tc.label, bytesHex := bsHex,
                                 sdmForm := fn, ixccVal := "#DE", sdmVal := excName vec }]
      | .error f =>
        verdict := verdict.merge .sdmMismatchFound
        if diffs.length < 8 then
          diffs := diffs ++ [{ kind := "fault-kind", caseLabel := tc.label, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := excName vec }]
      | .ok _ =>
        verdict := verdict.merge .sdmMismatchFound
        if diffs.length < 8 then
          diffs := diffs ++ [{ kind := "ok-vs-sdm-exc", caseLabel := tc.label, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := "ok", sdmVal := excName vec }]
    | .ok form sdm0 sdm1 =>
      let fn := reprStr form
      if !forms.contains fn then forms := forms ++ [fn]
      match ixOut with
      | .ok ixRes =>
        let (cv, cdiffs) := compareScalarState ixRes sdm0 sdm1 fn bsHex tc.label
        verdict := verdict.merge cv
        if cv == .auditedRefinement && auditNote.isEmpty then
          auditNote := match o.mn with
            | .shl | .shr | .sar => "shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)"
            | .rol | .ror => "rotate flag refinement (count%width=0 CF/OF)"
            | _ => "undefined-flag refinement"
        for cd in cdiffs do
          if diffs.length < 8 then diffs := diffs ++ [cd]
      | .error (.undefinedCondition .eq) =>
        let sdmFlags := mergeSdmFlags sdm0.rflags sdm1.rflags
        let expectedRip := (textBase + UInt64.ofNat bsList.length).toBitVec
        if isBsrZeroInput o tc.args gprFn ixMem && sdmFlags.zero == some true && sdm0.rip == expectedRip then
          verdict := verdict.merge .auditedRefinement
          auditNote := "bsr src=0 UB refinement (SDM dst/flags undef; IxCC traps undefinedCondition .eq)"
        else
          verdict := verdict.merge .sdmMismatchFound
          if diffs.length < 8 then
            diffs := diffs ++ [{ kind := "fault-vs-sdm-ok", caseLabel := tc.label, bytesHex := bsHex,
                                 sdmForm := fn, ixccVal := "undefinedCondition .eq", sdmVal := "ok" }]
      | .error f =>
        verdict := verdict.merge .sdmMismatchFound
        if diffs.length < 8 then
          diffs := diffs ++ [{ kind := "fault-vs-sdm-ok", caseLabel := tc.label, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := "ok" }]

  return {
    index := rowIdx
    family := "Table.Op"
    name := s!"{mn} {widthName o.w} {formName o.form}" ++ (if o.src != o.w then s!" (src:{widthName o.src})" else "")
    detail := s!"row[{rowIdx}]"
    isUnmappedSail := isUnmapped
    casesRun := cases.length
    sdmFormsMatched := forms
    verdict
    auditNote
    discrepancies := diffs
  }

def runScalarRows (idx : FormIndex) : Array ItemResult := Id.run do
  let mut out : Array ItemResult := Array.mkEmpty Op.rows.length
  let mut i := 0
  for o in Op.rows do
    out := out.push (testScalarRow idx i o)
    i := i + 1
  return out

end IxCCSdm.Diff
