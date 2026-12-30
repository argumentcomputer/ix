import IxCC.X86.ByteEval
import IxCC.X86.EncodeBytes
import Oracle.Eval
import Oracle.Report

/-! # 345-Row `x86-model` Differential Oracle Driver

Compares `IxCC.X86.Op.rows` (`Encode.encodeOp`, `Decode.decodeAt`,
`ByteEval.execute`) against the quarantined vendored Apache-2.0 `x86-model`
slice (`X86.decode`, `X86.encode`, `X86.Instr.dispatch`), prioritizing all 57
unmapped Sail-x86 rows. Outputs a typed Lean `DiffReport`, canonical `IxON`
(`[0xE9, 0x0F, 0x00, 0x06]`) binary file (when `--ixon <path>` is passed), and
human-readable text. ZERO JSON. -/

namespace X86ModelDiff

open IxCC.X86

private def unmappedSailMnemonics : List String := [
  "dec", "lzcnt", "tzcnt", "idiv", "cdq", "cqo",
  "movdqu", "movdqa", "pxor", "por", "pand", "paddb", "paddd", "paddq", "psubb", "psubd",
  "pslld", "psrld", "punpckldq", "punpckhdq", "pshufd", "pcmpeqb", "pcmpeqd", "pmovmskb",
  "movd", "movq", "pshufb", "popcnt",
  "aesenc", "aesenclast", "aesdec", "aesdeclast", "aesimc", "aeskeygenassist", "pclmulqdq",
  "rorx", "shlx", "shrx", "sarx", "mulx",
  "adcx", "adox"
]

private def widthName : Width → String
  | .w8 => "w8"
  | .w16 => "w16"
  | .w32 => "w32"
  | .w64 => "w64"

private def formName : OpEn → String
  | .MR => "MR"
  | .RM => "RM"
  | .MI => "MI"
  | .MI8 => "MI8"
  | .M => "M"
  | .MC => "MC"
  | .OI => "OI"
  | .O => "O"
  | .RMI => "RMI"
  | .RMI8 => "RMI8"
  | .RMV => "RMV"
  | .VRM => "VRM"
  | .D32 => "D32"
  | .ZO => "ZO"

private def tierName : IsaTier → String
  | .base => "base"
  | .ssse3 => "ssse3"
  | .sse42 => "sse42"
  | .aesni => "aesni"
  | .pclmulqdq => "pclmulqdq"
  | .abm => "abm"
  | .bmi1 => "bmi1"
  | .bmi2 => "bmi2"
  | .adx => "adx"
  | .avx2 => "avx2"
  | .avx512f => "avx512f"
  | .avx512cd => "avx512cd"
  | .avx512bw => "avx512bw"
  | .avx512dq => "avx512dq"
  | .avx512vl => "avx512vl"
  | .avx512vbmi => "avx512vbmi"
  | .avx512vbmi2 => "avx512vbmi2"
  | .avx512bitalg => "avx512bitalg"
  | .avx512vpopcntdq => "avx512vpopcntdq"
  | .avx512vnni => "avx512vnni"
  | .avx512ifma => "avx512ifma"
  | .gfni => "gfni"
  | .vaes => "vaes"
  | .vpclmulqdq => "vpclmulqdq"
  | .shani => "shani"

private def gprName : GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8"   | .r9 => "r9"   | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

private def toOracleGpr : GPR → X86.Gpr
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8 => .r8   | .r9 => .r9   | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

private def toOracleVReg : XMM → X86.VReg
  | .xmm0 => 0#5  | .xmm1 => 1#5  | .xmm2 => 2#5   | .xmm3 => 3#5
  | .xmm4 => 4#5  | .xmm5 => 5#5  | .xmm6 => 6#5   | .xmm7 => 7#5
  | .xmm8 => 8#5  | .xmm9 => 9#5  | .xmm10 => 10#5 | .xmm11 => 11#5
  | .xmm12 => 12#5 | .xmm13 => 13#5 | .xmm14 => 14#5 | .xmm15 => 15#5

private def allGprs : List GPR :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

private def allXmms : List XMM :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def hexByte (b : UInt8) : String :=
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

private def hexBytes (bs : List UInt8) : String :=
  " ".intercalate (bs.map hexByte)

private def hexU64 (w : UInt64) : String :=
  let rec go : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc =>
      let nib := ((w >>> UInt64.ofNat (4 * (15 - k))) &&& 0xf).toNat
      go k (hexDigit nib :: acc)
  "0x" ++ String.ofList (go 16 [])

private def hexU128 (v : BitVec 128) : String :=
  let lo : UInt64 := UInt64.ofNat (v.toNat % (2 ^ 64))
  let hi : UInt64 := UInt64.ofNat (v.toNat / (2 ^ 64))
  s!"{hexU64 hi}:{hexU64 lo}"

private def fmtOptBool : Option Bool → String
  | some true => "1"
  | some false => "0"
  | none => "?"

private def fmtIxFlags (f : ByteEval.Flags) : String :=
  s!"CF={fmtOptBool f.carry} ZF={fmtOptBool f.zero} SF={fmtOptBool f.sign} OF={fmtOptBool f.overflow}"

private def fmtOraFlags (f : OptFlags) : String :=
  s!"CF={fmtOptBool f.cf} ZF={fmtOptBool f.zf} SF={fmtOptBool f.sf} OF={fmtOptBool f.of}"

private def textBase : Word := 0x1000
private def dataBase : Word := 0x2000
private def dataLen : Nat := 64
private def stackTop : Word := 0x4000
private def stackLo : Word := 0x3F80

private def memAddr : MemAddr := { base := some .r14, displacement := 0 }
private def memAddrDisp8 : MemAddr := { base := some .r14, displacement := 16 }
private def memAddrSib : MemAddr := { base := some .r14, index := some .r15, scale := .two, displacement := 0 }

private def initialIxMem (memBytes : List (Nat × UInt8)) : Memory :=
  memBytes.foldl (fun (m : Memory) p => m.writeByte (UInt64.ofNat p.1) p.2) Memory.flat

private def initialOraMem (memBytes : List (Nat × UInt8)) : FlatMem :=
  let entries := memBytes.map fun p => (p.1, BitVec.ofNat 8 p.2.toNat)
  FlatMem.ofBytes entries

private def encodeWordLE (w : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (w >>> UInt64.ofNat (8 * i)).toUInt8

private def encodeVecLE (v : Vec128) : List UInt8 :=
  (List.range 16).map fun i => UInt8.ofNat ((v >>> (8 * i)).toNat)

private def mkMemBytesAt (base : Nat) (bs : List UInt8) : List (Nat × UInt8) :=
  bs.zipIdx.map fun p => (base + p.2, p.1)

structure TestCase where
  label : String
  args : List Arg
  gprs : List (GPR × Word)
  xmms : List (XMM × Vec128) := []
  mem : List (Nat × UInt8) := []
  flags : ByteEval.Flags := { carry := some false, zero := some false, sign := some false, overflow := some false }

private def gprDefaults (extras : List (GPR × Word)) : List (GPR × Word) :=
  let base : List (GPR × Word) := [
    (.rax, 0x1122334455667788),
    (.rcx, 0x0000000000000003),
    (.rdx, 0x0102030405060708),
    (.rbx, 0x8877665544332211),
    (.rsp, stackTop - 16),
    (.rbp, 0x0000000000005000),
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
  extras.foldl (fun acc p => (acc.filter (·.1 != p.1)) ++ [p]) base

private def xmmDefaults (extras : List (XMM × Vec128)) : List (XMM × Vec128) :=
  let v0 : Vec128 := BitVec.ofNat 128 0x807f0100_deadbeef_01234567_89abcdef
  let v1 : Vec128 := BitVec.ofNat 128 0x0f8100ff_11223344_55667788_89abcdef
  let v2 : Vec128 := BitVec.ofNat 128 0xfedcba98_76543210_00010203_80818283
  let base : List (XMM × Vec128) := [
    (.xmm0, v0), (.xmm1, v1), (.xmm2, v2),
    (.xmm8, v0 ^^^ v1), (.xmm9, v1 ^^^ v2)
  ]
  extras.foldl (fun acc p => (acc.filter (·.1 != p.1)) ++ [p]) base

private def sampleValsForWidth : Width → List Word
  | .w8  => [0, 1, 0x7f, 0x80, 0xff]
  | .w16 => [0, 1, 0x7fff, 0x8000, 0xffff]
  | .w32 => [0, 1, 0x7fffffff, 0x80000000, 0xffffffff, 0x12345678]
  | .w64 => [0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x0123456789abcdef]

private def sampleImms : ImmKind → List Word
  | .none => []
  | .imm8 => [0, 1, 7, 31, 63, 64, 0xffffffffffffff80, 0x7f]
  | .imm16 => [0, 1, 0x7fff, 0xffffffffffff8000]
  | .imm32 => [0, 1, 0x12345678, 0xffffffff80000000, 0xffffffffffffffff]
  | .imm64 => [0, 1, 0x0123456789abcdef, 0x8000000000000000, 0xffffffffffffffff]

private def slotSampleArgs (o : Op) : List (List Arg) :=
  let d := desc o
  let regsDst : List GPR := [.rax, .r8, .rsi]
  let regsSrc : List GPR := [.rbx, .r9, .rdi]
  match o.mn, o.form with
  | .push, .O => [[.reg .rbx], [.reg .r12]]
  | .pop, .O => [[.reg .rbx], [.reg .r13]]
  | .call, .D32 => [[.imm 0x10], [.imm 0xfffffffffffffff0]]
  | .jmp, .D32 =>
    match o.w, o.src with
    | .w8, _ => [[.imm 0x10], [.imm 0xffffffffffffffe0]]
    | .w16, .w16 => [[.mem memAddr], [.mem memAddrDisp8]]
    | .w16, _ => [[]]
    | .w32, _ => [[.mem memAddr], [.mem memAddrDisp8]]
    | _, _ => [[.imm 0x20], [.imm 0xffffffffffffffe0]]
  | .jcc _, .D32 =>
    match o.w with
    | .w8 => [[.imm 0x10], [.imm 0xfffffffffffffff0]]
    | _ => [[.imm 0x24], [.imm 0xffffffffffffffdc]]
  | .ret, .ZO => [[]]
  | .cdq, .ZO => [[]]
  | .cqo, .ZO => [[]]
  | .movdqu, .RM => [[.xmm .xmm0, .mem memAddr], [.xmm .xmm8, .mem memAddrDisp8]]
  | .movdqu, .MR => [[.mem memAddr, .xmm .xmm0], [.mem memAddrDisp8, .xmm .xmm8]]
  | .movd, .RM => [[.xmm .xmm0, .reg .rbx], [.xmm .xmm8, .mem memAddr]]
  | .movd, .MR => [[.reg .rbx, .xmm .xmm0], [.mem memAddr, .xmm .xmm8]]
  | .movq, .RM => [[.xmm .xmm0, .reg .rbx], [.xmm .xmm8, .mem memAddr]]
  | .movq, .MR => [[.reg .rbx, .xmm .xmm0], [.mem memAddr, .xmm .xmm8]]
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
     [.reg .rbx, .reg .r10, .mem memAddr]]
  | .shlx, .RMV | .shrx, .RMV | .sarx, .RMV =>
    [[.reg .rax, .reg .rbx, .reg .rcx],
     [.reg .r8, .mem memAddr, .reg .r9]]
  | .rorx, .RMI8 =>
    [[.reg .rax, .reg .rbx, .imm 0],
     [.reg .rax, .reg .rbx, .imm 1],
     [.reg .rax, .reg .rbx, .imm 31],
     [.reg .r8, .mem memAddr, .imm 63],
     [.reg .rax, .reg .rbx, .imm 64]]
  | _, .MR =>
    if d.slots.any (·.isXmm) then [[.xmm .xmm0, .xmm .xmm1]]
    else [[.reg .rax, .reg .rbx], [.reg .r8, .reg .r9], [.mem memAddr, .reg .rbx], [.reg .rsi, .reg .rdi]]
  | _, .RM =>
    if o.mn == .lea then
      [[.reg .rax, .mem memAddr], [.reg .r8, .mem memAddrDisp8], [.reg .rbx, .mem memAddrSib]]
    else if d.slots.all (·.isXmm) then
      [[.xmm .xmm0, .xmm .xmm1], [.xmm .xmm8, .xmm .xmm9]]
    else
      [[.reg .rax, .reg .rbx], [.reg .r8, .reg .r9], [.reg .rax, .mem memAddr], [.reg .rsi, .reg .rdi]]
  | _, .MI =>
    [[.reg .rax, .imm 1], [.reg .r8, .imm 0], [.mem memAddr, .imm 0x05]]
  | _, .MI8 =>
    if d.slots.any (·.isXmm) then
      [[.xmm .xmm0, .imm 0], [.xmm .xmm0, .imm 1], [.xmm .xmm0, .imm 13], [.xmm .xmm0, .imm 31], [.xmm .xmm0, .imm 32], [.xmm .xmm0, .imm 0x7f]]
    else
      [[.reg .rax, .imm 0], [.reg .rax, .imm 1], [.reg .r8, .imm 0xffffffffffffff80], [.mem memAddr, .imm 7]]
  | _, .M =>
    [[.reg .rax], [.reg .rbx], [.reg .r8], [.mem memAddr], [.reg .rsi]]
  | _, .MC =>
    [[.reg .rax], [.reg .r8], [.mem memAddr]]
  | _, .OI =>
    let imm := match d.enc.imm with
      | .imm8 => (0x7f : Word)
      | .imm16 => 0x1234
      | .imm32 => 0x12345678
      | .imm64 => 0x0123456789abcdef
      | .none => 0
    regsDst.map fun r => [.reg r, .imm imm]
  | _, .O =>
    regsDst.zip regsSrc |>.map fun p => [.reg p.1]
  | _, .RMI =>
    let imm := match d.enc.imm with
      | .imm16 => (0x1234 : Word)
      | .imm32 => 0xffffffff80000003
      | _ => 0x07
    [[.reg .rax, .reg .rbx, .imm imm], [.reg .r8, .mem memAddr, .imm 5]]
  | _, .RMI8 =>
    [[.reg .rax, .reg .rbx, .imm 1], [.reg .r8, .mem memAddr, .imm 0xfffffffffffffffe]]
  | _, _ => [[]]

private def buildCases (o : Op) : List TestCase := Id.run do
  let mut cases : List TestCase := []
  let baseVec0 : Vec128 := BitVec.ofNat 128 0x807f0100_deadbeef_01234567_89abcdef
  let baseVec1 : Vec128 := BitVec.ofNat 128 0x0f8100ff_11223344_55667788_89abcdef
  let baseMem := mkMemBytesAt dataBase.toNat (encodeVecLE baseVec0 ++ encodeVecLE baseVec1 ++ encodeWordLE 0x123456789abcdef0 8 ++ encodeWordLE 0x0000000000000003 8)
  let stackMem := mkMemBytesAt (stackTop - 16).toNat (encodeWordLE 0x0000000000001200 8 ++ encodeWordLE 0x0000000000001400 8)
  let memAll := baseMem ++ stackMem

  -- Primary structural/encoding/value cases
  let shapes := slotSampleArgs o
  let mut shapeIdx := 0
  for args in shapes do
    cases := cases ++ [{
      label := s!"shape-{shapeIdx}"
      args
      gprs := gprDefaults []
      xmms := xmmDefaults []
      mem := memAll
    }]
    shapeIdx := shapeIdx + 1

  -- Targeted semantic & flag edge cases per mnemonic family
  match o.mn with
  | .add | .sub | .cmp | .and | .or | .xor | .test =>
    let ws := sampleValsForWidth o.w
    for a in ws.take 4 do
      for b in [0, 1, 0x7f, 0x80, 0xffffffffffffffff] do
        cases := cases ++ [{
          label := s!"alu-{hexU64 a}-{hexU64 b}"
          args := match o.form with
            | .MR | .RM => [.reg .rax, .reg .rbx]
            | .MI => [.reg .rax, .imm (match o.w with | .w8 => 0x7f | .w16 => 0x7fff | _ => 0xffffffff80000001)]
            | .MI8 => [.reg .rax, .imm 0xffffffffffffffff]
            | _ => [.reg .rax, .reg .rbx]
          gprs := gprDefaults [(.rax, a), (.rbx, b)]
          mem := memAll
        }]
  | .dec =>
    for v in sampleValsForWidth o.w do
      for cf in [false, true] do
        cases := cases ++ [{
          label := s!"dec-{hexU64 v}-cf{cf}"
          args := [.reg .rax]
          gprs := gprDefaults [(.rax, v)]
          mem := memAll
          flags := { carry := some cf, zero := some (!cf), sign := some cf, overflow := some (!cf) }
        }]
    cases := cases ++ [{
      label := "dec-mem-cftrue"
      args := [.mem memAddr]
      gprs := gprDefaults []
      mem := memAll
      flags := { carry := some true, zero := some false, sign := some false, overflow := some false }
    }]
  | .adc | .sbb =>
    let pairs : List (Word × Word) := match o.w with
      | .w8 => [(0, 0), (0xff, 1), (0x7f, 0), (0x80, 1), (0x7f, 1), (0, 1)]
      | .w16 => [(0, 0), (0xffff, 1), (0x7fff, 0), (0x8000, 1), (0x7fff, 1), (0, 1)]
      | .w32 => [(0, 0), (0xffffffff, 1), (0x7fffffff, 0), (0x80000000, 1), (0x7fffffff, 1), (0, 1)]
      | .w64 => [(0, 0), (0xffffffffffffffff, 1), (0x7fffffffffffffff, 0), (0x8000000000000000, 1), (0x7f, 1), (0, 1)]
    for cf in [false, true] do
      for (a, b) in pairs do
        cases := cases ++ [{
          label := s!"carry-{hexU64 a}-{hexU64 b}-cf{cf}"
          args := match o.form with
            | .MR | .RM => [.reg .rax, .reg .rbx]
            | .MI => [.reg .rax, .imm 1]
            | .MI8 => [.reg .rax, .imm 0xffffffffffffffff]
            | _ => [.reg .rax, .reg .rbx]
          gprs := gprDefaults [(.rax, a), (.rbx, b)]
          mem := memAll
          flags := { carry := some cf, zero := some false, sign := some false, overflow := some false }
        }]
  | .adcx | .adox =>
    for cf in [false, true] do
      for of_ in [false, true] do
        for (a, b) in ([(0, 0), (0xffffffff, 0xffffffff), (0xffffffffffffffff, 0xffffffffffffffff), (0x7fffffff, 1)] : List (Word × Word)) do
          cases := cases ++ [{
            label := s!"adx-{hexU64 a}-{hexU64 b}-cf{cf}-of{of_}"
            args := [.reg .rax, .reg .rbx]
            gprs := gprDefaults [(.rax, a), (.rbx, b)]
            mem := memAll
            flags := { carry := some cf, zero := some true, sign := some true, overflow := some of_ }
          }]
  | .shl | .shr | .sar | .rol | .ror =>
    let counts : List Word := [0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 65]
    for c in counts do
      for v in [0x8000000000000001, 0x7fffffffffffffff, 0xffffffffffffffff, 0x0000000000000080] do
        cases := cases ++ [{
          label := s!"shift-{c}-{hexU64 v}"
          args := match o.form with
            | .MI => [.reg .rax, .imm c]
            | _ => [.reg .rax]
          gprs := gprDefaults [(.rax, v), (.rcx, c)]
          mem := memAll
          flags := { carry := some true, zero := some false, sign := some true, overflow := some true }
        }]
  | .shlx | .shrx | .sarx =>
    for c in ([0, 1, 31, 32, 63, 64] : List Word) do
      cases := cases ++ [{
        label := s!"vexshift-{c}"
        args := [.reg .rax, .reg .rbx, .reg .rcx]
        gprs := gprDefaults [(.rbx, 0x8000000080000001), (.rcx, c)]
        mem := memAll
        flags := { carry := some true, zero := some true, sign := some false, overflow := some true }
      }]
  | .mulx =>
    for (d, f) in ([(0, 0), (0xffffffff, 0xffffffff), (0xffffffffffffffff, 0xffffffffffffffff), (0x123456789abcdef0, 0xfedcba9876543210)] : List (Word × Word)) do
      cases := cases ++ [{
        label := s!"mulx-{hexU64 d}-{hexU64 f}"
        args := [.reg .rbx, .reg .rax, .reg .rcx]
        gprs := gprDefaults [(.rdx, d), (.rcx, f)]
        mem := memAll
        flags := { carry := some true, zero := some false, sign := some true, overflow := some false }
      }]
      cases := cases ++ [{
        label := s!"mulx-alias-{hexU64 d}-{hexU64 f}"
        args := [.reg .r8, .reg .r8, .reg .rcx]
        gprs := gprDefaults [(.rdx, d), (.rcx, f)]
        mem := memAll
        flags := { carry := some false, zero := some true, sign := some false, overflow := some true }
      }]
  | .lzcnt | .tzcnt | .popcnt | .bsr =>
    for v in sampleValsForWidth o.w do
      cases := cases ++ [{
        label := s!"bit-{hexU64 v}"
        args := [.reg .rax, .reg .rbx]
        gprs := gprDefaults [(.rax, 0xdeadbeefdeadbeef), (.rbx, v)]
        mem := memAll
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
        gprs := gprDefaults [(.rbx, d), (.rax, lo), (.rdx, hi)]
        mem := memAll
      }]
  | .div =>
    let pairs : List (Word × Word × Word) := [
      (3, 10, 0), (0, 10, 0), (1, 0, 1), (0xffffffffffffffff, 0xfffffffffffffffe, 0xfffffffffffffffe)
    ]
    for (d, lo, hi) in pairs do
      cases := cases ++ [{
        label := s!"div-{hexU64 hi}:{hexU64 lo}/{hexU64 d}"
        args := [.reg .rbx]
        gprs := gprDefaults [(.rbx, d), (.rax, lo), (.rdx, hi)]
        mem := memAll
      }]
  | .cdq | .cqo =>
    for v in [0, 0x7fffffff, 0x80000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff] do
      cases := cases ++ [{
        label := s!"sext-{hexU64 v}"
        args := []
        gprs := gprDefaults [(.rax, v), (.rdx, 0x5555555555555555)]
        mem := memAll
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
              gprs := gprDefaults [(.rax, 0xaaaa111122223333), (.rbx, 0xbbbb444455556666)]
              mem := memAll
              flags := { carry := some cf, zero := some zf, sign := some sf, overflow := some of_ }
            }]
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc =>
    let s : Vec128 := BitVec.ofNat 128 0x3243f6a8885a308d313198a2e0370734
    let k : Vec128 := BitVec.ofNat 128 0x2b7e151628aed2a6abf7158809cf4f3c
    cases := cases ++ [{
      label := "fips197-vec"
      args := [.xmm .xmm0, .xmm .xmm1]
      gprs := gprDefaults []
      xmms := xmmDefaults [(.xmm0, s), (.xmm1, k)]
      mem := memAll
    }]
  | .aeskeygenassist =>
    let k : Vec128 := BitVec.ofNat 128 0x2b7e151628aed2a6abf7158809cf4f3c
    for rc in ([0x01, 0x02, 0x1b, 0x36, 0xffffffffffffff80] : List Word) do
      cases := cases ++ [{
        label := s!"rcon-{hexU64 rc}"
        args := [.xmm .xmm0, .xmm .xmm1, .imm rc]
        gprs := gprDefaults []
        xmms := xmmDefaults [(.xmm1, k)]
        mem := memAll
      }]
  | .pshufb =>
    let data : Vec128 := BitVec.ofNat 128 0x0f0e0d0c0b0a09080706050403020100
    let mask : Vec128 := BitVec.ofNat 128 0x80ff0010_7f0e0d0c_81030201_000f0708
    cases := cases ++ [{
      label := "pshufb-msb-zero"
      args := [.xmm .xmm0, .xmm .xmm1]
      gprs := gprDefaults []
      xmms := xmmDefaults [(.xmm0, data), (.xmm1, mask)]
      mem := memAll
    }]
  | .bswap =>
    for v in [0x0123456789abcdef, 0x00ff00ff00000001] do
      cases := cases ++ [{
        label := s!"bswap-{hexU64 v}"
        args := [.reg .rax]
        gprs := gprDefaults [(.rax, v)]
        mem := memAll
      }]
  | .imul =>
    for (a, b) in ([(0, 0), (0x7fffffff, 2), (0x80000000, 0xffffffff), (0x7fffffffffffffff, 2), (0xffffffffffffffff, 0xffffffffffffffff)] : List (Word × Word)) do
      cases := cases ++ [{
        label := s!"imul-{hexU64 a}-{hexU64 b}"
        args := match o.form with
          | .RM => [.reg .rax, .reg .rbx]
          | .RMI8 => [.reg .rax, .reg .rbx, .imm 0xfffffffffffffffe]
          | _ => [.reg .rax, .reg .rbx, .imm (if o.w == .w16 then 0x1002 else 0x10002)]
        gprs := gprDefaults [(.rax, a), (.rbx, b)]
        mem := memAll
      }]
  | .mul =>
    for (a, b) in ([(0, 0), (0xffffffff, 0xffffffff), (0xffffffffffffffff, 2), (0xffffffffffffffff, 0xffffffffffffffff)] : List (Word × Word)) do
      cases := cases ++ [{
        label := s!"mul-{hexU64 a}-{hexU64 b}"
        args := [.reg .rbx]
        gprs := gprDefaults [(.rax, a), (.rbx, b)]
        mem := memAll
      }]
  | .movdqu =>
    let unaligned : MemAddr := { base := some .r14, displacement := 3 }
    cases := cases ++ [{
      label := "movdqu-unaligned"
      args := if o.form == .RM then [.xmm .xmm0, .mem unaligned] else [.mem unaligned, .xmm .xmm0]
      gprs := gprDefaults []
      xmms := xmmDefaults []
      mem := memAll
    }]
  | .paddb | .psubb | .paddd | .psubd | .paddq | .pcmpeqb | .pcmpeqd | .pxor | .por | .pand | .punpckldq | .punpckhdq =>
    let allFF : Vec128 := BitVec.ofNat 128 ((2 ^ 128) - 1)
    let ones : Vec128 := BitVec.ofNat 128 0x01010101010101010101010101010101
    let pat : Vec128 := BitVec.ofNat 128 0xff00000000000001_00ff807f7f800100
    for (x, y) in [(allFF, ones), (0, ones), (pat, pat), (pat, allFF)] do
      cases := cases ++ [{
        label := "vec-edge"
        args := [.xmm .xmm0, .xmm .xmm1]
        gprs := gprDefaults []
        xmms := xmmDefaults [(.xmm0, x), (.xmm1, y)]
        mem := memAll
      }]
  | .pmovmskb =>
    let allMsb : Vec128 := BitVec.ofNat 128 0x80808080808080808080808080808080
    let altMsb : Vec128 := BitVec.ofNat 128 0x807f00ff807f00ff00807f01ff00807f
    for v in [0, allMsb, altMsb] do
      cases := cases ++ [{
        label := "pmovmskb-edge"
        args := [.reg .rax, .xmm .xmm0]
        gprs := gprDefaults [(.rax, 0xffffffffffffffff)]
        xmms := xmmDefaults [(.xmm0, v)]
        mem := memAll
      }]
  | .pclmulqdq =>
    let a : Vec128 := BitVec.ofNat 128 0xffffffffffffffff_8000000000000001
    let b : Vec128 := BitVec.ofNat 128 0xffffffffffffffff_0123456789abcdef
    for imm in ([0x00, 0x01, 0x10, 0x11, 0x7f, 0xfffffffffffffffe] : List Word) do
      cases := cases ++ [{
        label := s!"pclmul-edge-{hexU64 imm}"
        args := [.xmm .xmm0, .xmm .xmm1, .imm imm]
        gprs := gprDefaults []
        xmms := xmmDefaults [(.xmm0, a), (.xmm1, b)]
        mem := memAll
      }]
  | .neg =>
    for v in sampleValsForWidth o.w do
      cases := cases ++ [{
        label := s!"neg-{hexU64 v}"
        args := [.reg .rax]
        gprs := gprDefaults [(.rax, v)]
        mem := memAll
      }]
  | _ => pure ()
  return cases

private def toOracleFlags (f : ByteEval.Flags) : X86.Flags :=
  { cf := f.carry.getD false
    pf := false
    af := false
    zf := f.zero.getD false
    sf := f.sign.getD false
    of := f.overflow.getD false
    df := false }

private def statusPriority : RowStatus → Nat
  | .matchExact => 0
  | .matchRefined => 1
  | .oracleUnsupported => 2
  | .oracleStuck => 3
  | .encodeMismatch => 4
  | .decodeMismatch => 5
  | .faultMismatch => 6
  | .flagMismatch => 7
  | .valueMismatch => 8

private def bumpStatus (cur next : RowStatus) : RowStatus :=
  if statusPriority next > statusPriority cur then next else cur

private def compareFlags (ix : ByteEval.Flags) (ora : OptFlags) : Option (Bool × String) :=
  -- Returns none if exact match, some (true, msg) if IxCC is undefined where oracle is defined (refined),
  -- or some (false, msg) if hard mismatch.
  let checkOne (_name : String) (a b : Option Bool) : Nat :=
    match a, b with
    | some x, some y => if x == y then 0 else 2
    | some _, none => 2
    | none, some _ => 1
    | none, none => 0
  let scores := [
    checkOne "CF" ix.carry ora.cf,
    checkOne "ZF" ix.zero ora.zf,
    checkOne "SF" ix.sign ora.sf,
    checkOne "OF" ix.overflow ora.of
  ]
  if scores.contains 2 then
    some (false, s!"ix=({fmtIxFlags ix}) vs ora=({fmtOraFlags ora})")
  else if scores.contains 1 then
    some (true, s!"ix=({fmtIxFlags ix}) vs ora=({fmtOraFlags ora})")
  else
    none

private def compareExecOk (ixRes : ByteEval.State) (ora0 ora1 : X86.Regs) (oraMem0' : FlatMem)
    (existingRefinedFlag : Bool) : RowStatus × List (String × String × String) := Id.run do
  let mut st := RowStatus.matchExact
  let mut ds : List (String × String × String) := []
  let oraRip : Word := UInt64.ofNat ora0.rip.toNat
  if ixRes.rip != oraRip then
    st := bumpStatus st .valueMismatch
    ds := ds ++ [("rip", hexU64 ixRes.rip, hexU64 oraRip)]

  for r in allGprs do
    let og := toOracleGpr r
    let v0 := ora0.gpr.get og
    let v1 := ora1.gpr.get og
    let ixV := ixRes.core.readReg r
    if v0 != v1 then
      st := bumpStatus st .matchRefined
      ds := ds ++ [(s!"gpr-undef({gprName r})", hexU64 ixV,
        s!"undef({hexU64 (UInt64.ofNat v0.toNat)}/{hexU64 (UInt64.ofNat v1.toNat)})")]
    else
      let oraV : Word := UInt64.ofNat v0.toNat
      if ixV != oraV then
        st := bumpStatus st .valueMismatch
        ds := ds ++ [(s!"gpr({gprName r})", hexU64 ixV, hexU64 oraV)]

  for x in allXmms do
    let ov := toOracleVReg x
    let ixV := ixRes.core.readXmm x
    let oraV : BitVec 128 := X86.Bits.zext 128 (ora0.vec.get ov)
    if ixV != oraV then
      st := bumpStatus st .valueMismatch
      ds := ds ++ [(s!"xmm({reprStr x})", hexU128 ixV, hexU128 oraV)]

  let addrs := (List.range dataLen).map (dataBase.toNat + ·) ++
    (List.range 128).map (stackLo.toNat + ·)
  for addr in addrs do
    let ixByte := ixRes.core.memory.bytes (UInt64.ofNat addr)
    let oraByte := UInt8.ofNat (oraMem0'.bytes.get addr).toNat
    if ixByte != oraByte then
      st := bumpStatus st .valueMismatch
      ds := ds ++ [(s!"mem({hexU64 (UInt64.ofNat addr)})", s!"0x{hexByte ixByte}", s!"0x{hexByte oraByte}")]

  let oraFlags := mergeFlags ora0.flags ora1.flags
  match compareFlags ixRes.flags oraFlags with
  | none => pure ()
  | some (true, _) =>
    st := bumpStatus st .matchRefined
    if !existingRefinedFlag then
      ds := ds ++ [("flag-refined", fmtIxFlags ixRes.flags, fmtOraFlags oraFlags)]
  | some (false, _) =>
    st := bumpStatus st .flagMismatch
    ds := ds ++ [("flag", fmtIxFlags ixRes.flags, fmtOraFlags oraFlags)]
  return (st, ds)

private def isBsrZeroInput (o : Op) (args : List Arg) (gprs : List (GPR × Word)) (initMem : Memory) : Bool :=
  match o.mn, args with
  | .bsr, [_, .reg srcReg] =>
    let v := (gprs.find? (·.1 == srcReg)).map (·.2) |>.getD 0
    o.w.truncate v == 0
  | .bsr, [_, .mem addr] =>
    let gprVal (r : GPR) : Word := (gprs.find? (·.1 == r)).map (·.2) |>.getD 0
    let base := addr.base.map gprVal |>.getD 0
    let idx := addr.index.map (fun r => gprVal r.gpr * addr.scale.word) |>.getD 0
    let eff := base + idx + signExtend32 addr.displacement
    o.w.truncate (initMem.read o.w eff) == 0
  | _, _ => false

private def bsrDstReg? (args : List Arg) : Option GPR :=
  match args with
  | [.reg dst, _] => some dst
  | _ => none

private def compareExec (bsrZero : Bool) (bsrDst : Option GPR) (expectedRip : Word) (initMem : Memory)
    (ixOut : Except ByteEval.Fault ByteEval.State)
    (oraOut0 oraOut1 : OracleOutcome) (existingRefinedFlag : Bool) :
    RowStatus × List (String × String × String) :=
  match oraOut0 with
  | .stuck s => (.oracleStuck, [("oracle-stuck", "ok/fault", s!"stuck: {s}")])
  | .fault actualEx =>
    match ixOut with
    | .error ixFault =>
      let expectedEx := match ixFault with
        | .divideError => "#DE"
        | _ => reprStr ixFault
      if expectedEx != actualEx then
        (.faultMismatch, [("fault-kind", expectedEx, actualEx)])
      else
        (.matchExact, [])
    | .ok _ => (.faultMismatch, [("ok-vs-fault", "ok", s!"fault({actualEx})")])
  | .ok ora0 oraMem0' _ =>
    match oraOut1 with
    | .stuck s => (.oracleStuck, [("oracle-stuck", "ok/fault", s!"stuck: {s}")])
    | .fault actualEx => (.faultMismatch, [("fault-pass1", "ok", s!"fault({actualEx})")])
    | .ok ora1 _ _ =>
      match ixOut with
      | .error (.undefinedCondition .eq) =>
        let oraRip : Word := UInt64.ofNat ora0.rip.toNat
        let oraFlags := mergeFlags ora0.flags ora1.flags
        let memUnchanged :=
          ((List.range dataLen).map (dataBase.toNat + ·) ++
            (List.range 128).map (stackLo.toNat + ·)).all fun addr =>
              UInt8.ofNat (oraMem0'.bytes.get addr).toNat == initMem.bytes (UInt64.ofNat addr)
        if bsrZero && oraFlags.zf == some true && oraRip == expectedRip && memUnchanged then
          let dstInfo := match bsrDst with
            | some d =>
              let og := toOracleGpr d
              s!"dst({gprName d})=undef({hexU64 (UInt64.ofNat (ora0.gpr.get og).toNat)}/{hexU64 (UInt64.ofNat (ora1.gpr.get og).toNat)})"
            | none => "dst=undef"
          (.matchRefined, [("bsr-zero-ub-refined", "fault(undefinedCondition eq) [bsrSafe]",
            s!"ok ZF=1 {dstInfo} ({fmtOraFlags oraFlags})")])
        else
          (.faultMismatch, [("fault-vs-ok", "fault(undefinedCondition eq)", "ok")])
      | .error ixFault => (.faultMismatch, [("fault-vs-ok", s!"fault({reprStr ixFault})", "ok")])
      | .ok ixRes => compareExecOk ixRes ora0 ora1 oraMem0' existingRefinedFlag

private def pushDiff (diffs : Array Discrepancy) (kind caseLabel bytesHex exp act : String) : Array Discrepancy :=
  if diffs.size < 16 then
    diffs.push {
      kind
      caseLabel
      bytesHex
      expected := CappedText.mkCap exp
      actual := CappedText.mkCap act
    }
  else diffs

private def testRow (rowIdx : Nat) (o : Op) : RowResult := Id.run do
  let d := desc o
  let mn := d.mnemonic
  let isUnmapped := unmappedSailMnemonics.contains mn
  let cases := buildCases o
  let mut encOk := true
  let mut ixDecOk := true
  let mut oraDecOk := true
  let mut oraEncOk := true
  let mut status := RowStatus.matchExact
  let mut diffs : Array Discrepancy := #[]

  for tc in cases do
    let bsBA := Encode.encodeOp o tc.args
    let bsList := bsBA.data.toList
    let bsHex := hexBytes bsList
    let oraBytes := bsList.map fun b => BitVec.ofNat 8 b.toNat

    let ixDec := Decode.decodeAt bsBA 0
    let ixDecoded? := match ixDec with
      | some dec =>
        if dec.length == bsBA.size && dec.operation == Decode.Operation.op o tc.args then
          some dec
        else
          none
      | none => none
    let some ixDecoded := ixDecoded?
      | ixDecOk := false
        status := bumpStatus status .decodeMismatch
        diffs := pushDiff diffs "ixcc-decode" tc.label bsHex
          s!"op={mn} args={reprStr tc.args} len={bsBA.size}"
          s!"{reprStr ixDec}"
        continue

    match decodeBytes oraBytes with
    | none =>
      oraDecOk := false
      status := bumpStatus status .oracleUnsupported
      diffs := pushDiff diffs "oracle-decode" tc.label bsHex
        s!"{mn} ({bsHex})"
        "decode returned none/invalid"
      continue
    | some (oraInstr, consumed, notes) =>
      if consumed != bsList.length then
        oraDecOk := false
        status := bumpStatus status .decodeMismatch
        diffs := pushDiff diffs "oracle-decode-len" tc.label bsHex
          s!"len={bsList.length}"
          s!"len={consumed} notes={notes}"
        continue
      if !notes.isEmpty then
        status := bumpStatus status .matchRefined
        diffs := pushDiff diffs "oracle-decode-note" tc.label bsHex
          "strict decode"
          s!"notes={notes}"

      match X86.encode oracleDialect oraInstr with
      | none =>
        oraEncOk := false
        status := bumpStatus status .encodeMismatch
        diffs := pushDiff diffs "oracle-reencode" tc.label bsHex
          s!"enc={bsHex}"
          "X86.encode returned none"
      | some reBytes =>
        match decodeBytes reBytes with
        | none =>
          oraEncOk := false
          status := bumpStatus status .encodeMismatch
          diffs := pushDiff diffs "oracle-reencode-decode" tc.label bsHex
            s!"enc={bsHex}"
            s!"reBytes={hexBytes (reBytes.map (UInt8.ofNat ∘ BitVec.toNat))} failed decode"
        | some (_, reLen, _) =>
          if reLen != reBytes.length then
            oraEncOk := false
            status := bumpStatus status .encodeMismatch
            diffs := pushDiff diffs "oracle-reencode-len" tc.label bsHex
              s!"len={reBytes.length}"
              s!"decoded len={reLen}"

      let gprsFull : List (GPR × Word) := gprDefaults tc.gprs
      let xmmsFull : List (XMM × Vec128) := xmmDefaults tc.xmms
      let ixRegs : Registers := gprsFull.foldl (fun rs p => rs.set p.1 p.2) Registers.zero
      let ixXmms : XMMRegisters := xmmsFull.foldl (fun xs p => xs.set p.1 p.2) XMMRegisters.zero
      let ixCore : Core := { registers := ixRegs, xmms := ixXmms, memory := initialIxMem tc.mem }
      let ixState : ByteEval.State := { core := ixCore, rip := textBase, flags := tc.flags }
      let ixOut := ByteEval.execute ixDecoded ixState

      let oraGprs : List (X86.Gpr × X86.Bits 64) :=
        gprsFull.map fun p => (toOracleGpr p.1, BitVec.ofNat 64 p.2.toNat)
      let oraXmms : List (X86.VReg × X86.Bits 128) :=
        xmmsFull.map fun p => (toOracleVReg p.1, p.2)
      let oraStart := initialRegs (BitVec.ofNat 64 textBase.toNat) (BitVec.ofNat 64 (stackTop - 16).toNat)
        (toOracleFlags tc.flags) oraGprs oraXmms
      let oraNextRip : BitVec 64 := BitVec.ofNat 64 (textBase.toNat + bsList.length)
      let oraMem0 := initialOraMem tc.mem
      let oraOut0 := execInstr oraInstr oraStart oraNextRip oraMem0 false
      let oraOut1 := execInstr oraInstr oraStart oraNextRip oraMem0 true

      let bsrZero := isBsrZeroInput o tc.args gprsFull ixCore.memory
      let expectedRip : Word := textBase + UInt64.ofNat bsList.length
      let (caseSt, caseDiffs) := compareExec bsrZero (bsrDstReg? tc.args) expectedRip ixCore.memory
        ixOut oraOut0 oraOut1 (diffs.any (·.kind == "flag-refined"))
      status := bumpStatus status caseSt
      for (k, exp, act) in caseDiffs do
        diffs := pushDiff diffs k tc.label bsHex exp act

  return {
    rowIndex := rowIdx
    mnemonic := mn
    width := widthName o.w
    form := formName o.form
    src := widthName o.src
    isaTier := tierName o.isaTier
    isUnmappedSail := isUnmapped
    casesRun := cases.length
    encodeOk := encOk
    ixccDecodeOk := ixDecOk
    oracleDecodeOk := oraDecOk
    oracleReencodeOk := oraEncOk
    status
    discrepancies := diffs
  }

def runAll : DiffReport := Id.run do
  let mut rows : Array RowResult := Array.mkEmpty Op.rows.length
  let mut idx := 0
  let mut unmapped := 0
  let mut exact := 0
  let mut refined := 0
  let mut valM := 0
  let mut flgM := 0
  let mut fltM := 0
  let mut decM := 0
  let mut encM := 0
  let mut stk := 0
  let mut unsup := 0
  for o in Op.rows do
    let r := testRow idx o
    if r.isUnmappedSail then unmapped := unmapped + 1
    match r.status with
    | .matchExact => exact := exact + 1
    | .matchRefined => refined := refined + 1
    | .valueMismatch => valM := valM + 1
    | .flagMismatch => flgM := flgM + 1
    | .faultMismatch => fltM := fltM + 1
    | .decodeMismatch => decM := decM + 1
    | .encodeMismatch => encM := encM + 1
    | .oracleStuck => stk := stk + 1
    | .oracleUnsupported => unsup := unsup + 1
    rows := rows.push r
    idx := idx + 1
  return {
    totalRows := rows.size
    unmappedSailRows := unmapped
    exactRows := exact
    refinedRows := refined
    valueMismatchRows := valM
    flagMismatchRows := flgM
    faultMismatchRows := fltM
    decodeMismatchRows := decM
    encodeMismatchRows := encM
    oracleStuckRows := stk
    oracleUnsupportedRows := unsup
    rows
  }

private def parseOutPath : List String → Except String (Option System.FilePath)
  | [] => .ok none
  | ["--ixon", p] => .ok (some p)
  | other => .error s!"unexpected args: {other} (usage: x86-model-diff [--ixon <path>])"

end X86ModelDiff

def main (args : List String) : IO UInt32 := do
  let outPath ← match X86ModelDiff.parseOutPath args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln e
      return 2
  let report := X86ModelDiff.runAll
  match X86ModelDiff.Codec.selfTest report with
  | .ok () => pure ()
  | .error e =>
    IO.eprintln s!"IxON codec self-test failed: {e}"
    return 1
  if let some p := outPath then
    let encoded := X86ModelDiff.Codec.encodeReport report
    IO.FS.writeBinFile p encoded
  IO.println (X86ModelDiff.renderText report)
  IO.println ""
  IO.println s!"IxON E9 0F 00 06 codec self-test passed ({(X86ModelDiff.Codec.encodeReport report).size} bytes)."
  return 0
