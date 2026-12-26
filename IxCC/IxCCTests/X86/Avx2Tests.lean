import IxCC.X86.Avx2.LowerVec
import IxCC.X86.Exe.Write
import IxCCTests.GuardRunner

/-!
# Test Suite for Certified 256-bit AVX2 ISA (`IxCCTests.X86.Avx2Tests`)

Verifies:
1. **Compile-time `#guard`s**:
   - VEX 2-byte (`C5`) and 3-byte (`C4`) encoding & independent decoding round-trip across
     all 30 `Avx2Instr` forms, all 16 registers `ymm0..ymm15`, and canonical `MemAddr` forms
     (base, disp8, disp32, SIB index/scale, `rsp`/`rbp`/`r12`/`r13` ModRM/SIB edge cases).
   - Exact lane-wise semantics (`vpaddd`, `vpaddq`, `vpsubd`, `vpxor`, `vpand`, `vpor`,
     `vpslld`/`vpsrld`/`vpsllq`/`vpsrlq` including out-of-range shift zeroing, 8-lane
     `rotl32`, `vpshufd`, `vpshufb` with bit-7 zeroing & in-lane isolation, `vperm2i128`
     with bit-3 zeroing & cross-lane swaps, `vpbroadcastd`, `vzeroupper` SSE2 lower-128
     preservation, and `vmovdqa` unaligned `#GP(0)` fault).
2. **Runtime `objdump` disassembly cross-check**:
   - Encodes all 22 core integer `Avx2Instr` forms (plus 8 byte/`u16` forms in `Ix10IsaTests`) across `ymm0..ymm15` and checks GNU `objdump`
     disassembly (`objdump -D -b binary -m i386:x86-64 -M intel`) reports zero `(bad)`
     instructions and the exact expected Intel-syntax mnemonics & operands.
3. **Live x86-64 AVX2 hardware silicon differential test**:
   - Emits a standalone zero-libc static ELF64 binary (`Exe.planFor` + `Exe.assembleFor`)
     executing our `Avx2.encodeSeq` kernel across all 22 instruction forms on real x86-64
     AVX2 silicon and verifies all 480 output bytes match `Avx2State.run` bit-for-bit, plus
     a live unaligned `vmovdqa` `#GP(0)` negative hardware control (`SIGSEGV`).
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.X86.Avx2Tests

open IxCC.X86
open IxCC.X86.Avx2

/-! ## Helper Constructors -/

private def memBase (b : GPR) (disp : UInt32 := 0) : MemAddr :=
  { base := some b, displacement := disp }

private def memSib (b : GPR) (idx : IndexReg) (sc : Scale) (disp : UInt32 := 0) : MemAddr :=
  { base := some b, index := some idx, scale := sc, displacement := disp }

private def sampleVecA : Vec256 :=
  ofLanes32 fun i =>
    match i.val with
    | 0 => 0x01234567
    | 1 => 0x89ABCDEF
    | 2 => 0xFEDCBA98
    | 3 => 0x76543210
    | 4 => 0xDEADBEEF
    | 5 => 0xCAFEBABE
    | 6 => 0x13579BDF
    | _ => 0x2468ACE0

private def sampleVecB : Vec256 :=
  ofLanes32 fun i =>
    match i.val with
    | 0 => 0xFFFFFFFF
    | 1 => 0x00000001
    | 2 => 0x11223344
    | 3 => 0x55667788
    | 4 => 0x99AABBCC
    | 5 => 0xDDEEFF00
    | 6 => 0xA5A5A5A5
    | _ => 0x5A5A5A5A

private def sampleShufCtrl : Vec256 :=
  ofLanes8 fun i =>
    if i.val == 3 || i.val == 19 then
      0x80 -- bit 7 set: must zero destination byte
    else
      UInt8.ofNat ((15 - (i.val % 16)) % 16)

/-! ## 1. Compile-Time `#guard` Tests: VEX 2-byte (`C5`) & 3-byte (`C4`) Round-Trip -/

private def roundTripOk (i : Avx2Instr) : Bool :=
  decode (encode i ++ [0x90, 0xCC]) == some (i, [0x90, 0xCC])

-- Verify 2-byte `C5` VEX prefix is chosen whenever `map = 0F`, `W = 0`, `X = 0`, `B = 0`
private def _guard_1 (_ : Unit) : Bool :=
  (encode (.vpaddd .ymm0 .ymm1 .ymm2)).head? == some 0xC5
private def _guard_2 (_ : Unit) : Bool :=
  (encode (.vpaddd .ymm9 .ymm12 .ymm3)).head? == some 0xC5
private def _guard_3 (_ : Unit) : Bool :=
  (encode .vzeroupper) == [0xC5, 0xF8, 0x77]

-- Verify 3-byte `C4` VEX prefix is chosen when `B = 1` (`src2 ≥ ymm8`), `X = 1`, or `map ≠ 0F`
private def _guard_4 (_ : Unit) : Bool :=
  (encode (.vpaddd .ymm0 .ymm1 .ymm8)).head? == some 0xC4
private def _guard_5 (_ : Unit) : Bool :=
  (encode (.vpshufb .ymm0 .ymm1 .ymm2)).head? == some 0xC4
private def _guard_6 (_ : Unit) : Bool :=
  (encode (.vperm2i128 .ymm0 .ymm1 .ymm2 0x21)).head? == some 0xC4
private def _guard_7 (_ : Unit) : Bool :=
  (encode (.vpbroadcastdRR .ymm0 .ymm1)).head? == some 0xC4
private def _guard_8 (_ : Unit) : Bool :=
  (encode (.vmovdquLoad .ymm0 (memBase .r8 32))).head? == some 0xC4
private def _guard_9 (_ : Unit) : Bool :=
  (encode (.vmovdquLoad .ymm0 (memSib .rax .r9 .four 64))).head? == some 0xC4

-- Round-trip across all 22 instruction forms (low & high registers, SIB/disp8/disp32)
private def coreInstrSamples : List Avx2Instr :=
  [ .vmovdquRR .ymm0 .ymm1,
    .vmovdquRR .ymm15 .ymm8,
    .vmovdquLoad .ymm2 (memBase .rdi 0),
    .vmovdquLoad .ymm11 (memBase .r12 64),
    .vmovdquLoad .ymm14 (memSib .r13 .r15 .eight 0x1234),
    .vmovdquStore (memBase .rsi 32) .ymm3,
    .vmovdquStore (memBase .rsp 128) .ymm12,
    .vmovdqaRR .ymm4 .ymm5,
    .vmovdqaRR .ymm13 .ymm14,
    .vmovdqaLoad .ymm6 (memBase .rbp 0),
    .vmovdqaLoad .ymm9 (memBase .r14 0x400),
    .vmovdqaStore (memBase .rbx 96) .ymm7,
    .vmovdqaStore (memSib .rsi .rcx .four 32) .ymm15,
    .vpaddd .ymm0 .ymm1 .ymm2,
    .vpaddd .ymm15 .ymm14 .ymm13,
    .vpaddq .ymm3 .ymm4 .ymm5,
    .vpaddq .ymm12 .ymm8 .ymm11,
    .vpsubd .ymm6 .ymm7 .ymm0,
    .vpsubd .ymm10 .ymm15 .ymm9,
    .vpxor .ymm1 .ymm2 .ymm3,
    .vpxor .ymm8 .ymm8 .ymm8,
    .vpand .ymm4 .ymm5 .ymm6,
    .vpand .ymm14 .ymm3 .ymm15,
    .vpor .ymm7 .ymm0 .ymm1,
    .vpor .ymm11 .ymm12 .ymm13,
    .vpslldImm .ymm2 .ymm3 7,
    .vpslldImm .ymm14 .ymm9 31,
    .vpsrldImm .ymm4 .ymm5 25,
    .vpsrldImm .ymm15 .ymm10 32,
    .vpsllqImm .ymm6 .ymm7 13,
    .vpsllqImm .ymm8 .ymm15 63,
    .vpsrlqImm .ymm0 .ymm1 51,
    .vpsrlqImm .ymm13 .ymm11 64,
    .vpshufd .ymm2 .ymm3 0xB1,
    .vpshufd .ymm15 .ymm8 0xE4,
    .vpshufb .ymm4 .ymm5 .ymm6,
    .vpshufb .ymm12 .ymm13 .ymm14,
    .vperm2i128 .ymm7 .ymm0 .ymm1 0x21,
    .vperm2i128 .ymm15 .ymm9 .ymm10 0x83,
    .vzeroupper,
    .vpbroadcastdRR .ymm2 .ymm3,
    .vpbroadcastdRR .ymm14 .ymm15,
    .vpbroadcastdMem .ymm5 (memBase .rdi 4),
    .vpbroadcastdMem .ymm13 (memSib .r8 .r11 .two 12) ]

private def _guard_10 (_ : Unit) : Bool :=
  coreInstrSamples.all roundTripOk

-- All 16 registers `ymm0..ymm15` in dst, src1, src2 positions
private def _guard_11 (_ : Unit) : Bool :=
  Ymm.all.all fun r =>
    roundTripOk (.vpaddd r .ymm0 .ymm7) &&
    roundTripOk (.vpaddd .ymm0 r .ymm7) &&
    roundTripOk (.vpaddd .ymm0 .ymm7 r) &&
    roundTripOk (.vpslldImm r .ymm15 5) &&
    roundTripOk (.vpslldImm .ymm15 r 5) &&
    roundTripOk (.vpshufb r r r) &&
    roundTripOk (.vperm2i128 r .ymm3 r 0x31) &&
    roundTripOk (.vpbroadcastdRR r .ymm8) &&
    roundTripOk (.vpbroadcastdRR .ymm8 r)

/-! ## 2. Compile-Time `#guard` Tests: Exact Lane Semantics & Faults -/

-- 8×32-bit wrapping addition (`0x01234567 + 0xFFFFFFFF = 0x01234566`)
private def _guard_12 (_ : Unit) : Bool :=
  lane32 (vec256Add32 sampleVecA sampleVecB) 0 == 0x01234566
private def _guard_13 (_ : Unit) : Bool :=
  lane32 (vec256Add32 sampleVecA sampleVecB) 1 == 0x89ABCDF0
-- 4×64-bit wrapping addition carries across the 32-bit boundary!
private def _guard_14 (_ : Unit) : Bool :=
  lane64 (vec256Add64 sampleVecA sampleVecB) 0 ==
    (lane64 sampleVecA 0 + lane64 sampleVecB 0)
-- 8×32-bit wrapping subtraction
private def _guard_15 (_ : Unit) : Bool :=
  lane32 (vec256Sub32 sampleVecA sampleVecB) 0 == 0x01234568
-- Bitwise self-XOR zeroes all 256 bits
private def _guard_16 (_ : Unit) : Bool :=
  vec256Xor sampleVecA sampleVecA == 0
-- Out-of-range immediate shifts zero all lanes per Intel SDM
private def _guard_17 (_ : Unit) : Bool :=
  vec256Shl32 sampleVecA 32 == 0
private def _guard_18 (_ : Unit) : Bool :=
  vec256Shr32 sampleVecA 32 == 0
private def _guard_19 (_ : Unit) : Bool :=
  vec256Shl64 sampleVecA 64 == 0
private def _guard_20 (_ : Unit) : Bool :=
  vec256Shr64 sampleVecA 64 == 0
-- 8-lane `rotl32(A, 7)` via `vpslld(7)` + `vpsrld(25)` + `vpor`
private def _guard_21 (_ : Unit) : Bool :=
  (List.finRange 8).all fun i =>
    let r := vec256Or (vec256Shl32 sampleVecA 7) (vec256Shr32 sampleVecA 25)
    let x := lane32 sampleVecA i
    lane32 r i == ((x <<< 7) ||| (x >>> 25))
-- `vpshufd` imm `0xB1` swaps adjacent 32-bit lanes within each 128-bit half
private def _guard_22 (_ : Unit) : Bool :=
  lane32 (vec256Shuf32 sampleVecA 0xB1) 0 == lane32 sampleVecA 1
private def _guard_23 (_ : Unit) : Bool :=
  lane32 (vec256Shuf32 sampleVecA 0xB1) 1 == lane32 sampleVecA 0
private def _guard_24 (_ : Unit) : Bool :=
  lane32 (vec256Shuf32 sampleVecA 0xB1) 4 == lane32 sampleVecA 5
private def _guard_25 (_ : Unit) : Bool :=
  lane32 (vec256Shuf32 sampleVecA 0xB1) 5 == lane32 sampleVecA 4
-- `vpshufb`: bit-7 control zeros bytes 3 and 19; other bytes reverse within each 128-bit lane
private def _guard_26 (_ : Unit) : Bool :=
  lane8 (vec256ShufB sampleVecA sampleShufCtrl) 3 == 0
private def _guard_27 (_ : Unit) : Bool :=
  lane8 (vec256ShufB sampleVecA sampleShufCtrl) 19 == 0
private def _guard_28 (_ : Unit) : Bool :=
  lane8 (vec256ShufB sampleVecA sampleShufCtrl) 0 == lane8 sampleVecA 15
private def _guard_29 (_ : Unit) : Bool :=
  lane8 (vec256ShufB sampleVecA sampleShufCtrl) 16 == lane8 sampleVecA 31
-- `vperm2i128`: `0x21` -> `[hi128 A, lo128 B]`; `0x83` -> `[hi128 B, 0]`
private def _guard_30 (_ : Unit) : Bool :=
  lo128 (vec256Perm2i128 sampleVecA sampleVecB 0x21) == hi128 sampleVecA
private def _guard_31 (_ : Unit) : Bool :=
  hi128 (vec256Perm2i128 sampleVecA sampleVecB 0x21) == lo128 sampleVecB
private def _guard_32 (_ : Unit) : Bool :=
  lo128 (vec256Perm2i128 sampleVecA sampleVecB 0x83) == hi128 sampleVecB
private def _guard_33 (_ : Unit) : Bool :=
  hi128 (vec256Perm2i128 sampleVecA sampleVecB 0x83) == 0
-- `vpbroadcastd` replicates lane 0 across all 8 lanes
private def _guard_34 (_ : Unit) : Bool :=
  (List.finRange 8).all fun i =>
    lane32 (vec256Broadcast32 sampleVecB) i == lane32 sampleVecB 0
-- `vzeroupper` preserves lower 128-bit SSE2 lane and zeroes upper 128 bits
private def _guard_35 (_ : Unit) : Bool :=
  lo128 (zeroUpper sampleVecA) == lo128 sampleVecA
private def _guard_36 (_ : Unit) : Bool :=
  hi128 (zeroUpper sampleVecA) == 0

-- Unaligned `vmovdqa` raises `Avx2Fault.unaligned32`
private def unalignedTestState : Avx2State :=
  let core0 : Core := { Core.empty with registers := Registers.zero.set .rdi 0x1001 }
  { core := core0, ymms := YmmRegisters.zero.set .ymm0 sampleVecA }

private def _guard_37 (_ : Unit) : Bool :=
  match Avx2State.execInstr (.vmovdqaLoad .ymm1 (memBase .rdi 0)) unalignedTestState with
    | .error (.unaligned32 0x1001) => true
    | _ => false
private def _guard_38 (_ : Unit) : Bool :=
  match Avx2State.execInstr (.vmovdqaStore (memBase .rdi 0) .ymm0) unalignedTestState with
    | .error (.unaligned32 0x1001) => true
    | _ => false

/-! ## 3. Live `objdump` Disassembly Cross-Check -/

private structure DisasmCase where
  instr : Avx2Instr
  expectSubstrs : List String

private def disasmCases : List DisasmCase :=
  [ { instr := .vmovdquRR .ymm0 .ymm1,
      expectSubstrs := ["vmovdqu", "ymm0,ymm1"] },
    { instr := .vmovdquRR .ymm15 .ymm8,
      expectSubstrs := ["vmovdqu", "ymm15,ymm8"] },
    { instr := .vmovdquLoad .ymm2 (memBase .rdi 32),
      expectSubstrs := ["vmovdqu", "ymm2", "rdi+0x20"] },
    { instr := .vmovdquStore (memBase .rsi 64) .ymm12,
      expectSubstrs := ["vmovdqu", "rsi+0x40", "ymm12"] },
    { instr := .vmovdqaRR .ymm4 .ymm5,
      expectSubstrs := ["vmovdqa", "ymm4,ymm5"] },
    { instr := .vmovdqaLoad .ymm9 (memBase .r12 0),
      expectSubstrs := ["vmovdqa", "ymm9", "r12"] },
    { instr := .vmovdqaStore (memSib .rsi .rcx .four 32) .ymm15,
      expectSubstrs := ["vmovdqa", "rsi+rcx*4+0x20", "ymm15"] },
    { instr := .vpaddd .ymm6 .ymm4 .ymm5,
      expectSubstrs := ["vpaddd", "ymm6,ymm4,ymm5"] },
    { instr := .vpaddd .ymm15 .ymm14 .ymm13,
      expectSubstrs := ["vpaddd", "ymm15,ymm14,ymm13"] },
    { instr := .vpaddq .ymm7 .ymm4 .ymm5,
      expectSubstrs := ["vpaddq", "ymm7,ymm4,ymm5"] },
    { instr := .vpsubd .ymm8 .ymm4 .ymm5,
      expectSubstrs := ["vpsubd", "ymm8,ymm4,ymm5"] },
    { instr := .vpxor .ymm9 .ymm4 .ymm5,
      expectSubstrs := ["vpxor", "ymm9,ymm4,ymm5"] },
    { instr := .vpand .ymm10 .ymm4 .ymm5,
      expectSubstrs := ["vpand", "ymm10,ymm4,ymm5"] },
    { instr := .vpor .ymm11 .ymm4 .ymm5,
      expectSubstrs := ["vpor", "ymm11,ymm4,ymm5"] },
    { instr := .vpslldImm .ymm12 .ymm4 7,
      expectSubstrs := ["vpslld", "ymm12,ymm4,0x7"] },
    { instr := .vpsrldImm .ymm13 .ymm4 25,
      expectSubstrs := ["vpsrld", "ymm13,ymm4,0x19"] },
    { instr := .vpsllqImm .ymm12 .ymm5 13,
      expectSubstrs := ["vpsllq", "ymm12,ymm5,0xd"] },
    { instr := .vpsrlqImm .ymm13 .ymm5 51,
      expectSubstrs := ["vpsrlq", "ymm13,ymm5,0x33"] },
    { instr := .vpshufd .ymm8 .ymm4 0xB1,
      expectSubstrs := ["vpshufd", "ymm8,ymm4,0xb1"] },
    { instr := .vpshufb .ymm9 .ymm4 .ymm2,
      expectSubstrs := ["vpshufb", "ymm9,ymm4,ymm2"] },
    { instr := .vperm2i128 .ymm10 .ymm4 .ymm5 0x21,
      expectSubstrs := ["vperm2i128", "ymm10,ymm4,ymm5,0x21"] },
    { instr := .vzeroupper,
      expectSubstrs := ["vzeroupper"] },
    { instr := .vpbroadcastdRR .ymm12 .ymm5,
      expectSubstrs := ["vpbroadcastd", "ymm12,xmm5"] },
    { instr := .vpbroadcastdMem .ymm13 (memBase .rdi 4),
      expectSubstrs := ["vpbroadcastd", "ymm13", "rdi+0x4"] } ]

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def checkDisasm (tmpDir : System.FilePath) : IO (Except String Nat) := do
  let mut checked := 0
  for idx in List.range disasmCases.length do
    match disasmCases[idx]? with
    | none => pure ()
    | some c =>
        let bytes := encode c.instr
        let binPath := tmpDir / s!"disasm_{idx}.bin"
        IO.FS.writeBinFile binPath ⟨bytes.toArray⟩
        let out ← IO.Process.output {
          cmd := "objdump"
          args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", binPath.toString]
        }
        if out.exitCode != 0 then
          return .error s!"objdump failed (exit {out.exitCode}) on case {idx}: {out.stderr}"
        if containsSubstr out.stdout "(bad)" then
          return .error s!"objdump reported (bad) on case {idx}: {out.stdout}"
        let normOut := out.stdout.toLower
        for sub in c.expectSubstrs do
          if !containsSubstr normOut sub.toLower then
            return .error s!"objdump mismatch on case {idx}: missing '{sub}' in:\n{out.stdout}"
        checked := checked + 1
  return .ok checked

/-! ## 4. Live x86-64 AVX2 Hardware Silicon Differential Execution Test -/

/-- Comprehensive 256-bit AVX2 kernel exercising ALL 22 `Avx2Instr` constructors across
`ymm0..ymm15`, reading 3 input vectors (`vecA`, `vecB`, `shufCtrl`) from `[rdi]` and writing
15 × 32 = 480 result bytes to 32-byte-aligned `[rsi]`. -/
private def hwKernelInstrs : List Avx2Instr :=
  [ .vmovdquLoad .ymm0 (memBase .rdi 0),
    .vmovdquLoad .ymm1 (memBase .rdi 32),
    .vmovdquLoad .ymm2 (memBase .rdi 64),
    -- Round-trip through 32-byte-aligned RW memory (`vmovdqaStore` + `vmovdqaLoad`) and reg-reg moves
    .vmovdqaStore (memBase .rsi 0) .ymm0,
    .vmovdqaLoad .ymm3 (memBase .rsi 0),
    .vmovdqaRR .ymm4 .ymm3,
    .vmovdquRR .ymm5 .ymm1,
    -- Slot 0 (offset 0): `vpaddd`
    .vpaddd .ymm6 .ymm4 .ymm5,
    .vmovdqaStore (memBase .rsi 0) .ymm6,
    -- Slot 1 (offset 32): `vpaddq`
    .vpaddq .ymm7 .ymm4 .ymm5,
    .vmovdqaStore (memBase .rsi 32) .ymm7,
    -- Slot 2 (offset 64): `vpsubd`
    .vpsubd .ymm8 .ymm4 .ymm5,
    .vmovdqaStore (memBase .rsi 64) .ymm8,
    -- Slot 3 (offset 96): `vpxor`
    .vpxor .ymm9 .ymm4 .ymm5,
    .vmovdqaStore (memBase .rsi 96) .ymm9,
    -- Slot 4 (offset 128): `vpand`
    .vpand .ymm10 .ymm4 .ymm5,
    .vmovdqaStore (memBase .rsi 128) .ymm10,
    -- Slot 5 (offset 160): `vpor`
    .vpor .ymm11 .ymm4 .ymm5,
    .vmovdqaStore (memBase .rsi 160) .ymm11,
    -- Slot 6 (offset 192): 8-lane `rotl32(A, 7)` via `vpslld` + `vpsrld` + `vpor` on high regs
    .vpslldImm .ymm12 .ymm4 7,
    .vpsrldImm .ymm13 .ymm4 25,
    .vpor .ymm14 .ymm12 .ymm13,
    .vmovdquStore (memBase .rsi 192) .ymm14,
    -- Slot 7 (offset 224): 4-lane `rotl64(B, 13)` via `vpsllq` + `vpsrlq` + `vpxor`
    .vpsllqImm .ymm12 .ymm5 13,
    .vpsrlqImm .ymm13 .ymm5 51,
    .vpxor .ymm15 .ymm12 .ymm13,
    .vmovdquStore (memBase .rsi 224) .ymm15,
    -- Slot 8 (offset 256): `vpshufd`
    .vpshufd .ymm8 .ymm4 0xB1,
    .vmovdqaStore (memBase .rsi 256) .ymm8,
    -- Slot 9 (offset 288): `vpshufb`
    .vpshufb .ymm9 .ymm4 .ymm2,
    .vmovdqaStore (memBase .rsi 288) .ymm9,
    -- Slot 10 (offset 320): `vperm2i128` cross-lane swap
    .vperm2i128 .ymm10 .ymm4 .ymm5 0x21,
    .vmovdqaStore (memBase .rsi 320) .ymm10,
    -- Slot 11 (offset 352): `vperm2i128` with bit-3 zeroing
    .vperm2i128 .ymm11 .ymm4 .ymm5 0x83,
    .vmovdqaStore (memBase .rsi 352) .ymm11,
    -- Slot 12 (offset 384): `vpbroadcastdRR`
    .vpbroadcastdRR .ymm12 .ymm5,
    .vmovdqaStore (memBase .rsi 384) .ymm12,
    -- Slot 13 (offset 416): `vpbroadcastdMem` from `[rdi + 4]`
    .vpbroadcastdMem .ymm13 (memBase .rdi 4),
    .vmovdqaStore (memBase .rsi 416) .ymm13,
    -- Slot 14 (offset 448): `vzeroupper` zeroes `hi128` of `ymm4` while preserving `lo128`
    .vzeroupper,
    .vmovdqaStore (memBase .rsi 448) .ymm4 ]

private def hwOutBytesLen : Nat := 15 * 32

private def hwInputBytes : ByteArray :=
  ⟨(sampleVecA.toBytes ++ sampleVecB.toBytes ++ sampleShufCtrl.toBytes).toArray⟩

/-- Build a standalone zero-libc static ELF64 executable invoking `kernelBytes ++ [0xC3]`
with `rdi = dataAddr` (input vectors) and `rsi = outAddr` (RW buffer), writing `outLen` bytes
to `stdout` and exiting with status 0. -/
private def buildStandaloneAvx2Elf (kernelBytes : ByteArray) (inData : ByteArray)
    (outAddr : Nat) (outLen : Nat) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Exe.Shell.Instr :=
    .instr (Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let frame : Exe.Frame := {
    data := fun _ => inData
    code := fun dataAddr =>
      { blocks := #[{
          instructions := #[
            movI .rsp 0x601ff0,
            movI .rdi dataAddr,
            movI .rsi outAddr,
            .callExport "avx2_kernel",
            movI .rax 1,
            movI .rdi 1,
            movI .rsi 0x600000,
            movI .rdx outLen,
            .syscall,
            movI .rax 231,
            movI .rdi 0,
            .syscall,
            .ud2
          ],
          terminator := .ret
        }] }
    exports := ["avx2_kernel"]
    segments := [(0x600000, 0x2000)]
  }
  let parts : Exe.ObjectParts := {
    text := kernelBytes ++ ⟨#[0xC3]⟩
    note := ByteArray.empty
    offsets := [("avx2_kernel", 0)]
  }
  match Exe.planFor frame parts with
  | .error e => .error s!"Exe.planFor failed: {e.render}"
  | .ok pl => .ok (Exe.assembleFor frame parts pl)

/-- Run the EXACT same encoded `hwKernelInstrs` bytes through our Lean `Avx2State.run`
machine-code evaluator and extract the 480 output bytes at `0x600000`. -/
private def simulateHwKernel : Except String ByteArray := do
  let codeBytes : ByteArray := encodeSeq hwKernelInstrs
  let inAddr : Word := 0x500000
  let outAddr : Word := 0x600000
  let mem : Memory := {
    bytes := fun a =>
      let off := (a - inAddr).toNat
      if a ≥ inAddr && off < hwInputBytes.size then hwInputBytes.get! off else 0
    readable := fun a =>
      (a ≥ inAddr && (a - inAddr).toNat < hwInputBytes.size) ||
      (a ≥ outAddr && (a - outAddr).toNat < 0x1000)
    writable := fun a =>
      a ≥ outAddr && (a - outAddr).toNat < 0x1000
  }
  let core0 : Core := {
    Core.empty with
    registers := (Registers.zero.set .rdi inAddr).set .rsi outAddr
    memory := mem
  }
  let st0 : Avx2State := { core := core0, ymms := YmmRegisters.zero, rip := 0 }
  match Avx2State.run codeBytes 0 hwKernelInstrs.length st0 with
  | .error f => .error s!"Avx2State.run faulted: {repr f}"
  | .ok st1 =>
      let out := (List.range hwOutBytesLen).map fun i =>
        st1.core.memory.bytes (outAddr + UInt64.ofNat i)
      .ok ⟨out.toArray⟩

private def checkLiveHardware (tmpDir : System.FilePath) : IO (Except String Unit) := do
  let expected ← match simulateHwKernel with
    | .error msg => return .error msg
    | .ok bs => pure bs
  let elfBytes ← match buildStandaloneAvx2Elf (encodeSeq hwKernelInstrs) hwInputBytes 0x600000 hwOutBytesLen with
    | .error msg => return .error msg
    | .ok bs => pure bs
  let elfPath := tmpDir / "avx2_hw_test"
  IO.FS.writeBinFile elfPath elfBytes
  let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", elfPath.toString] }
  if chmodOut.exitCode != 0 then
    return .error s!"chmod failed: {chmodOut.stderr}"
  let child ← IO.Process.spawn {
    cmd := elfPath.toString
    args := #[]
    stdout := .piped
    stderr := .piped
  }
  let actual ← child.stdout.readBinToEnd
  let exitCode ← child.wait
  if exitCode != 0 then
    return .error s!"live AVX2 binary exited with code {exitCode}"
  if actual != expected then
    let mut firstDiff : Option Nat := none
    for i in List.range (min actual.size expected.size) do
      if firstDiff.isNone && actual.get! i != expected.get! i then
        firstDiff := some i
    return .error s!"live AVX2 hardware output mismatch (actual {actual.size}B vs expected {expected.size}B, first diff at byte {repr firstDiff})"
  -- Negative hardware control: `vmovdqa` on unaligned `0x600001` must trigger `#GP(0)` -> SIGSEGV (nonzero exit)
  let badKernel := encodeSeq [.vmovdqaLoad .ymm0 (memBase .rsi 0)]
  let badElf ← match buildStandaloneAvx2Elf badKernel ByteArray.empty 0x600001 0 with
    | .error msg => return .error msg
    | .ok bs => pure bs
  let badPath := tmpDir / "avx2_unaligned_gp"
  IO.FS.writeBinFile badPath badElf
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", badPath.toString] }
  let badOut ← IO.Process.output { cmd := badPath.toString, args := #[] }
  if badOut.exitCode == 0 then
    return .error "negative hardware control failed: unaligned vmovdqa unexpectedly exited 0"
  return .ok ()

-- Verify internal 128→256-bit pairing helpers (`PairBinOp`, `PairShiftOp`, `withZeroUpperExit`).
private def _guard_39 (_ : Unit) : Bool :=
  (PairBinOp.add32.toAvx2 .ymm0 .ymm1 .ymm2) == .vpaddd .ymm0 .ymm1 .ymm2
private def _guard_40 (_ : Unit) : Bool :=
  (PairBinOp.xor.toAvx2 .ymm3 .ymm4 .ymm5) == .vpxor .ymm3 .ymm4 .ymm5
private def _guard_41 (_ : Unit) : Bool :=
  (PairShiftOp.shl32.toAvx2 .ymm6 .ymm7 7) == .vpslldImm .ymm6 .ymm7 7
private def _guard_42 (_ : Unit) : Bool :=
  (withZeroUpperExit [.vpxor .ymm0 .ymm1 .ymm2]).getLast? == some .vzeroupper
private def _guard_43 (_ : Unit) : Bool :=
  lo128 (PairBinOp.add32.eval256 sampleVecA sampleVecB) ==
    lo128 (PairBinOp.add32.eval256 (ofHalves128 (lo128 sampleVecA) 0) (ofHalves128 (lo128 sampleVecB) 0))
private def _guard_44 (_ : Unit) : Bool :=
  hi128 (PairBinOp.add32.eval256 sampleVecA sampleVecB) ==
    hi128 (PairBinOp.add32.eval256 (ofHalves128 0 (hi128 sampleVecA)) (ofHalves128 0 (hi128 sampleVecB)))


/-! ## AVX-512 (`zmm0..zmm31`), EVEX Round-Trip, `BLAKE2b-512` `G` Round & `LowerVec` Tests -/

section Avx512AndLowerVec

open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.LowerVec

private def roundTrip512Ok (i : Avx512Instr) : Bool :=
  i.canonical &&
  (match IxCC.X86.Avx2.Avx512.decode (IxCC.X86.Avx2.Avx512.encode i ++ [0x90, 0xCC]) with
   | some (i', rest) => i' == i && rest == [0x90, 0xCC]
   | none => false)

-- Exact EVEX 4-byte encoding spot-checks (verified against GNU objdump 2.46 Intel syntax).
private def _guard_45 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vmovdqu64RR .zmm1 .zmm31) == [0x62, 0x91, 0xFE, 0x48, 0x6F, 0xCF]
private def _guard_46 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vmovdqu64Load .zmm18 (memBase .rdi 64)) == [0x62, 0xE1, 0xFE, 0x48, 0x6F, 0x57, 0x01]
private def _guard_47 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vmovdqu64Store (memBase .r12 128) .zmm25) == [0x62, 0x41, 0xFE, 0x48, 0x7F, 0x4C, 0x24, 0x02]
private def _guard_48 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vmovdqa64RR .zmm16 .zmm30) == [0x62, 0x81, 0xFD, 0x48, 0x6F, 0xC6]
private def _guard_49 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vmovdqa64Store (memBase .rbp 0) .zmm19) == [0x62, 0xE1, 0xFD, 0x48, 0x7F, 0x5D, 0x00]
private def _guard_50 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpaddq .zmm20 .zmm16 .zmm31) == [0x62, 0x81, 0xFD, 0x40, 0xD4, 0xE7]
private def _guard_51 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpsubq .zmm21 .zmm17 .zmm30) == [0x62, 0x81, 0xF5, 0x40, 0xFB, 0xEE]
private def _guard_52 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpaddd .zmm22 .zmm18 .zmm29) == [0x62, 0x81, 0x6D, 0x40, 0xFE, 0xF5]
private def _guard_53 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpsubd .zmm23 .zmm19 .zmm28) == [0x62, 0x81, 0x65, 0x40, 0xFA, 0xFC]
private def _guard_54 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpxorq .zmm24 .zmm20 .zmm27) == [0x62, 0x01, 0xDD, 0x40, 0xEF, 0xC3]
private def _guard_55 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpandq .zmm25 .zmm21 .zmm26) == [0x62, 0x01, 0xD5, 0x40, 0xDB, 0xCA]
private def _guard_56 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vporq .zmm26 .zmm22 .zmm25) == [0x62, 0x01, 0xCD, 0x40, 0xEB, 0xD1]
private def _guard_57 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpsllqImm .zmm27 .zmm16 32) == [0x62, 0xB1, 0xA5, 0x40, 0x73, 0xF0, 0x20]
private def _guard_58 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpsrlqImm .zmm28 .zmm17 24) == [0x62, 0xB1, 0x9D, 0x40, 0x73, 0xD1, 0x18]
private def _guard_59 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vprorqImm .zmm29 .zmm18 32) == [0x62, 0xB1, 0x95, 0x40, 0x72, 0xC2, 0x20]
private def _guard_60 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vprorqImm .zmm30 .zmm19 24) == [0x62, 0xB1, 0x8D, 0x40, 0x72, 0xC3, 0x18]
private def _guard_61 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vprorqImm .zmm31 .zmm20 16) == [0x62, 0xB1, 0x85, 0x40, 0x72, 0xC4, 0x10]
private def _guard_62 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vprorqImm .zmm0 .zmm31 63) == [0x62, 0x91, 0xFD, 0x48, 0x72, 0xC7, 0x3F]
private def _guard_63 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpshufb .zmm16 .zmm17 .zmm18) == [0x62, 0xA2, 0x75, 0x40, 0x00, 0xC2]
private def _guard_64 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpbroadcastqRR .zmm19 .zmm20) == [0x62, 0xA2, 0xFD, 0x48, 0x59, 0xDC]
private def _guard_65 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode (.vpbroadcastqMem .zmm20 (memBase .rdi 8)) == [0x62, 0xE2, 0xFD, 0x48, 0x59, 0x67, 0x01]
private def _guard_66 (_ : Unit) : Bool :=
  IxCC.X86.Avx2.Avx512.encode .vzeroupper == [0xC5, 0xF8, 0x77]

private def avx512CoreSamples : List Avx512Instr :=
  [ .vmovdqu64RR .zmm0 .zmm31,
    .vmovdqu64Load .zmm18 (memBase .rdi 64),
    .vmovdqu64Load .zmm1 (memBase .r13 0),
    .vmovdqu64Load .zmm14 (memSib .r13 .r15 .eight 0x1234),
    .vmovdqu64Load .zmm5 { base := none, index := none, scale := .one, displacement := 0x4000 },
    .vmovdqu64Load .zmm31 (memBase .rsp 0),
    .vmovdqu64Store (memBase .r12 128) .zmm25,
    .vmovdqu64Store (memBase .rsi (UInt32.ofNat (2^32 - 64))) .zmm20,
    .vmovdqa64RR .zmm16 .zmm30,
    .vmovdqa64Load .zmm3 (memBase .rsi 64),
    .vmovdqa64Store (memBase .rbp 0) .zmm19,
    .vpaddq .zmm20 .zmm16 .zmm31,
    .vpsubq .zmm21 .zmm17 .zmm30,
    .vpaddd .zmm22 .zmm18 .zmm29,
    .vpsubd .zmm23 .zmm19 .zmm28,
    .vpaddb .zmm20 .zmm21 .zmm22,
    .vpsubb .zmm23 .zmm24 .zmm25,
    .vpxorq .zmm24 .zmm20 .zmm27,
    .vpandq .zmm25 .zmm21 .zmm26,
    .vporq  .zmm26 .zmm22 .zmm25,
    .vpsllqImm .zmm27 .zmm16 32,
    .vpsrlqImm .zmm28 .zmm17 24,
    .vprorqImm .zmm29 .zmm18 32,
    .vprorqImm .zmm30 .zmm19 24,
    .vprorqImm .zmm31 .zmm20 16,
    .vprorqImm .zmm0  .zmm31 63,
    .vpslldImm .zmm18 .zmm25 13,
    .vpsrldImm .zmm19 .zmm26 7,
    .vpshufb .zmm16 .zmm17 .zmm18,
    .vpbroadcastqRR .zmm19 .zmm20,
    .vpbroadcastqMem .zmm20 (memBase .rdi 8),
    .vpbroadcastdRR .zmm26 .zmm27,
    .vpbroadcastdMem .zmm26 (memBase .rdi 4),
    .vpbroadcastbRR .zmm27 .zmm28,
    .vpbroadcastbMem .zmm27 (memBase .rdi 1),
    .vzeroupper ]

private def _guard_67 (_ : Unit) : Bool :=
  avx512CoreSamples.all roundTrip512Ok == true

-- Scalar reference BLAKE2b-512 G mixing function (rotations 32, 24, 16, 63).
private def ror64Ref (x : UInt64) (r : UInt64) : UInt64 :=
  (x >>> r) ||| (x <<< (64 - r))

private def blake2bGRef (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b + x
  let d := ror64Ref (d ^^^ a) 32
  let c := c + d
  let b := ror64Ref (b ^^^ c) 24
  let a := a + b + y
  let d := ror64Ref (d ^^^ a) 16
  let c := c + d
  let b := ror64Ref (b ^^^ c) 63
  (a, b, c, d)

-- 4-lane AVX2 BLAKE2b-512 G mixing round lowered via `lowerVec256` + `vzeroupper` exit.
private def blake2bG256Kernel : List Avx2Instr :=
  let sc : Avx2Scratch := { t1 := .ymm6, t2 := .ymm7, t3 := .ymm8 }
  let step (op : VecOp) (dst s1 s2 : Ymm) : List Avx2Instr :=
    (lowerVec256 sc op dst s1 s2 none).getD []
  lowerVec256Kernel (
    step (.add .w64) .ymm0 .ymm0 .ymm1 ++
    step (.add .w64) .ymm0 .ymm0 .ymm4 ++
    step .xor .ymm3 .ymm3 .ymm0 ++
    step (.ror .w64 32) .ymm3 .ymm3 .ymm3 ++
    step (.add .w64) .ymm2 .ymm2 .ymm3 ++
    step .xor .ymm1 .ymm1 .ymm2 ++
    step (.ror .w64 24) .ymm1 .ymm1 .ymm1 ++
    step (.add .w64) .ymm0 .ymm0 .ymm1 ++
    step (.add .w64) .ymm0 .ymm0 .ymm5 ++
    step .xor .ymm3 .ymm3 .ymm0 ++
    step (.ror .w64 16) .ymm3 .ymm3 .ymm3 ++
    step (.add .w64) .ymm2 .ymm2 .ymm3 ++
    step .xor .ymm1 .ymm1 .ymm2 ++
    step (.ror .w64 63) .ymm1 .ymm1 .ymm1)

-- 8-lane AVX-512 BLAKE2b-512 G mixing round lowered via `lowerVec512` (single `vprorqImm`!).
private def blake2bG512Kernel : List Avx512Instr :=
  let sc : Avx512Scratch := { t1 := .zmm20, t2 := .zmm21 }
  let step (op : VecOp) (dst s1 s2 : Zmm) : List Avx512Instr :=
    (lowerVec512 sc op dst s1 s2 none).getD []
  lowerVec512Kernel (
    step (.add .w64) .zmm0 .zmm0 .zmm1 ++
    step (.add .w64) .zmm0 .zmm0 .zmm4 ++
    step .xor .zmm3 .zmm3 .zmm0 ++
    step (.ror .w64 32) .zmm3 .zmm3 .zmm3 ++
    step (.add .w64) .zmm2 .zmm2 .zmm3 ++
    step .xor .zmm1 .zmm1 .zmm2 ++
    step (.ror .w64 24) .zmm1 .zmm1 .zmm1 ++
    step (.add .w64) .zmm0 .zmm0 .zmm1 ++
    step (.add .w64) .zmm0 .zmm0 .zmm5 ++
    step .xor .zmm3 .zmm3 .zmm0 ++
    step (.ror .w64 16) .zmm3 .zmm3 .zmm3 ++
    step (.add .w64) .zmm2 .zmm2 .zmm3 ++
    step .xor .zmm1 .zmm1 .zmm2 ++
    step (.ror .w64 63) .zmm1 .zmm1 .zmm1)

-- Notice AVX-512 shrinks the 4 rotations from 12 AVX2 ops to 4 single-instruction `vprorqImm`s!
private def _guard_68 (_ : Unit) : Bool :=
  blake2bG512Kernel.length == 15   -- 14 ops + vzeroupper
private def _guard_69 (_ : Unit) : Bool :=
  blake2bG256Kernel.length == 23   -- 10 ops + 4*3 rotate ops + vzeroupper
private def _guard_70 (_ : Unit) : Bool :=
  (blake2bG512Kernel.filter fun i => match i with | .vprorqImm _ _ _ => true | _ => false).length == 4

private def testBlake2bG256 : Bool :=
  let a := ofLanes64 fun i => 0x6a09e667f3bcc908 + UInt64.ofNat i.val * 0x1111111111111111
  let b := ofLanes64 fun i => 0xbb67ae8584caa73b + UInt64.ofNat i.val * 0x2222222222222222
  let c := ofLanes64 fun i => 0x3c6ef372fe94f82b + UInt64.ofNat i.val * 0x3333333333333333
  let d := ofLanes64 fun i => 0xa54ff53a5f1d36f1 + UInt64.ofNat i.val * 0x4444444444444444
  let x := ofLanes64 fun i => 0x0102030405060708 + UInt64.ofNat i.val
  let y := ofLanes64 fun i => 0xfedcba9876543210 - UInt64.ofNat i.val
  let init : Avx2State := {
    core := Core.empty 0
    ymms := (((((YmmRegisters.zero.set .ymm0 a).set .ymm1 b).set .ymm2 c).set .ymm3 d).set .ymm4 x).set .ymm5 y
  }
  match execAvx2Seq (blake2bG256Kernel.dropLast) init with
  | .error _ => false
  | .ok st' =>
      (List.finRange 4).all fun k =>
        let (ea, eb, ec, ed) := blake2bGRef (lane64 a k) (lane64 b k) (lane64 c k) (lane64 d k) (lane64 x k) (lane64 y k)
        lane64 (st'.readYmm .ymm0) k == ea &&
        lane64 (st'.readYmm .ymm1) k == eb &&
        lane64 (st'.readYmm .ymm2) k == ec &&
        lane64 (st'.readYmm .ymm3) k == ed

private def testBlake2bG512 : Bool :=
  let a := ofLanes64_512 fun i => 0x6a09e667f3bcc908 + UInt64.ofNat i.val * 0x1111111111111111
  let b := ofLanes64_512 fun i => 0xbb67ae8584caa73b + UInt64.ofNat i.val * 0x2222222222222222
  let c := ofLanes64_512 fun i => 0x3c6ef372fe94f82b + UInt64.ofNat i.val * 0x3333333333333333
  let d := ofLanes64_512 fun i => 0xa54ff53a5f1d36f1 + UInt64.ofNat i.val * 0x4444444444444444
  let x := ofLanes64_512 fun i => 0x0102030405060708 + UInt64.ofNat i.val
  let y := ofLanes64_512 fun i => 0xfedcba9876543210 - UInt64.ofNat i.val
  let init : Avx512State := {
    core := Core.empty 0
    zmms := (((((ZmmRegisters.zero.set .zmm0 a).set .zmm1 b).set .zmm2 c).set .zmm3 d).set .zmm4 x).set .zmm5 y
  }
  match execAvx512Seq (blake2bG512Kernel.dropLast) init with
  | .error _ => false
  | .ok st' =>
      (List.finRange 8).all fun k =>
        let (ea, eb, ec, ed) := blake2bGRef (lane64_512 a k) (lane64_512 b k) (lane64_512 c k) (lane64_512 d k) (lane64_512 x k) (lane64_512 y k)
        lane64_512 (st'.readZmm .zmm0) k == ea &&
        lane64_512 (st'.readZmm .zmm1) k == eb &&
        lane64_512 (st'.readZmm .zmm2) k == ec &&
        lane64_512 (st'.readZmm .zmm3) k == ed

private def _guard_71 (_ : Unit) : Bool :=
  testBlake2bG256 == true
private def _guard_72 (_ : Unit) : Bool :=
  testBlake2bG512 == true

-- Verify LowerVec synthesized sub64, sub16, broadcast64 on AVX2 + vzeroupper hygiene on AVX-512.
private def _guard_73 (_ : Unit) : Bool :=
  let sc : Avx2Scratch := { t1 := .ymm4, t2 := .ymm5, t3 := .ymm6 }
  let a := ofLanes64 fun i => 100 + UInt64.ofNat i.val
  let b := ofLanes64 fun i => 200 - UInt64.ofNat i.val
  let init : Avx2State := { core := Core.empty 0, ymms := (YmmRegisters.zero.set .ymm0 a).set .ymm1 b }
  match lowerVec256 sc (.sub .w64) .ymm2 .ymm0 .ymm1 none,
        lowerVec256 sc (.broadcast .w64) .ymm3 .ymm0 .ymm0 none with
  | some cSub, some cBc =>
      match execAvx2Seq cSub init, execAvx2Seq cBc init with
      | .ok s1, .ok s2 =>
          (List.finRange 4).all (fun k => lane64 (s1.readYmm .ymm2) k == lane64 a k - lane64 b k) &&
          (List.finRange 4).all (fun k => lane64 (s2.readYmm .ymm3) k == lane64 a 0)
      | _, _ => false
  | _, _ => false

private def checkAvx512Disasm (tmpDir : System.FilePath) : IO (Except String Nat) := do
  let binPath := tmpDir / "avx512_disasm.bin"
  let bs := IxCC.X86.Avx2.Avx512.encodeSeq avx512CoreSamples
  IO.FS.writeBinFile binPath bs
  let out ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", binPath.toString]
  }
  if out.exitCode != 0 then
    return .error s!"objdump failed: {out.stderr}"
  if containsSubstr out.stdout "(bad)" then
    return .error s!"objdump reported (bad) instruction:\n{out.stdout}"
  let lines := out.stdout.splitOn "\n"
  let insnLines := lines.filter fun l => containsSubstr l "\t"
  if insnLines.length < avx512CoreSamples.length then
    return .error s!"expected >= {avx512CoreSamples.length} disassembled insns, got {insnLines.length}"
  return .ok avx512CoreSamples.length

/-! ### Axiom Fences (`Avx512` & `LowerVec`) -/

/-- info: 'IxCC.X86.Avx2.Avx512.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.decode_encode

/-- info: 'IxCC.X86.Avx2.Avx512.decodeAt_encode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.decodeAt_encode_prefix

/-- info: 'IxCC.X86.Avx2.Avx512.lane64_vprorq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.lane64_vprorq_exact

/-- info: 'IxCC.X86.Avx2.Avx512.step_encode_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.step_encode_at

/-- info: 'IxCC.X86.Avx2.LowerVec.lowerVec256_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.LowerVec.lowerVec256_sound

/-- info: 'IxCC.X86.Avx2.LowerVec.lowerVec128_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.LowerVec.lowerVec128_sound

/-- info: 'IxCC.X86.Avx2.LowerVec.lowerVec512_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.LowerVec.lowerVec512_sound

/-- info: 'IxCC.X86.Avx2.LowerVec.lowerVec256Kernel_zeroUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.LowerVec.lowerVec256Kernel_zeroUpper

/-- info: 'IxCC.X86.Avx2.LowerVec.lowerVec512Kernel_zeroUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.LowerVec.lowerVec512Kernel_zeroUpper

end Avx512AndLowerVec

/-! ## Entrypoint -/

def runAll : IO UInt32 := do
  -- 1. Runtime check of all 22 core samples + exhaustive 16×16 register round-trip
  let mut rtCount := 0
  for i in coreInstrSamples do
    if !roundTripOk i then
      IO.eprintln s!"FAIL: round-trip failed for {repr i}"
      return 1
    rtCount := rtCount + 1
  for d in Ymm.all do
    for s in Ymm.all do
      if !roundTripOk (.vpaddd d s d) || !roundTripOk (.vpshufb d d s) ||
         !roundTripOk (.vperm2i128 d s d 0x21) || !roundTripOk (.vpbroadcastdRR d s) then
        IO.eprintln s!"FAIL: register pair round-trip failed for ({d.name}, {s.name})"
        return 1
      rtCount := rtCount + 4
  IO.println s!"[PASS] AVX2 encode/decode round-trip ({rtCount} cases across ymm0..ymm15)"

  let tmpDir : System.FilePath := "/tmp/ixcc-avx2-tests"
  IO.FS.createDirAll tmpDir

  -- 2. Live GNU `objdump` disassembly cross-check
  match ← checkDisasm tmpDir with
  | .error msg =>
      IO.eprintln s!"FAIL (objdump): {msg}"
      return 1
  | .ok n =>
      IO.println s!"[PASS] GNU objdump Intel-syntax disassembly cross-check ({n} AVX2 forms, 0 bad)"

  -- 3. Live x86-64 AVX2 silicon differential execution test + unaligned `#GP(0)` negative control
  match ← checkLiveHardware tmpDir with
  | .error msg =>
      IO.eprintln s!"FAIL (live AVX2 hardware): {msg}"
      return 1
  | .ok () =>
      IO.println s!"[PASS] Live x86-64 AVX2 hardware execution ({hwOutBytesLen}/{hwOutBytesLen} bytes bit-for-bit match with Avx2State.run + unaligned vmovdqa #GP(0) trap)"

  -- 4. Exhaustive 32x32 ZMM register round-trip + live GNU objdump AVX-512 cross-check
  let mut rt512 := 0
  for d in IxCC.X86.Avx2.Avx512.Zmm.all do
    for src in IxCC.X86.Avx2.Avx512.Zmm.all do
      if !roundTrip512Ok (.vpaddq d src d) || !roundTrip512Ok (.vpxorq d d src) ||
         !roundTrip512Ok (.vprorqImm d src 24) || !roundTrip512Ok (.vpshufb d d src) ||
         !roundTrip512Ok (.vpbroadcastqRR d src) then
        IO.eprintln s!"FAIL: AVX-512 register pair round-trip failed for ({d.name}, {src.name})"
        return 1
      rt512 := rt512 + 5
  IO.println s!"[PASS] AVX-512 EVEX encode/decode round-trip ({rt512} cases across zmm0..zmm31)"
  match ← checkAvx512Disasm tmpDir with
  | .error msg =>
      IO.eprintln s!"FAIL (objdump avx512): {msg}"
      return 1
  | .ok n =>
      IO.println s!"[PASS] GNU objdump Intel-syntax AVX-512 disassembly cross-check ({n} EVEX forms, 0 bad)"

  return 0


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "X86.Avx2Tests"
  r.check "L80" (_guard_1 ())
  r.check "L81" (_guard_2 ())
  r.check "L82" (_guard_3 ())
  r.check "L85" (_guard_4 ())
  r.check "L86" (_guard_5 ())
  r.check "L87" (_guard_6 ())
  r.check "L88" (_guard_7 ())
  r.check "L89" (_guard_8 ())
  r.check "L90" (_guard_9 ())
  r.check "L139" (_guard_10 ())
  r.check "L142" (_guard_11 ())
  r.check "L156" (_guard_12 ())
  r.check "L157" (_guard_13 ())
  r.check "L159" (_guard_14 ())
  r.check "L162" (_guard_15 ())
  r.check "L164" (_guard_16 ())
  r.check "L166" (_guard_17 ())
  r.check "L167" (_guard_18 ())
  r.check "L168" (_guard_19 ())
  r.check "L169" (_guard_20 ())
  r.check "L171" (_guard_21 ())
  r.check "L176" (_guard_22 ())
  r.check "L177" (_guard_23 ())
  r.check "L178" (_guard_24 ())
  r.check "L179" (_guard_25 ())
  r.check "L181" (_guard_26 ())
  r.check "L182" (_guard_27 ())
  r.check "L183" (_guard_28 ())
  r.check "L184" (_guard_29 ())
  r.check "L186" (_guard_30 ())
  r.check "L187" (_guard_31 ())
  r.check "L188" (_guard_32 ())
  r.check "L189" (_guard_33 ())
  r.check "L191" (_guard_34 ())
  r.check "L194" (_guard_35 ())
  r.check "L195" (_guard_36 ())
  r.check "L202" (_guard_37 ())
  r.check "L205" (_guard_38 ())
  r.check "L472" (_guard_39 ())
  r.check "L473" (_guard_40 ())
  r.check "L474" (_guard_41 ())
  r.check "L475" (_guard_42 ())
  r.check "L476" (_guard_43 ())
  r.check "L478" (_guard_44 ())
  r.check "L496" (_guard_45 ())
  r.check "L497" (_guard_46 ())
  r.check "L498" (_guard_47 ())
  r.check "L499" (_guard_48 ())
  r.check "L500" (_guard_49 ())
  r.check "L501" (_guard_50 ())
  r.check "L502" (_guard_51 ())
  r.check "L503" (_guard_52 ())
  r.check "L504" (_guard_53 ())
  r.check "L505" (_guard_54 ())
  r.check "L506" (_guard_55 ())
  r.check "L507" (_guard_56 ())
  r.check "L508" (_guard_57 ())
  r.check "L509" (_guard_58 ())
  r.check "L510" (_guard_59 ())
  r.check "L511" (_guard_60 ())
  r.check "L512" (_guard_61 ())
  r.check "L513" (_guard_62 ())
  r.check "L514" (_guard_63 ())
  r.check "L515" (_guard_64 ())
  r.check "L516" (_guard_65 ())
  r.check "L517" (_guard_66 ())
  r.check "L557" (_guard_67 ())
  r.check "L617" (_guard_68 ())
  r.check "L618" (_guard_69 ())
  r.check "L619" (_guard_70 ())
  r.check "L663" (_guard_71 ())
  r.check "L664" (_guard_72 ())
  r.check "L667" (_guard_73 ())
  r.finish

end IxCCTests.X86.Avx2Tests
