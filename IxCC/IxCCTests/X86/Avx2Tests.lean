import IxCC.X86.Avx2.Proof
import IxCC.X86.Exe.Write

/-!
# Test Suite for Certified 256-bit AVX2 ISA (`IxCCTests.X86.Avx2Tests`)

Verifies:
1. **Compile-time `#guard`s**:
   - VEX 2-byte (`C5`) and 3-byte (`C4`) encoding & independent decoding round-trip across
     all 22 `Avx2Instr` forms, all 16 registers `ymm0..ymm15`, and canonical `MemAddr` forms
     (base, disp8, disp32, SIB index/scale, `rsp`/`rbp`/`r12`/`r13` ModRM/SIB edge cases).
   - Exact lane-wise semantics (`vpaddd`, `vpaddq`, `vpsubd`, `vpxor`, `vpand`, `vpor`,
     `vpslld`/`vpsrld`/`vpsllq`/`vpsrlq` including out-of-range shift zeroing, 8-lane
     `rotl32`, `vpshufd`, `vpshufb` with bit-7 zeroing & in-lane isolation, `vperm2i128`
     with bit-3 zeroing & cross-lane swaps, `vpbroadcastd`, `vzeroupper` SSE2 lower-128
     preservation, and `vmovdqa` unaligned `#GP(0)` fault).
2. **Runtime `objdump` disassembly cross-check**:
   - Encodes all 22 `Avx2Instr` forms across `ymm0..ymm15` and checks GNU `objdump`
     disassembly (`objdump -D -b binary -m i386:x86-64 -M intel`) reports zero `(bad)`
     instructions and the exact expected Intel-syntax mnemonics & operands.
3. **Live x86-64 AVX2 hardware silicon differential test**:
   - Emits a standalone zero-libc static ELF64 binary (`Exe.planFor` + `Exe.assembleFor`)
     executing our `Avx2.encodeSeq` kernel across all 22 instruction forms on real x86-64
     AVX2 silicon and verifies all 480 output bytes match `Avx2State.run` bit-for-bit, plus
     a live unaligned `vmovdqa` `#GP(0)` negative hardware control (`SIGSEGV`).
-/

set_option autoImplicit false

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
#guard (encode (.vpaddd .ymm0 .ymm1 .ymm2)).head? == some 0xC5
#guard (encode (.vpaddd .ymm9 .ymm12 .ymm3)).head? == some 0xC5
#guard (encode .vzeroupper) == [0xC5, 0xF8, 0x77]

-- Verify 3-byte `C4` VEX prefix is chosen when `B = 1` (`src2 ≥ ymm8`), `X = 1`, or `map ≠ 0F`
#guard (encode (.vpaddd .ymm0 .ymm1 .ymm8)).head? == some 0xC4
#guard (encode (.vpshufb .ymm0 .ymm1 .ymm2)).head? == some 0xC4
#guard (encode (.vperm2i128 .ymm0 .ymm1 .ymm2 0x21)).head? == some 0xC4
#guard (encode (.vpbroadcastdRR .ymm0 .ymm1)).head? == some 0xC4
#guard (encode (.vmovdquLoad .ymm0 (memBase .r8 32))).head? == some 0xC4
#guard (encode (.vmovdquLoad .ymm0 (memSib .rax .r9 .four 64))).head? == some 0xC4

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

#guard coreInstrSamples.all roundTripOk

-- All 16 registers `ymm0..ymm15` in dst, src1, src2 positions
#guard Ymm.all.all fun r =>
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
#guard lane32 (vec256Add32 sampleVecA sampleVecB) 0 == 0x01234566
#guard lane32 (vec256Add32 sampleVecA sampleVecB) 1 == 0x89ABCDF0
-- 4×64-bit wrapping addition carries across the 32-bit boundary!
#guard lane64 (vec256Add64 sampleVecA sampleVecB) 0 ==
  (lane64 sampleVecA 0 + lane64 sampleVecB 0)
-- 8×32-bit wrapping subtraction
#guard lane32 (vec256Sub32 sampleVecA sampleVecB) 0 == 0x01234568
-- Bitwise self-XOR zeroes all 256 bits
#guard vec256Xor sampleVecA sampleVecA == 0
-- Out-of-range immediate shifts zero all lanes per Intel SDM
#guard vec256Shl32 sampleVecA 32 == 0
#guard vec256Shr32 sampleVecA 32 == 0
#guard vec256Shl64 sampleVecA 64 == 0
#guard vec256Shr64 sampleVecA 64 == 0
-- 8-lane `rotl32(A, 7)` via `vpslld(7)` + `vpsrld(25)` + `vpor`
#guard (List.finRange 8).all fun i =>
  let r := vec256Or (vec256Shl32 sampleVecA 7) (vec256Shr32 sampleVecA 25)
  let x := lane32 sampleVecA i
  lane32 r i == ((x <<< 7) ||| (x >>> 25))
-- `vpshufd` imm `0xB1` swaps adjacent 32-bit lanes within each 128-bit half
#guard lane32 (vec256Shuf32 sampleVecA 0xB1) 0 == lane32 sampleVecA 1
#guard lane32 (vec256Shuf32 sampleVecA 0xB1) 1 == lane32 sampleVecA 0
#guard lane32 (vec256Shuf32 sampleVecA 0xB1) 4 == lane32 sampleVecA 5
#guard lane32 (vec256Shuf32 sampleVecA 0xB1) 5 == lane32 sampleVecA 4
-- `vpshufb`: bit-7 control zeros bytes 3 and 19; other bytes reverse within each 128-bit lane
#guard lane8 (vec256ShufB sampleVecA sampleShufCtrl) 3 == 0
#guard lane8 (vec256ShufB sampleVecA sampleShufCtrl) 19 == 0
#guard lane8 (vec256ShufB sampleVecA sampleShufCtrl) 0 == lane8 sampleVecA 15
#guard lane8 (vec256ShufB sampleVecA sampleShufCtrl) 16 == lane8 sampleVecA 31
-- `vperm2i128`: `0x21` -> `[hi128 A, lo128 B]`; `0x83` -> `[hi128 B, 0]`
#guard lo128 (vec256Perm2i128 sampleVecA sampleVecB 0x21) == hi128 sampleVecA
#guard hi128 (vec256Perm2i128 sampleVecA sampleVecB 0x21) == lo128 sampleVecB
#guard lo128 (vec256Perm2i128 sampleVecA sampleVecB 0x83) == hi128 sampleVecB
#guard hi128 (vec256Perm2i128 sampleVecA sampleVecB 0x83) == 0
-- `vpbroadcastd` replicates lane 0 across all 8 lanes
#guard (List.finRange 8).all fun i =>
  lane32 (vec256Broadcast32 sampleVecB) i == lane32 sampleVecB 0
-- `vzeroupper` preserves lower 128-bit SSE2 lane and zeroes upper 128 bits
#guard lo128 (zeroUpper sampleVecA) == lo128 sampleVecA
#guard hi128 (zeroUpper sampleVecA) == 0

-- Unaligned `vmovdqa` raises `Avx2Fault.unaligned32`
private def unalignedTestState : Avx2State :=
  let core0 : Core := { Core.empty with registers := Registers.zero.set .rdi 0x1001 }
  { core := core0, ymms := YmmRegisters.zero.set .ymm0 sampleVecA }

#guard match Avx2State.execInstr (.vmovdqaLoad .ymm1 (memBase .rdi 0)) unalignedTestState with
  | .error (.unaligned32 0x1001) => true
  | _ => false
#guard match Avx2State.execInstr (.vmovdqaStore (memBase .rdi 0) .ymm0) unalignedTestState with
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

  return 0

end IxCCTests.X86.Avx2Tests

def main : IO UInt32 := IxCCTests.X86.Avx2Tests.runAll
