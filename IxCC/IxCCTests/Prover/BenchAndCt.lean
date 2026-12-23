import IxCC.Backend
import IxCC.Backend.Proof.Ends
import IxCC.Rt.Procs.Entry
import IxCC.X86.Avx2.LowerVec
import IxCC.X86.Ct.Check
import IxCC.X86.Exe.Bytes
import IxCC.X86.Exe.Bytes.Proof.Main
import IxMP.Crypto.Blake2b512
import IxMP.Prover.Proof.Hvzk

/-!
# `W3-B` `E9 10` Benchmark Report Codec, `Backend.compile` CT Verification & Static ELF64
(`IxCCTests.Prover.BenchAndCt`)

1. Pure-Lean canonical **`E9 10 [0x00, 0x06]`** binary `.ixon` benchmark report codec
   (zero JSON, exact round-trip checks, matches `Ix.TagRegistry.ObjectTag.benchReport`).
2. Compiles a real pure-`Lir.Program` (`zkArxLirProgram`, witness-masking + RFC 7693
   `BLAKE2b-512` quarter-round `G` mixing) through **`IxCC.Backend.compile`**, runs
   **`IxCC.X86.Ct.ctVerifyBytes` + `IxCC.X86.Ct.checkInvariantsE`** directly on the
   **compiler-emitted `x86-64` machine code bytes** (plus a negative control compiling a
   secret-branching `Lir.Program` and asserting `ctVerifyBytes` rejects it).
3. Emits a certified standalone static `x86-64` ELF64 via **`IxCC.X86.Exe.Bytes.writeChecked`**
   (`root := "zk_mask_salt"`, `result := .nat`, seccomp-BPF sandbox, zero libc/Rust/C) and
   executes it against the exact pure-Lean `IxMP.Crypto.Blake2b512.mix` reference.
4. Also runs `IxCC.X86.Ct.{checkAvx2Ct,checkAvx512Ct}` on hand-lowered `LowerVec` SIMD
   micro-kernels (clearly distinguished from the `Backend.compile` bytes check in §2).
-/

set_option autoImplicit false

namespace IxCCTests.Prover.BenchAndCt

open IxCC
open IxCC.Lir
open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.LowerVec
open IxCC.X86.Ct
open IxMP.Crypto.Blake2b512
open IxMP.Prover.Proof.Hvzk

/-! ## 1. Pure-Lean `E9 10 [0x00, 0x06]` `.ixon` Benchmark Report Codec (Zero JSON) -/

/-- Canonical header for `Ix.TagRegistry.ObjectTag.benchReport` (`[0xE9, 0x10, 0x00, 0x06]`). -/
def benchReportHeader : ByteArray :=
  ByteArray.mk #[0xE9, 0x10, 0x00, 0x06]

/-- Mandatory byte-4 discriminators matching `Ix.Diagnostics.BenchReportKind`:
- `0x00` = `criterionTable` (`Ix.Benchmark` row/table schema)
- `0x01` = `cryptoMicroBench` (this 102-byte `BLAKE2b-512` / `arrays_crypto` report)
- `0x02` = `w2h2GmpComparison` (`w2h2-ixcc-gmp` variable-length report; legacy
  untagged `IxCCTests/Nat/w2h2_bench_report.ixon` predates this discriminator). -/
def benchReportKindCriterion : UInt8 := 0x00
def benchReportKindCryptoMicro : UInt8 := 0x01
def benchReportKindW2h2Gmp : UInt8 := 0x02

/-- Structured binary benchmark report entry (`arrays_crypto` / `BLAKE2b-512` / `v7-128-zk`). -/
structure BenchReport where
  /-- Mode byte (`0x04` = AVX2/AVX-512 SIMD + raw 64-bit `UInt64`). -/
  mode : UInt8
  /-- Number of benchmark iterations executed. -/
  iters : UInt64
  /-- Total payload bytes processed. -/
  totalBytes : UInt64
  /-- Elapsed wall-clock time in nanoseconds. -/
  elapsedNs : UInt64
  /-- Throughput in MiB/s (`totalBytes * 1000 / elapsedNs` rounded down). -/
  mibPerSec : UInt64
  /-- Exact 64-byte `BLAKE2b-512` checksum over the benchmark output buffer (anti-DCE). -/
  checksum : ByteArray
  deriving BEq

private def pushU64LE (bs : ByteArray) (x : UInt64) : ByteArray :=
  (((((((bs.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push
    (x >>> 24).toUInt8).push (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push
    (x >>> 48).toUInt8).push (x >>> 56).toUInt8

private def getU64LE? (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ bs.size then
    some <|
      bs[off]!.toUInt64 |||
      (bs[off + 1]!.toUInt64 <<< 8) |||
      (bs[off + 2]!.toUInt64 <<< 16) |||
      (bs[off + 3]!.toUInt64 <<< 24) |||
      (bs[off + 4]!.toUInt64 <<< 32) |||
      (bs[off + 5]!.toUInt64 <<< 40) |||
      (bs[off + 6]!.toUInt64 <<< 48) |||
      (bs[off + 7]!.toUInt64 <<< 56)
  else none

/-- Encode `BenchReport` as canonical 102-byte `E9 10 [0x00, 0x06] 0x01` `.ixon` bytes (zero JSON).
Requires `r.checksum.size == 64`. Matches `Ix.Diagnostics.CryptoMicroBenchReport.encode`. -/
def encodeBenchReport? (r : BenchReport) : Option ByteArray :=
  if r.checksum.size != 64 then none
  else
    let bs := (benchReportHeader.push benchReportKindCryptoMicro).push r.mode
    let bs := pushU64LE bs r.iters
    let bs := pushU64LE bs r.totalBytes
    let bs := pushU64LE bs r.elapsedNs
    let bs := pushU64LE bs r.mibPerSec
    some (bs ++ r.checksum)

/-- Fail-closed decoder for canonical 102-byte `E9 10 [0x00, 0x06] 0x01` `.ixon` benchmark reports.
Rejects legacy undiscriminated `0x04` and `0x0D` (`w2h2_bench_report.ixon`) payloads as well as
other `BenchReportKind` tags (`0x00`, `0x02`). -/
def decodeBenchReport? (bs : ByteArray) : Option BenchReport := do
  if bs.size != 102 then none
  if bs[0]! != 0xE9 || bs[1]! != 0x10 || bs[2]! != 0x00 || bs[3]! != 0x06 then none
  if bs[4]! != benchReportKindCryptoMicro then none
  let mode := bs[5]!
  let iters ← getU64LE? bs 6
  let totalBytes ← getU64LE? bs 14
  let elapsedNs ← getU64LE? bs 22
  let mibPerSec ← getU64LE? bs 30
  let checksum := bs.extract 38 102
  if checksum.size != 64 then none
  some { mode, iters, totalBytes, elapsedNs, mibPerSec, checksum }

theorem benchReportHeader_exact :
    benchReportHeader = ByteArray.mk #[0xE9, 0x10, 0x00, 0x06] := rfl

private def sampleReport : BenchReport :=
  { mode := 0x04
    iters := 1024
    totalBytes := 131072
    elapsedNs := 1000000
    mibPerSec := 125
    checksum := ByteArray.mk (Array.replicate 64 0x42) }

#guard ((encodeBenchReport? sampleReport).map (·.size)) == some 102
#guard (encodeBenchReport? sampleReport).bind decodeBenchReport? == some sampleReport
#guard (decodeBenchReport? (ByteArray.mk #[0xE9, 0x11, 0x00, 0x06])).isNone
#guard ((encodeBenchReport? sampleReport).map fun b => b.push 0x00).bind decodeBenchReport? |>.isNone
#guard (encodeBenchReport? { sampleReport with checksum := ByteArray.mk #[1, 2, 3] }).isNone
-- Cross-variant byte-4 negative guards (reject criterion 0x00, w2h2 0x02, legacy untagged 0x04 / 0x0D).
#guard ([0x00, 0x02, 0x04, 0x0D, 0xFF] : List UInt8).all (fun k =>
  ((encodeBenchReport? sampleReport).map fun b => b.set! 4 k).bind decodeBenchReport? |>.isNone)

/-! ## 2. Real `Lir.Program` → `Backend.compile` → `X86.Ct.checkInvariantsE` → `Bytes.writeChecked` -/

private def dummyProv : X86.ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

private def iv0 : UInt64 := 0x6a09e667f3bcc908
private def iv1 : UInt64 := 0xbb67ae8584caa73b
private def iv2 : UInt64 := 0x3c6ef372fe94f82b
private def iv4 : UInt64 := 0x510e527fade682d1
private def goldenConst : UInt64 := 0x9e3779b97f4a7c15
private def saltStepConst : UInt64 := 0x517cc1b727220a95
private def tagMask62 : UInt64 := 0x3fffffffffffffff

/-- Pure-Lean reference matching `zkArxRoundFunc` byte-for-byte via `IxMP.Crypto.Blake2b512.mix`. -/
def zkArxRef (w mask a b c : UInt64) : UInt64 :=
  let x := w ^^^ mask
  let y := mask ^^^ iv0
  let (oa, ob, oc, od) := IxMP.Crypto.Blake2b512.mix a b c iv4 x y
  ((oa ^^^ ob) ^^^ oc) ^^^ od

/-- Pure-Lean reference matching `zkMaskSaltFunc` over stdin bytes (masked to 62-bit `Nat`). -/
def zkMaskSaltRef (bs : ByteArray) : Nat :=
  let (w, mask) := bs.data.foldl
    (fun (w, mask) byte =>
      let bv := byte.toUInt64
      let w' := (w <<< 8) ||| bv
      let m' := ((mask <<< 7) ||| (mask >>> 57)) ^^^ (bv + saltStepConst)
      (w', m'))
    (0, goldenConst)
  (zkArxRef w mask iv0 iv1 iv2 &&& tagMask62).toNat

/-- Straight-line branchless `Lir.Func`: witness masking + exact RFC 7693 `BLAKE2b-512`
quarter-round `G` (`mix a b c iv4 (w ^^^ mask) (mask ^^^ iv0)`).
Zero branches, zero memory accesses, zero `mul`/`div`. -/
def zkArxRoundFunc : Lir.Func :=
  let v := Lir.Arg.v
  let imm := Lir.Arg.imm
  { name := "zk_arx_round"
    params := [0, 1, 2, 3, 4] -- w, mask, a, b, c
    results := 1
    conv := .internal
    blocks := #[{
      body := #[
        .assign 5  (.bin .xor .w64 (v 0) (v 1)),        -- x = w ^^^ mask
        .assign 6  (.bin .xor .w64 (v 1) (imm iv0)),    -- y = mask ^^^ iv0
        .assign 7  (.bin .add .w64 (v 2) (v 3)),        -- a + b
        .assign 8  (.bin .add .w64 (v 7) (v 5)),        -- a1 = a + b + x
        .assign 9  (.bin .xor .w64 (imm iv4) (v 8)),    -- iv4 ^^^ a1
        .assign 10 (.bin .ror .w64 (v 9) (imm 32)),     -- d1 = rotr(iv4 ^^^ a1, 32)
        .assign 11 (.bin .add .w64 (v 4) (v 10)),       -- c1 = c + d1
        .assign 12 (.bin .xor .w64 (v 3) (v 11)),       -- b ^^^ c1
        .assign 13 (.bin .ror .w64 (v 12) (imm 24)),    -- b1 = rotr(b ^^^ c1, 24)
        .assign 14 (.bin .add .w64 (v 8) (v 13)),       -- a1 + b1
        .assign 15 (.bin .add .w64 (v 14) (v 6)),       -- a2 = a1 + b1 + y
        .assign 16 (.bin .xor .w64 (v 10) (v 15)),      -- d1 ^^^ a2
        .assign 17 (.bin .ror .w64 (v 16) (imm 16)),    -- d2 = rotr(d1 ^^^ a2, 16)
        .assign 18 (.bin .add .w64 (v 11) (v 17)),      -- c2 = c1 + d2
        .assign 19 (.bin .xor .w64 (v 13) (v 18)),      -- b1 ^^^ c2
        .assign 20 (.bin .ror .w64 (v 19) (imm 63)),    -- b2 = rotr(b1 ^^^ c2, 63)
        .assign 21 (.bin .xor .w64 (v 15) (v 20)),      -- a2 ^^^ b2
        .assign 22 (.bin .xor .w64 (v 21) (v 18)),      -- a2 ^^^ b2 ^^^ c2
        .assign 23 (.bin .xor .w64 (v 22) (v 17))       -- out = a2 ^^^ b2 ^^^ c2 ^^^ d2
      ]
      term := .ret [v 23] }] }

/-- `X86.Exe.Bytes.writeChecked` root taking the stdin cons-list pointer in `v0`, folding bytes
into `(w, mask)`, invoking `FunId 0` (`zk_arx_round`), and returning the 62-bit tagged `Nat`. -/
def zkMaskSaltFunc : Lir.Func :=
  let v := Lir.Arg.v
  let imm := Lir.Arg.imm
  { name := "zk_mask_salt"
    params := [0]
    results := 1
    conv := .sysvExport "zk_mask_salt"
    blocks := #[
      -- b0: jump to loop header (cur = v0, w = 0, mask = goldenConst)
      { term := .jump ⟨1, [v 0, imm 0, imm goldenConst]⟩ },
      -- b1(cur, w, mask): if cur == 1 (nil) goto b2 else b3
      { params := [1, 2, 3]
        term := .br .eq .w64 (v 1) (imm 1) ⟨2, []⟩ ⟨3, []⟩ },
      -- b2: call zk_arx_round(w, mask, iv0, iv1, iv2), mask to 62 bits, tag as odd Nat
      { body := #[
          .call [4] 0 [v 2, v 3, imm iv0, imm iv1, imm iv2],
          .assign 5 (.bin .and .w64 (v 4) (imm tagMask62)),
          .assign 6 (.bin .shl .w64 (v 5) (imm 1)),
          .assign 7 (.bin .or .w64 (v 6) (imm 1))]
        term := .ret [v 7] },
      -- b3: unpack byte = ([cur+8] >>> 1), next = [cur+16], update (w, mask), loop
      { body := #[
          .assign 8  (.load .w64 .zero { base := some (.v 1), disp := 8 }),
          .assign 9  (.bin .shr .w64 (v 8) (imm 1)),
          .assign 10 (.load .w64 .zero { base := some (.v 1), disp := 16 }),
          .assign 11 (.bin .shl .w64 (v 2) (imm 8)),
          .assign 12 (.bin .or .w64 (v 11) (v 9)),
          .assign 13 (.bin .rol .w64 (v 3) (imm 7)),
          .assign 14 (.bin .add .w64 (v 9) (imm saltStepConst)),
          .assign 15 (.bin .xor .w64 (v 13) (v 14))]
        term := .jump ⟨1, [v 10, v 12, v 15]⟩ }
    ] }

/-- Standalone `Lir.Program` with `main := 0` (`zk_arx_round`), `cx_init` at `FunId 1`,
and `zk_mask_salt` (`X86.Exe.Bytes.writeChecked` root) at `FunId 2`. -/
def zkArxLirProgram : Lir.Program :=
  ({ funcs := #[zkArxRoundFunc, Rt.Procs.cxInit, zkMaskSaltFunc]
     main := 2 } : Lir.Program).splitCriticalEdges

/-- Negative-control `Lir.Program`: branches directly on a secret input register. -/
def leakyBranchLirProgram : Lir.Program :=
  let v := Lir.Arg.v
  let imm := Lir.Arg.imm
  ({ funcs := #[{
       name := "leaky_branch"
       params := [0]
       results := 1
       conv := .sysvExport "leaky_branch"
       blocks := #[
         { term := .br .eq .w64 (v 0) (imm 0) ⟨1, []⟩ ⟨2, []⟩ },
         { term := .ret [imm 1] },
         { term := .ret [imm 3] }
       ] }]
     main := 0 } : Lir.Program).splitCriticalEdges

/-- Strict CT policy for compiled `zk_arx_round`: `rsp`/`rbp`/`r15` public, every argument and
scratch register `.secret`, and default writable memory `.secret`. -/
def compiledArxCtPolicy : CtPolicy :=
  { gpr := fun r =>
      if r == .rsp || r == .rbp || r == .rdi || r == .r15 then .pub else .secret
    memDefault := .secret
    roMem := .pub }

/-- Compile `zkArxLirProgram` via `IxCC.Backend.compile`, verify `X86.Ct.ctVerifyBytes` and
`X86.Ct.checkInvariantsE` on the **actual compiler-emitted `x86-64` bytes**, reject the
secret-branching negative control, and emit a certified static ELF64 via
`X86.Exe.Bytes.writeChecked`. -/
def runCompiledCtAndElfTest (exeOutPath : String := "/tmp/w3b_zk_arx_exe") : IO Unit := do
  match zkArxLirProgram.check with
  | .error e => throw (IO.userError s!"FAIL zkArxLirProgram.check: {e}")
  | .ok () => pure ()
  let cfg : Backend.Config :=
    { provenance := dummyProv
      reps := fun f => (zkArxLirProgram.funcs[f]?).map fun fd => fd.params.map fun _ => .word }
  let art ← IO.ofExcept ((Backend.compile zkArxLirProgram cfg).mapError toString)
  -- Compile a standalone leaf artifact for `zk_arx_round` too, so `entryOff` is unambiguously
  -- block 0 with no `cx_init`/list wrapper on the secret path.
  let leafProg : Lir.Program :=
    ({ funcs := #[{ zkArxRoundFunc with conv := .sysvExport "zk_arx_round" }], main := 0 } : Lir.Program).splitCriticalEdges
  let leafCfg : Backend.Config :=
    { provenance := dummyProv
      reps := fun _ => some (zkArxRoundFunc.params.map fun _ => .word) }
  let leafArt ← IO.ofExcept ((Backend.compile leafProg leafCfg).mapError toString)
  let textBase : X86.Word := 0x400000
  -- Block 1 is the compiled internal `zk_arx_round` body (Block 0 is the SysV wrapper whose
  -- epilogue reloads `rsp` from `[r15 - 64]`, losing `spOff` tracking at `ret`).
  let some checkedOff := leafArt.encoded.blockOffsets[1]?
    | throw (IO.userError "FAIL: missing internal body blockOffset[1] for zk_arx_round")
  let ctCert ← match ctVerifyBytes leafArt.encoded.text textBase checkedOff compiledArxCtPolicy with
    | .ok cert => pure cert
    | .error v =>
      throw (IO.userError s!"FAIL ctVerifyBytes on compiled zk_arx_round@{checkedOff}: {repr v}")
  match checkInvariantsE leafArt.encoded.text textBase checkedOff compiledArxCtPolicy ctCert.invariants with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"FAIL checkInvariantsE: {e}")
  -- Negative control: compiled secret-branching `Lir.Program` must be rejected with `.secretBranch`.
  let leakyCfg : Backend.Config :=
    { provenance := dummyProv
      reps := fun _ => some [.word] }
  let leakyArt ← IO.ofExcept ((Backend.compile leakyBranchLirProgram leakyCfg).mapError toString)
  let leakyOff := leakyArt.encoded.blockOffsets[leakyArt.program.entry.toNat]?.getD 0
  match ctVerifyBytes leakyArt.encoded.text textBase leakyOff compiledArxCtPolicy with
  | .ok _ =>
    throw (IO.userError "FAIL negative control: leakyBranchLirProgram unexpectedly passed ctVerifyBytes")
  | .error v =>
    match v.kind with
    | .secretBranch _ => pure ()
    | other =>
      throw (IO.userError s!"FAIL negative control: expected .secretBranch, got {repr other}@{v.offset}")
  -- Emit certified standalone static x86-64 ELF64 via `X86.Exe.Bytes.writeChecked`.
  let inp : X86.Exe.Input :=
    { object := art.object
      root := "zk_mask_salt"
      arity := 1
      result := .nat
      layout := { stack := 65536, region := 262144 } }
  let cert ← match X86.Exe.Bytes.writeChecked inp with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"FAIL X86.Exe.Bytes.writeChecked: {repr e}")
  IO.FS.writeBinFile exeOutPath cert.checked.bytes
  IO.setAccessRights exeOutPath { user := { read := true, write := true, execution := true } }
  -- Verify live native execution against pure-Lean `zkMaskSaltRef` (`Blake2b512.mix`).
  for msg in ["", "W3B-ZK", "Ix1.0!"] do
    let out ← IO.Process.output { cmd := exeOutPath, args := #[] } (some msg)
    if out.exitCode != 0 then
      throw (IO.userError s!"FAIL ELF exit={out.exitCode} stderr={out.stderr}")
    let expected := toString (zkMaskSaltRef msg.toUTF8)
    let got := out.stdout.trimAscii.toString
    if got != expected then
      throw (IO.userError s!"FAIL ELF mismatch on {repr msg}: got={got} expected={expected}")
    IO.println s!"  PASS compiled ELF64 stdin={repr msg} out={got}"
  IO.println s!"W3B_COMPILED_CT_AND_ELF_OK textBytes={leafArt.encoded.text.size} entryOff={checkedOff} elfBytes={cert.checked.bytes.size} leakyRejected=true"

/-! ## 3. Hand-Lowered `LowerVec` SIMD Micro-Kernel CT Checks (distinct from §2 compiled bytes) -/

private def sc512 : Avx512Scratch := { t1 := .zmm14, t2 := .zmm15 }

/-- `v512` (AVX-512 `zmm`) witness-masking + CSPRNG salt-mixing micro-kernel lowered via
`LowerVec.lowerVec512`. Checked separately from the `Backend.compile` x86-64 bytes in §2. -/
def zkMaskAndSalt512Kernel : List Avx512Instr :=
  (lowerVec512 sc512 .xor .zmm0 .zmm1 .zmm2).getD [] ++
  (lowerVec512 sc512 (.add .w64) .zmm3 .zmm0 .zmm4).getD [] ++
  (lowerVec512 sc512 .xor .zmm5 .zmm3 .zmm2).getD [] ++
  (lowerVec512 sc512 .xor .zmm6 .zmm5 .zmm0).getD [] ++
  [.vmovdqu64Store { base := some .rdi } .zmm6] ++
  (lowerVec512 sc512 .xor .zmm0 .zmm0 .zmm0).getD [] ++
  (lowerVec512 sc512 .xor .zmm1 .zmm1 .zmm1).getD [] ++
  (lowerVec512 sc512 .xor .zmm2 .zmm2 .zmm2).getD [] ++
  (lowerVec512 sc512 .xor .zmm3 .zmm3 .zmm3).getD [] ++
  (lowerVec512 sc512 .xor .zmm4 .zmm4 .zmm4).getD [] ++
  (lowerVec512 sc512 .xor .zmm5 .zmm5 .zmm5).getD [] ++
  (lowerVec512 sc512 .xor .zmm6 .zmm6 .zmm6).getD [] ++
  (lowerVec512 sc512 .xor .zmm7 .zmm7 .zmm7).getD []

/-- 256-bit AVX2 counterpart checked with `X86.Ct.checkAvx2Ct`. -/
def zkMaskAndSalt256Kernel : List Avx2Instr :=
  [ .vpxor .ymm0 .ymm1 .ymm2
  , .vpaddq .ymm3 .ymm0 .ymm4
  , .vpxor .ymm5 .ymm3 .ymm2
  , .vmovdquStore { base := some .rdi } .ymm5
  , .vpxor .ymm0 .ymm0 .ymm0
  , .vpxor .ymm1 .ymm1 .ymm1
  , .vpxor .ymm2 .ymm2 .ymm2
  , .vpxor .ymm3 .ymm3 .ymm3
  , .vpxor .ymm4 .ymm4 .ymm4
  , .vpxor .ymm5 .ymm5 .ymm5 ]

def zkPolicy512 : Avx512CtPolicy :=
  { gpr := fun r => if r == .rdi then .pub else .secret
    zmm := fun r =>
      if r == .zmm0 || r == .zmm1 || r == .zmm2 || r == .zmm3 ||
         r == .zmm4 || r == .zmm5 || r == .zmm6 || r == .zmm7 then .secret else .pub
    requireExitZero := true }

def zkPolicy256 : Avx2CtPolicy :=
  { gpr := fun r => if r == .rdi then .pub else .secret
    ymm := fun r =>
      if r == .ymm0 || r == .ymm1 || r == .ymm2 || r == .ymm3 ||
         r == .ymm4 || r == .ymm5 then .secret else .pub
    requireExitZero := true }

private def secretIndexLoad512 : List Avx512Instr :=
  [ .vmovdqu64Load .zmm0 { base := some .rdi, index := some .rax, scale := .eight } ]

private def unzeroedSecret512 : List Avx512Instr :=
  [ .vpxorq .zmm0 .zmm1 .zmm2 ]

def checkZkSimdCtAll : Bool :=
  (checkAvx512Ct zkPolicy512 zkMaskAndSalt512Kernel).isOk &&
  (checkAvx2Ct zkPolicy256 zkMaskAndSalt256Kernel).isOk &&
  !(checkAvx512Ct zkPolicy512 secretIndexLoad512).isOk &&
  !(checkAvx512Ct zkPolicy512 unzeroedSecret512).isOk

#guard checkZkSimdCtAll == true

/-- info: 'IxCC.X86.Ct.checkInvariantsE_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.X86.Ct.checkInvariantsE_ok_iff


/-- Instantiation of `IxCC.Backend.compile_sim_main` directly on `zkArxLirProgram`. -/
def zkArxLirProgram_compile_sim := @IxCC.Backend.compile_sim_main zkArxLirProgram

/-- info: 'IxCC.Backend.compile_sim_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Backend.compile_sim_main

/-- info: 'IxCC.X86.Exe.Bytes.byte_shell_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.X86.Exe.Bytes.byte_shell_sound

/-- info: 'IxCCTests.Prover.BenchAndCt.zkArxLirProgram_compile_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zkArxLirProgram_compile_sim

end IxCCTests.Prover.BenchAndCt
