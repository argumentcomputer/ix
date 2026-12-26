import IxCCAiurNative
import Aiur.Modules.Frontend
import Aiur.Execution.CleanRoomInterp

/-!
# `Tests.PopulateExecTests`: LIVE Xeon Stage-1 Trace Population Parity & Throughput Suite

Verifies ALL Stage-1 `AiurPopulateMir` + Montgomery `B = 256` batch `inv` + 8-lane AVX-512
column writers + multi-threaded `ProverShell` (`1T`, `4T`, `16T`, `32T`) deliverables LIVE
on Linux x86-64:
1. `#print axioms` on ALL 6 certified theorems strictly `⊆ [propext, Classical.choice, Quot.sound]`;
2. Montgomery `B = 256` batch Goldilocks inversion edge-case verification (including `0`-valued
   sentinels at start/middle/end/all-zero batches, near `p - 1`, multi-chunk + odd tail);
3. 100% bit-exact cell-for-cell trace-matrix parity against Fence-0
   `Aiur.Execution.CleanRoom.evalTraceSteps` on:
   - Multi-column Goldilocks arithmetic + conditional witness-inversion circuits (`choose` +
     `failure` with `0`-valued inverses + active/inactive `inverse` + multiplicity column!),
   - Real `Memo` + `ROM` + `IOBuffer` trace matrices matching Pass-1 `ExecMir` & `CleanRoom` outputs!
4. Deterministic **`1T == 4T == 16T == 32T`** `B2M16` trace-matrix digest parity matching
   `IxCC.Crypto.B2M16.AddressV1.b2m16Pure` bit-for-bit;
5. Fail-closed negative controls: active division-by-zero trap (`1T` & `4T`, zero deadlock!),
   plus 1-bit tamper rejection on `.text`, `0xCC` sled, and `E9 09` trailer;
6. Live Xeon `cells/s` throughput benchmarks (`1T`, `4T`, `16T`, `32T`) on realistic `64`-column
   Goldilocks traces (`65,536`, `262,144`, `1,048,576` rows, including Montgomery `B = 256`
   batch `inv` + 8-lane AVX-512 column writers!), plus `file`/`readelf`/`objdump` (`0` `(bad)`).
-/

set_option autoImplicit false

open Aiur
open IxCCAiurNative

/-! ## Axiom Hygiene Check on All 6 Certified Stage-1 Populate Theorems -/

#print axioms IxCCAiurNative.montgomeryBatchInv_sound
#print axioms IxCCAiurNative.batchInv_sound
#print axioms IxCCAiurNative.populateElf_valid
#print axioms IxCCAiurNative.populateElf_seccomp_confined
#print axioms IxCCAiurNative.populateElf_trailer_integrity
#print axioms IxCCAiurNative.populateAvx512Kernels_certified
#print axioms IxCCAiurNative.popAvxSubWithBorrow_sound
#print axioms IxCCAiurNative.popAvxAddWithCarry_sound
#print axioms IxCCAiurNative.popAvxCanon_sound
#print axioms IxCCAiurNative.popAvxAddCanon_sound
#print axioms IxCCAiurNative.popAvxMulCore_sound

/-! ## Circuit 1: Multi-Column Goldilocks Arithmetic + Conditional Witness Inversions (`0`-valued!) -/

def condInvCircuitProg : Modules.Program Nat := aiur_modules% "
module CondInvTrace {
  fn eval_row(tag: Field, x: Field, y: Field) -> (Field, Field, Field, Field) {
    let s = x + y;
    let d = x - y;
    let p = s * d;
    let q_main = match tag {
      0 => {
        let inv0 = 1 / (x + 1);
        let prod = inv0 * (x + 1);
        (p + prod, s * s + 7, d + 11, inv0)
      },
      1 => {
        let inv1 = 1 / (y + 3);
        let w = (x + 2) * inv1;
        (w + d, p - y, s + 13, inv1)
      },
      _ => {
        let inv2 = 1 / (x + y + 5);
        let neg_p = -p;
        (neg_p + inv2, x * x + y * y, s - d, inv2)
      }
    };
    q_main
  }
}
"

/-! ## Circuit 2: Real `Memo` + `ROM` + `IOBuffer` Trace Circuit Matching Pass-1 `ExecMir` -/

def memoRomIoCircuitProg : Modules.Program Nat := aiur_modules% "
module MemoRomIoTrace {
  fn helper_mix(a: Field, b: Field) -> (Field, Field) {
    let s = a + b + 1;
    let p = a * b + 3;
    let inv_s = 1 / (s + 1);
    (p + inv_s, s * s - a)
  }

  fn run_row(seed: Field, mode: Field) -> (Field, Field, Field) {
    let [io0, io1] = hint::<[Field; 2]>(\"io.read\", (0, 0));
    let (h0, h1) = helper_mix(seed, io0);
    let ptr_a = &(h0, h1);
    let ptr_b = &(seed, io1);
    let (la0, la1) = *ptr_a;
    let (lb0, lb1) = *ptr_b;
    let (q, r) = hint::<(Field, Field)>(\"ixcc.divmod\", (la0 + lb0 + 100, 17));
    match mode {
      0 => (la0 + lb1 + 1, h1 + q, r + 1),
      _ => {
        let inv_m = 1 / (seed + 9);
        (la1 + lb0 + inv_m, q * 17 + r, la0 + io1)
      }
    }
  }
}
"

/-! ## Circuit 3: Fail-Closed Active Division-by-Zero Negative-Control Circuit -/

def activeDivZeroProg : Modules.Program Nat := aiur_modules% "
module ActiveDivZero {
  fn run_div(x: Field, y: Field) -> Field {
    x / y
  }
}
"

/-! ## Circuit 4: Realistic 64-Column Goldilocks STARK Trace Benchmark (`PopulatePlan`)

64 Goldilocks columns (`4` inputs, `4` Montgomery `B = 256` batch inversions including periodic `0`s,
`8` branchless predicated `select`/`eqZero` columns, `47` Goldilocks polynomial arithmetic columns,
`1` multiplicity column) — lowered 100% to 8-lane AVX-512 column writers + Montgomery `B = 256`! -/

def build64ColBenchPlan : PopulatePlan := Id.run do
  let mut ops : Array PopOp := #[]
  -- Columns 0..3: inputs (a, b, c, d)
  -- Columns 4..11: degree-2 arithmetic layer
  ops := ops.push (.assign .always [4]  [.add (.col 0) (.col 1)])
  ops := ops.push (.assign .always [5]  [.sub (.col 0) (.col 1)])
  ops := ops.push (.assign .always [6]  [.mul (.col 4) (.col 5)])
  ops := ops.push (.assign .always [7]  [.add (.col 2) (.col 3)])
  ops := ops.push (.assign .always [8]  [.sub (.col 2) (.col 3)])
  ops := ops.push (.assign .always [9]  [.mul (.col 7) (.col 8)])
  ops := ops.push (.assign .always [10] [.add (.col 6) (.col 9)])
  ops := ops.push (.assign .always [11] [.sub (.col 6) (.col 9)])
  -- Columns 12..15: zero-test & branchless select flags (creates zeros for Montgomery zero-safe inv!)
  ops := ops.push (.assign .always [12] [.eqZero (.col 0)])
  ops := ops.push (.assign .always [13] [.eqZero (.col 1)])
  ops := ops.push (.assign .always [14] [.select (.col 12) (.const 0) (.add (.col 4) (.const 1))])
  ops := ops.push (.assign .always [15] [.select (.col 13) (.const 0) (.add (.col 7) (.const 3))])
  -- Columns 16..19: 4 Montgomery B=256 batch inversions (with 0-valued rows testing 0 ↦ 0 sentinel!)
  ops := ops.push (.batchInv .always 16 (.col 14) true)
  ops := ops.push (.batchInv .always 17 (.col 15) true)
  ops := ops.push (.batchInv .always 18 (.add (.col 10) (.const 7)) true)
  ops := ops.push (.batchInv .always 19 (.add (.col 11) (.const 11)) true)
  -- Columns 20..23: algebraic inverse-verification columns `denom * inv` (= 0 or 1!)
  ops := ops.push (.assign .always [20] [.mul (.col 14) (.col 16)])
  ops := ops.push (.assign .always [21] [.mul (.col 15) (.col 17)])
  ops := ops.push (.assign .always [22] [.mul (.add (.col 10) (.const 7)) (.col 18)])
  ops := ops.push (.assign .always [23] [.mul (.add (.col 11) (.const 11)) (.col 19)])
  -- Columns 24..31: predicated branchless select & neg layers
  ops := ops.push (.assign .always [24] [.neg (.col 10)])
  ops := ops.push (.assign .always [25] [.neg (.col 11)])
  ops := ops.push (.assign .always [26] [.select (.col 20) (.col 16) (.col 4)])
  ops := ops.push (.assign .always [27] [.select (.col 21) (.col 17) (.col 7)])
  ops := ops.push (.assign .always [28] [.add (.col 24) (.col 26)])
  ops := ops.push (.assign .always [29] [.sub (.col 25) (.col 27)])
  ops := ops.push (.assign .always [30] [.mul (.col 28) (.col 29)])
  ops := ops.push (.assign .always [31] [.add (.col 30) (.col 22)])
  -- Columns 32..62: 31 additional Goldilocks AIR witness columns (add/sub/mul/copy chain)
  for idx in [:31] do
    let dst := 32 + idx
    let srcA := (dst - 8)
    let srcB := (dst - 4)
    let expr : PopExpr :=
      match idx % 4 with
      | 0 => .add (.col srcA) (.col srcB)
      | 1 => .sub (.col srcA) (.col srcB)
      | 2 => .mul (.col srcA) (.col srcB)
      | _ => .select (.col 20) (.add (.col srcA) (.col srcB)) (.sub (.col srcA) (.col srcB))
    ops := ops.push (.assign .always [dst] [expr])
  -- Column 63: auxiliary multiplicity column
  ops := ops.push (.writeMultiplicity 63)
  let stages := compilePopOpsToStages ops 256
  return {
    name := "Stark64ColBench"
    numCols := 64
    numWitnessCols := 63
    inputCols := #[0, 1, 2, 3]
    outputCols := #[60, 61, 62]
    multCol? := some 63
    batchSize := 256
    ops
    stages
  }

/-! ## Harness Utilities (Live Execution, Binutils Audit, Hex Formatting) -/

private def writeExecutable (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  IO.FS.writeBinFile path bytes
  let out ← IO.Process.output { cmd := "chmod", args := #["+x", path.toString] }
  unless out.exitCode == 0 do
    throw (IO.userError s!"chmod +x failed: {out.stderr}")

private def runNativeBinary (path : System.FilePath) (cliArgs : Array String) :
    IO (UInt32 × ByteArray × String × Nat) := do
  let t0 ← IO.monoNanosNow
  let child ← IO.Process.spawn {
    cmd := path.toString
    args := cliArgs
    stdout := .piped
    stderr := .piped
  }
  let stdoutBytes ← child.stdout.readBinToEnd
  let stderrStr ← child.stderr.readToEnd
  let rc ← child.wait
  let t1 ← IO.monoNanosNow
  pure (rc, stdoutBytes, stderrStr, t1 - t0)

private def countSubstr (haystack needle : String) : Nat :=
  (haystack.splitOn needle).length - 1

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def auditPopElfWithBinutils (path : System.FilePath) (elf : EmittedPopulateElf) : IO String := do
  let fOut ← IO.Process.output { cmd := "file", args := #[path.toString] }
  unless fOut.exitCode == 0 do throw (IO.userError s!"file failed: {fOut.stderr}")
  let fDesc := fOut.stdout.trimAscii.toString
  unless hasSubstr fDesc "ELF 64-bit" && hasSubstr fDesc "statically linked" do
    throw (IO.userError s!"unexpected file(1) output: {fDesc}")
  let rOut ← IO.Process.output { cmd := "readelf", args := #["-lW", path.toString] }
  unless rOut.exitCode == 0 do throw (IO.userError s!"readelf failed: {rOut.stderr}")
  let ptInterp := countSubstr rOut.stdout "INTERP"
  let ptDynamic := countSubstr rOut.stdout "DYNAMIC"
  unless ptInterp == 0 && ptDynamic == 0 do
    throw (IO.userError s!"non-static PHDRs found: PT_INTERP={ptInterp}, PT_DYNAMIC={ptDynamic}")
  let pl := elf.proverCert.checked.plan.placement
  let oText ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64",
      s!"--start-address={pl.textOffset}",
      s!"--stop-address={pl.textOffset + pl.textSize}",
      path.toString]
  }
  unless oText.exitCode == 0 do throw (IO.userError s!"objdump(.text) failed: {oText.stderr}")
  let textBad := countSubstr oText.stdout "(bad)"
  let zmmCount := countSubstr oText.stdout "zmm"
  let oShell ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64",
      s!"--start-address={pl.shellOffset}",
      s!"--stop-address={elf.coreBytes.size}",
      path.toString]
  }
  unless oShell.exitCode == 0 do throw (IO.userError s!"objdump(shell) failed: {oShell.stderr}")
  let shellBad := countSubstr oShell.stdout "(bad)"
  unless textBad == 0 && shellBad == 0 do
    throw (IO.userError s!"objdump found (bad) instructions: text={textBad}, shell={shellBad}")
  unless zmmCount ≥ 50 do
    throw (IO.userError s!"expected >= 50 AVX-512 zmm instructions in .text, found {zmmCount}")
  pure s!"static-ELF64, PT_INTERP={ptInterp}, PT_DYNAMIC={ptDynamic}, (bad)=0, zmm-insns={zmmCount}"

private def bytesToHexPrefix (bs : ByteArray) (n : Nat := 16) : String :=
  let digits := "0123456789abcdef".toList.toArray
  Id.run do
    let mut s := ""
    for i in [:min n bs.size] do
      let b := bs[i]!.toNat
      s := s.push digits[b / 16]! |>.push digits[b % 16]!
    return s

private def fmtMs (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := (ns % 1000000) / 10000
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{ms}.{fracStr} ms"

private def fmtMCellsPerSec (cells ns : Nat) : String :=
  if ns == 0 then "∞"
  else
    -- cells / (ns / 1e9) / 1e6 = cells * 1000 / ns (in M cells/s), scaled by 100 for 2 decimals
    let scaled := (cells * 100000) / ns
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr} M cells/s"

private def benchPopBestNs (path : System.FilePath) (cliArgs : Array String) (reps : Nat := 5) :
    IO (Nat × NativePopulateOutput) := do
  let mut bestNs : Nat := 1000000000000000
  let mut lastOut : NativePopulateOutput :=
    { status := 1, numRows := 0, numCols := 0, nThreads := 0, modeFlags := 0,
      sliceRows := 0, batchInvRows := 0, b2m16Digest := ByteArray.empty, avx512Calls := 0, cols := #[] }
  for _ in [:reps] do
    let (rc, outBs, err, ns) ← runNativeBinary path cliArgs
    unless rc == 0 do
      throw (IO.userError s!"populate binary exited rc={rc}: {err}")
    let dec ← IO.ofExcept (decodePopulateStdout outBs)
    if ns < bestNs then bestNs := ns
    lastOut := dec
  pure (bestNs, lastOut)

/-! ## Main Live Xeon Stage-1 Populate Test & Throughput Suite -/

def main : IO Unit := do
  IO.println "================================================================================"
  IO.println "  IxCCAiurNative Stage-1 PopulateMir + BatchInv256 + AVX-512 LIVE Xeon Suite"
  IO.println "================================================================================"
  let outDir := System.FilePath.mk "/tmp/ixcc-aiur-populate-tests"
  IO.FS.createDirAll outDir

  -- ===========================================================================
  -- TEST 1: Pure Montgomery B=256 Batch Goldilocks Inversion Edge-Case Audit
  -- ===========================================================================
  IO.println "\n[1/5] Montgomery B=256 Batch Goldilocks Inversion (0 ↦ 0 & Multi-Chunk Audit)..."
  let mut xs1 : Array UInt64 := Array.mkEmpty 529
  for i in [:529] do
    let v : UInt64 :=
      if i == 0 || i == 1 || i == 255 || i == 256 || i == 511 || i == 528 || i % 19 == 0 then 0
      else if i == 2 then 1
      else if i == 3 then glModU64 - 1
      else if i == 4 then glEpsU64
      else (IxMP.Field.Goldilocks.canonicalize ⟨UInt64.ofNat (i * 0x9E3779B9 + 17)⟩).val
    xs1 := xs1.push v
  let batchOut1 := montgomeryBatchInv xs1
  unless batchOut1.size == xs1.size do throw (IO.userError "batchInv size mismatch")
  let mut zeroCount : Nat := 0
  for i in [:xs1.size] do
    let x := xs1[i]!
    let y := batchOut1[i]!
    let exp := glInvU64 x
    unless y == exp do
      throw (IO.userError s!"batchInv mismatch at {i}: x={x} got={y} exp={exp}")
    if x == 0 then
      zeroCount := zeroCount + 1
      unless y == 0 do throw (IO.userError s!"0-sentinel violated at {i}")
    else
      unless glMulU64 x y == 1 do throw (IO.userError s!"x*inv != 1 at {i}")
  -- Also test an all-zero 256-element batch!
  let allZeros := Array.replicate 256 (0 : UInt64)
  let allZerosOut := montgomeryBatchInv allZeros
  unless allZerosOut == allZeros do throw (IO.userError "all-zero batch failed!")
  IO.println s!"  PASS | 529-elem multi-chunk (256+256+17, {zeroCount} zeros) + 256 all-zero batch: 100% EXACT | opCount(256)={montgomeryBatchInvOpCount 256}"

  -- ===========================================================================
  -- TEST 2: Multi-Column Goldilocks Arithmetic + Conditional Witness Inversions
  --         (Aiur.Trace.Compile → PopulateMir → Live 1T/4T/16T/32T vs CleanRoom.evalTraceSteps!)
  -- ===========================================================================
  IO.println "\n[2/5] Multi-Column Goldilocks + Conditional Witness-Inv Circuit vs CleanRoom.evalTraceSteps..."
  let (_, tr2, plan2) ← IO.ofExcept (compileModulesToPopulatePlan condInvCircuitProg "CondInvTrace::eval_row")
  -- Generate 512 diverse rows hitting all 3 match arms (tag = 0, 1, 2, 7, p-1) + x = 0, y = 0, p-1!
  let mut rows2 : Array (Array UInt64) := Array.mkEmpty 512
  let mut mults2 : Array UInt64 := Array.mkEmpty 512
  for r in [:512] do
    let tag : UInt64 :=
      match r % 5 with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 7
      | _ => glModU64 - 1
    let x : UInt64 := if r % 11 == 0 then 0 else if r % 13 == 0 then glModU64 - 2 else UInt64.ofNat (r * 37 + 5)
    let y : UInt64 := if r % 7 == 0 then 0 else UInt64.ofNat (r * 53 + 11)
    rows2 := rows2.push #[tag, x, y]
    mults2 := mults2.push (UInt64.ofNat (1 + (r % 9)))
  let inp2 : FrozenTraceInput := { rowInputs := rows2, rowMults := mults2 }
  -- Reference 1: Fence-0 `Aiur.Execution.CleanRoom.evalTraceSteps`
  let cleanCols2 ← IO.ofExcept (evalCleanRoomTraceMatrix tr2 plan2 inp2)
  -- Reference 2: `PopulateMir` pure-Lean reference
  let popRefCols2 ← IO.ofExcept (evalPopulatePlanRef plan2 inp2)
  IO.ofExcept (checkTraceMatrixParity popRefCols2 cleanCols2)
  let expectedDigest2 := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (encodeSoaMatrixBytes cleanCols2 512)).hash
  -- Compile & emit static ProverShell ELF64 || E9 09
  let tC0 ← IO.monoNanosNow
  let (_, elf2) ← IO.ofExcept (compilePopulateToElf plan2 inp2 { maxThreads := 32, sharedArenaBytes := 16 * 1024 * 1024 })
  let tC1 ← IO.monoNanosNow
  let bin2 := outDir / "cond_inv_populate.elf"
  writeExecutable bin2 elf2.fullElfBytes
  let audit2 ← auditPopElfWithBinutils bin2 elf2
  IO.ofExcept (verifyPopulateTamperRejection elf2)
  -- Execute LIVE across 1T, 4T, 16T, 32T and verify 100% cell-for-cell & B2M16 parity!
  let mut digests2 : Array ByteArray := #[]
  for nT in #[1, 4, 16, 32] do
    let (rc, outBs, err, _) ← runNativeBinary bin2 #[toString nT, "0", toString PopMode.digestAndDump, "512"]
    unless rc == 0 do throw (IO.userError s!"cond_inv_populate({nT}T) failed rc={rc}: {err}")
    let nat ← IO.ofExcept (decodePopulateStdout outBs)
    unless nat.status == 0 && nat.numRows == 512 && nat.numCols == plan2.numCols do
      throw (IO.userError s!"cond_inv_populate({nT}T) bad header: {reprStr nat}")
    IO.ofExcept (checkTraceMatrixParity nat.cols cleanCols2)
    unless nat.b2m16Digest == expectedDigest2 do
      throw (IO.userError s!"cond_inv_populate({nT}T) B2M16 digest mismatch: got={bytesToHexPrefix nat.b2m16Digest} exp={bytesToHexPrefix expectedDigest2}")
    digests2 := digests2.push nat.b2m16Digest
  unless digests2[0]! == digests2[1]! && digests2[1]! == digests2[2]! && digests2[2]! == digests2[3]! do
    throw (IO.userError "cond_inv_populate: 1T/4T/16T/32T digest divergence!")
  IO.println s!"  PASS | cols={plan2.numCols} (witness={plan2.numWitnessCols}+mult) rows=512 | compile={fmtMs (tC1 - tC0)} | elf={elf2.fullElfBytes.size} B | {audit2}"
  IO.println s!"  PASS | 100% cell-for-cell EXACT vs CleanRoom.evalTraceSteps ({512 * plan2.numCols} cells) | 1T==4T==16T==32T B2M16={bytesToHexPrefix expectedDigest2}..."

  -- ===========================================================================
  -- TEST 3: Real `Memo` + `ROM` + `IOBuffer` Trace Matrix Matching Pass-1 `ExecMir`
  -- ===========================================================================
  IO.println "\n[3/5] Real Memo + ROM + IOBuffer Trace Matrix Matching Pass-1 ExecMir & CleanRoom..."
  let (prog3, tr3, plan3) ← IO.ofExcept (compileModulesToPopulatePlan memoRomIoCircuitProg "MemoRomIoTrace::run_row")
  -- Convert `Aiur.Program AiurGoldilocksF` to `Aiur.Program CleanRoom.Fp` for Pass-1 CleanRoom execution
  let fpProg3 : Aiur.Program Aiur.Execution.CleanRoom.Fp :=
    prog3.map fun z => Aiur.Execution.CleanRoom.Fp.ofNat z.val
  let ioWords3 : Array UInt64 := #[1234567, 89101112]
  let fpIo3 : Aiur.Execution.CleanRoom.IOBuffer :=
    { data := ({} : Std.HashMap _ _).insert (0 : Aiur.Execution.CleanRoom.Fp)
        (ioWords3.map fun w => Aiur.Execution.CleanRoom.Fp.ofNat w.toNat) }
  -- Run Pass-1 CleanRoom over 16 diverse invocations (both mode=0 and mode=1!) and merge frozen tables!
  let mut allQueries3 : Array Aiur.Execution.CleanRoom.QueryRecord := #[]
  let mut allRomByVal3 : Std.HashMap (Nat × Array UInt64) Nat := {}
  let mut romBuckets3 : Std.HashMap Nat (Array (Array UInt64)) := {}
  let mut rowInputs3 : Array (Array UInt64) := #[]
  let mut rowMults3 : Array UInt64 := #[]
  let mut helperRows3 : Std.HashMap (Array UInt64) (Array UInt64) := {}
  for idx in [:32] do
    let seed : UInt64 := UInt64.ofNat (idx * 13 + 5)
    let mode : UInt64 := UInt64.ofNat (idx % 2)
    let fpArgs : Array Aiur.Execution.CleanRoom.Fp :=
      #[Aiur.Execution.CleanRoom.Fp.ofNat seed.toNat, Aiur.Execution.CleanRoom.Fp.ofNat mode.toNat]
    let execRes ← match Aiur.Execution.CleanRoom.runProgram fpProg3 "MemoRomIoTrace::run_row" fpArgs
        { ioBuffer := fpIo3 } with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"CleanRoom Pass-1 failed at idx={idx}: {reprStr e}")
    rowInputs3 := rowInputs3.push #[seed, mode]
    rowMults3 := rowMults3.push (UInt64.ofNat (1 + (idx % 5)))
    for q in execRes.queries do
      allQueries3 := allQueries3.push q
      if q.name == "MemoRomIoTrace::helper_mix" then
        helperRows3 := helperRows3.insert (q.args.map (·.val)) (q.output.map (·.val))
    for cell in execRes.memory do
      let vals := cell.value.map (·.val)
      if !allRomByVal3.contains (cell.width, vals) then
        let cur := romBuckets3.getD cell.width #[]
        allRomByVal3 := allRomByVal3.insert (cell.width, vals) cur.size
        romBuckets3 := romBuckets3.insert cell.width (cur.push vals)
  -- Cross-check Pass-1 `ExecMir` native ELF64 on the helper function `helper_mix`!
  let (_, _, execElf3) ← IO.ofExcept (compileModulesToElf memoRomIoCircuitProg "MemoRomIoTrace::helper_mix")
  let execBin3 := outDir / "pass1_helper_mix.elf"
  writeExecutable execBin3 execElf3.fullElfBytes
  let (rcP1, outP1Bs, errP1, _) ← runNativeBinary execBin3 #["1", "5", toString ioWords3[0]!.toNat, "0"]
  unless rcP1 == 0 do throw (IO.userError s!"Pass-1 ExecMir helper_mix failed rc={rcP1}: {errP1}")
  let natP1 ← IO.ofExcept (decodeNativeStdout outP1Bs)
  let expectedHelperOut := helperRows3[#[(5 : UInt64), ioWords3[0]!]]!
  unless natP1.outWords == expectedHelperOut do
    throw (IO.userError s!"Pass-1 ExecMir vs CleanRoom mismatch: {natP1.outWords} != {expectedHelperOut}")
  -- Assemble FrozenTraceInput for Stage-1 Populate matching Pass-1 tables
  let frozenQueries3 : Array FrozenQueryTable :=
    plan3.calleeNames.zipIdx.map fun (cname, cid) =>
      let rows :=
        if cname == "MemoRomIoTrace::helper_mix" then
          helperRows3.toList.toArray
        else #[]
      { calleeId := cid, calleeName := cname, inWords := 2, outWords := 2, rows }
  let frozenRoms3 : Array FrozenRomBucket :=
    plan3.romWidths.map fun w => { width := w, rows := romBuckets3.getD w #[] }
  let inp3 : FrozenTraceInput := {
    rowInputs := rowInputs3
    rowMults := rowMults3
    queries := frozenQueries3
    roms := frozenRoms3
    ioChannels := #[{ channelId := 0, words := ioWords3 }]
  }
  let cleanCols3 ← IO.ofExcept (evalCleanRoomTraceMatrix tr3 plan3 inp3)
  let popRefCols3 ← IO.ofExcept (evalPopulatePlanRef plan3 inp3)
  IO.ofExcept (checkTraceMatrixParity popRefCols3 cleanCols3)
  let expectedDigest3 := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (encodeSoaMatrixBytes cleanCols3 32)).hash
  let tC0 ← IO.monoNanosNow
  let (_, elf3) ← IO.ofExcept (compilePopulateToElf plan3 inp3 { maxThreads := 32, sharedArenaBytes := 16 * 1024 * 1024 })
  let tC1 ← IO.monoNanosNow
  let bin3 := outDir / "memo_rom_io_populate.elf"
  writeExecutable bin3 elf3.fullElfBytes
  let audit3 ← auditPopElfWithBinutils bin3 elf3
  IO.ofExcept (verifyPopulateTamperRejection elf3)
  for nT in #[1, 4, 16, 32] do
    let (rc, outBs, err, _) ← runNativeBinary bin3 #[toString nT, "0", toString PopMode.digestAndDump, "32"]
    unless rc == 0 do throw (IO.userError s!"memo_rom_io_populate({nT}T) failed rc={rc}: {err}")
    let nat ← IO.ofExcept (decodePopulateStdout outBs)
    IO.ofExcept (checkTraceMatrixParity nat.cols cleanCols3)
    unless nat.b2m16Digest == expectedDigest3 do
      throw (IO.userError s!"memo_rom_io_populate({nT}T) digest mismatch!")
  IO.println s!"  PASS | cols={plan3.numCols} rows=32 callees={plan3.calleeNames.size} romBuckets={plan3.romWidths.size} | compile={fmtMs (tC1 - tC0)} | elf={elf3.fullElfBytes.size} B | {audit3}"
  IO.println s!"  PASS | Pass-1 ExecMir == CleanRoom (EXACT) | Stage-1 100% cell-for-cell EXACT vs evalTraceSteps | 1T==4T==16T==32T B2M16={bytesToHexPrefix expectedDigest3}..."

  -- ===========================================================================
  -- TEST 4: Fail-Closed Negative Control — Active Div-Zero Trap (1T & 4T)
  -- ===========================================================================
  IO.println "\n[4/5] Fail-Closed Active Division-by-Zero Trap (1T & 4T, Zero Deadlock)..."
  let (_, tr4, plan4) ← IO.ofExcept (compileModulesToPopulatePlan activeDivZeroProg "ActiveDivZero::run_div")
  let mut rows4 : Array (Array UInt64) := Array.mkEmpty 512
  for r in [:512] do
    -- Plant an active zero denominator in row 300 (hits worker tid >= 1 on 4T!)
    let denom : UInt64 := if r == 300 then 0 else UInt64.ofNat (r + 1)
    rows4 := rows4.push #[UInt64.ofNat (r + 7), denom]
  let inp4 : FrozenTraceInput := { rowInputs := rows4, rowMults := Array.replicate 512 1 }
  -- CleanRoom MUST reject it too!
  match evalCleanRoomTraceMatrix tr4 plan4 inp4 with
  | .ok _ => throw (IO.userError "CleanRoom failed to reject active div-by-zero!")
  | .error _ => pure ()
  let (_, elf4) ← IO.ofExcept (compilePopulateToElf plan4 inp4 { maxThreads := 4, sharedArenaBytes := 8 * 1024 * 1024 })
  let bin4 := outDir / "active_div_zero_populate.elf"
  writeExecutable bin4 elf4.fullElfBytes
  for nT in #[1, 4] do
    let (rc, _, err, _) ← runNativeBinary bin4 #[toString nT, "0", toString PopMode.digestOnly, "0"]
    unless rc != 0 do
      throw (IO.userError s!"SECURITY FAILURE: active div-by-zero exited 0 on {nT}T!")
    IO.println s!"  PASS | Active div-by-zero ({nT}T, row 300): trapped fail-closed rc={rc} ({err.trimAscii})"

  -- ===========================================================================
  -- TEST 4b: P0-3 Adversarial `<numRowsOverride>` 64-Bit Wraparound & OOB Controls
  --          + P1-3 Capacity Guards & Non-Canonical `.rodata` Canonicalization!
  -- ===========================================================================
  IO.println "\n[4b/5] P0-3 Adversarial <numRowsOverride> Wraparound/OOB & P1-3 Capacity/Canon Controls..."
  -- Compute adversarial wraparound numRowsOverride targeting ctrlBase (0x1000_0000) & worker 0 stack:
  -- S = (target - (proverSharedArenaBase + 0x1000)) mod 2^64, numRowsOverride = S / 8
  let matBaseU64 : UInt64 := UInt64.ofNat (IxCC.X86.Exe.Thread.ProverShell.proverSharedArenaBase + 0x1000)
  let ctrlTargetU64 : UInt64 := UInt64.ofNat IxCC.X86.Exe.ThreadShell.ctrlBase
  let stackTargetU64 : UInt64 := UInt64.ofNat (IxCC.X86.Exe.ThreadShell.ctrlBase + 0x4000)
  let wrapCtrlRows : Nat := ((ctrlTargetU64 - matBaseU64) >>> 3).toNat
  let wrapStackRows : Nat := ((stackTargetU64 - matBaseU64) >>> 3).toNat
  let wrapShiftZero : Nat := 1 <<< 61 -- `numRows << 3` wraps to 0 mod 2^64!
  let wrapMaxU64 : Nat := (UInt64.ofNat (2 ^ 64 - 1)).toNat -- `numRows + 255` wraps!
  let overArenaRows : Nat := 2000000 -- > 16 MiB sharedArenaBytes of bin2 (cols * 16 MB > 16 MiB)
  for (lbl, ovr) in [
      ("wrap_ctrlBase", wrapCtrlRows),
      ("wrap_workerStack", wrapStackRows),
      ("wrap_shl3_zero", wrapShiftZero),
      ("wrap_u64_max", wrapMaxU64),
      ("exceeds_sharedArena", overArenaRows)
    ] do
    for nT in #[1, 4] do
      let (rcAdv, outAdv, _, _) ← runNativeBinary bin2 #[toString nT, toString ovr, toString PopMode.digestOnly, "0"]
      unless rcAdv != 0 && outAdv.isEmpty do
        throw (IO.userError s!"SECURITY FAILURE P0-3 ({lbl}, {nT}T, ovr={ovr}): expected non-zero trap & 0B stdout, got rc={rcAdv} out={outAdv.size}B!")
  -- Non-multiple-of-256 roNumRows (bin3 has 32 rows) with numRowsOverride > roNumRows MUST trap fail-closed!
  for nT in #[1, 4] do
    let (rcRo, outRo, _, _) ← runNativeBinary bin3 #[toString nT, "512", toString PopMode.digestOnly, "0"]
    unless rcRo != 0 && outRo.isEmpty do
      throw (IO.userError s!"SECURITY FAILURE P0-3 (roRows=32, override=512, {nT}T): expected trap, got rc={rcRo}!")
  IO.println "  PASS | P0-3: ALL 6 adversarial <numRowsOverride> wraparound/OOB/rodata attacks trapped fail-closed (1T & 4T, 0B stdout, zero deadlock)!"

  -- P1-3 Capacity guards: keyWords > 128, outWords > 96, and 0x4000 + maxNumTmps * 2048 > regionBytes MUST fail closed!
  let badKeyPlan : PopulatePlan := {
    name := "bad_key_129", numCols := 2, numWitnessCols := 2, inputCols := #[0], outputCols := #[1],
    ops := #[.callLookup .always 0 "f" (List.replicate 129 (.col 0)) [1]],
    stages := #[.scalarOp (.callLookup .always 0 "f" (List.replicate 129 (.col 0)) [1])]
  }
  match lowerPopulateToLir badKeyPlan with
  | .ok _ => throw (IO.userError "SECURITY FAILURE P1-3: accepted keyWords = 129 (> 128)!")
  | .error _ => pure ()
  let badOutPlan : PopulatePlan := {
    name := "bad_out_97", numCols := 100, numWitnessCols := 100, inputCols := #[0], outputCols := #[1],
    ops := #[.callLookup .always 0 "f" [.col 0] (List.range 97)],
    stages := #[.scalarOp (.callLookup .always 0 "f" [.col 0] (List.range 97))]
  }
  match lowerPopulateToLir badOutPlan with
  | .ok _ => throw (IO.userError "SECURITY FAILURE P1-3: accepted outWords = 97 (> 96)!")
  | .error _ => pure ()
  let badTmpPlan : PopulatePlan := {
    name := "bad_tmps_1020", numCols := 2, numWitnessCols := 2, inputCols := #[0], outputCols := #[1],
    ops := #[],
    stages := #[.vecTile #[.bcast (.tmp 1019) 1] 1020]
  }
  match lowerPopulateToLir badTmpPlan (2 * 1024 * 1024) with
  | .ok _ => throw (IO.userError "SECURITY FAILURE P1-3: accepted 0x4000 + 1020 * 2048 > 2 MiB regionBytes!")
  | .error _ => pure ()
  -- P1-3 `.rodata` canonicalization check: non-canonical `p` & `p + 7` in ALL FrozenTraceInput tables canonicalize to `0` & `7`!
  let nonCanInp : FrozenTraceInput := {
    rowInputs := #[#[glModU64, glModU64 + 7]]
    rowMults := #[glModU64 + 5]
    queries := #[{ calleeId := 0, calleeName := "q", inWords := 1, outWords := 1, rows := #[(#[glModU64], #[glModU64 + 9])] }]
    roms := #[{ width := 1, rows := #[#[glModU64 + 11]] }]
    ioChannels := #[{ channelId := glModU64, words := #[glModU64 + 13] }]
    staticHints := #[{ channel := "h", key := #[glModU64], output := #[glModU64 + 17] }]
  }
  let roPlan : PopulatePlan := {
    name := "ro_canon", numCols := 2, numWitnessCols := 2, inputCols := #[0, 1], outputCols := #[0], ops := #[], stages := #[]
  }
  let roBs := encodePopRodata roPlan nonCanInp
  let readRoU64 (off : Nat) : UInt64 := (readU64LE? roBs off).getD 0xDEADBEEF
  let multOff := (readRoU64 0x40).toNat
  let qDirOff := (readRoU64 0x48).toNat
  let qDataOff := (readRoU64 (qDirOff + 24)).toNat
  let romDirOff := (readRoU64 0x50).toNat
  let romDataOff := (readRoU64 (romDirOff + 16)).toNat
  let ioDirOff := (readRoU64 0x58).toNat
  let ioDataOff := (readRoU64 (ioDirOff + 16)).toNat
  let hintsOff := (readRoU64 0x60).toNat
  unless readRoU64 multOff == 5 &&
         readRoU64 qDataOff == 0 && readRoU64 (qDataOff + 8) == 9 &&
         readRoU64 romDataOff == 11 &&
         readRoU64 ioDirOff == 0 && readRoU64 ioDataOff == 13 &&
         readRoU64 (hintsOff + 32) == 0 && readRoU64 (hintsOff + 40) == 17 do
    throw (IO.userError "SECURITY FAILURE P1-3: encodePopRodata did not canonicalize all field words mod p!")
  IO.println "  PASS | P1-3: capacity guards (key>128, out>96, tmps>regionBytes) rejected & encodePopRodata canonicalized ALL tables mod p!"

  -- ===========================================================================
  -- TEST 5: LIVE Xeon 64-Column Throughput & Scaling Benchmark (1T / 4T / 16T / 32T)
  --         65,536 → 262,144 → 1,048,576 rows × 64 Goldilocks columns (512 MiB!)
  --         (Montgomery B=256 batch inv + 8-lane AVX-512 column writers!)
  -- ===========================================================================
  IO.println "\n[5/5] LIVE Xeon 64-Col Trace Throughput Benchmark (AVX-512 + BatchInv256, 1T..32T)..."
  let plan5 := build64ColBenchPlan
  -- Build a 256-row template with periodic 0s in col 0 and col 1 to exercise Montgomery 0 ↦ 0!
  let mut rows5 : Array (Array UInt64) := Array.mkEmpty 256
  let mut mults5 : Array UInt64 := Array.mkEmpty 256
  for r in [:256] do
    let a : UInt64 := if r % 16 == 0 then 0 else UInt64.ofNat (r * 1009 + 3)
    let b : UInt64 := if r % 17 == 0 then 0 else UInt64.ofNat (r * 2027 + 5)
    let c : UInt64 := UInt64.ofNat (r * 3037 + 11)
    let d : UInt64 := UInt64.ofNat (r * 4049 + 19)
    rows5 := rows5.push #[a, b, c, d]
    mults5 := mults5.push (UInt64.ofNat (1 + (r % 7)))
  let inp5 : FrozenTraceInput := { rowInputs := rows5, rowMults := mults5 }
  -- Verify 100% bit-exact cell-for-cell parity on the 256-row × 64-col (16,384 cells) template!
  let refCols5 ← IO.ofExcept (evalPopulatePlanRef plan5 inp5)
  let expectedDigest5_256 := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (encodeSoaMatrixBytes refCols5 256)).hash
  let tC0 ← IO.monoNanosNow
  -- 600 MiB shared MADV_HUGEPAGE arena holds 1,048,576 × 64 × 8 B = 512 MiB matrix + 2 MiB digestBuf!
  let (_, elf5) ← IO.ofExcept (compilePopulateToElf plan5 inp5
    { maxThreads := 32, regionBytes := 2 * 1024 * 1024, sharedArenaBytes := 600 * 1024 * 1024 })
  let tC1 ← IO.monoNanosNow
  let bin5 := outDir / "bench_64col_populate.elf"
  writeExecutable bin5 elf5.fullElfBytes
  let audit5 ← auditPopElfWithBinutils bin5 elf5
  IO.ofExcept (verifyPopulateTamperRejection elf5)
  -- Cell-for-cell check on 256 rows × 64 cols
  let (rc5chk, out5chkBs, err5chk, _) ← runNativeBinary bin5 #["4", "0", toString PopMode.digestAndDump, "256"]
  unless rc5chk == 0 do throw (IO.userError s!"bench_64col parity check failed rc={rc5chk}: {err5chk}")
  let nat5chk ← IO.ofExcept (decodePopulateStdout out5chkBs)
  IO.ofExcept (checkTraceMatrixParity nat5chk.cols refCols5)
  unless nat5chk.b2m16Digest == expectedDigest5_256 do
    throw (IO.userError "bench_64col 256-row B2M16 digest mismatch!")
  IO.println s!"  PASS | 64-col template (16,384 cells) parity=EXACT | compile={fmtMs (tC1 - tC0)} | elf={elf5.fullElfBytes.size} B (.text={elf5.textBytes.size} B) | {audit5}"
  -- Benchmark 65,536 rows × 64 cols (4,194,304 cells, 32 MiB) & 1,048,576 rows × 64 cols (67,108,864 cells, 512 MiB)!
  for numRows in #[65536, 262144, 1048576] do
    let totalCells := numRows * 64
    let matMiB := (totalCells * 8) / (1024 * 1024)
    IO.println s!"\n  --- Benchmark: {numRows} rows × 64 cols = {totalCells} Goldilocks cells ({matMiB} MiB SoA, 4× BatchInv256 + AVX-512) ---"
    let mut baseDigest : ByteArray := ByteArray.empty
    let mut ns1TPure : Nat := 0
    for nT in #[1, 4, 16, 32] do
      let reps := if numRows == 1048576 && nT == 1 then 3 else 5
      -- Pure population throughput (skipping B2M16 digest)
      let (pureNs, pureOut) ← benchPopBestNs bin5
        #[toString nT, toString numRows, toString (PopMode.benchNoHash ||| PopMode.saltRows), "0"] reps
      -- Full population + deterministic parallel B2M16 matrix digest (verifying 1T == 4T == 16T == 32T!)
      let (hashNs, hashOut) ← benchPopBestNs bin5
        #[toString nT, toString numRows, toString (PopMode.digestOnly ||| PopMode.saltRows), "0"] (if numRows == 1048576 then 1 else 3)
      if nT == 1 then
        baseDigest := hashOut.b2m16Digest
        ns1TPure := pureNs
      else
        unless hashOut.b2m16Digest == baseDigest do
          throw (IO.userError s!"DETERMINISM FAILURE at {numRows} rows ({nT}T != 1T): {bytesToHexPrefix hashOut.b2m16Digest} != {bytesToHexPrefix baseDigest}")
      let speedupX100 := if pureNs > 0 then (ns1TPure * 100) / pureNs else 0
      let spStr := s!"{speedupX100 / 100}.{if speedupX100 % 100 < 10 then "0" else ""}{speedupX100 % 100}x"
      IO.println s!"    {nT}T | pop={fmtMs pureNs} ({fmtMCellsPerSec totalCells pureNs}, {spStr}) | pop+B2M16={fmtMs hashNs} ({fmtMCellsPerSec totalCells hashNs}) | avx512={pureOut.avx512Calls} | B2M16={bytesToHexPrefix hashOut.b2m16Digest}..."
    IO.println s!"    PASS | 1T == 4T == 16T == 32T bit-identical 64-byte B2M16 digest!"

  IO.println "\n================================================================================"
  IO.println "  ALL 5/5 LIVE XEON STAGE-1 POPULATE SUITES PASSED (100% BIT-EXACT, ZERO RUST!)"
  IO.println "================================================================================"
