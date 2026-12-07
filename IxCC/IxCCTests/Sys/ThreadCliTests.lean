import IxCC.Sys.Thread.Par
import IxCC.X86.Exe.Thread.Proof
import IxCC.Cli.Thread
import IxCC.X86.ELF

/-!
# Parallel Combinators, C2 Read-Only Shared Input & `IxCC.Cli.Thread` Test Suite (`IxCCTests.Sys.ThreadCliTests`)

End-to-end verification of P3 E7 deliverables:
1. **Pure Lean parallel combinators (`IxCC.Sys.Thread.Par`)**:
   - `parMapRange`, `parMap`, `parReduceAssoc` (including non-commutative monoid),
     `parReduce`, `parReduceWithOrder` (reversed/permuted schedules), `parReduceStrided`,
     and `parReduceList` against sequential `List.foldl` / `Nat.fold`.
2. **Full C2 read-only shared input segment (`PF_R` at `sharedInputBase = 0x0C00_0000`)**:
   - 100,000-byte frozen `ByteArray` mapped strictly read-only (`flags = 4`, non-writable and
     non-executable, outside the RX file `PT_LOAD`) with `(ptr, len)` published in `[ctrlBase+32..48)`;
   - Verifies 53 program headers (for `maxThreads = 24`), preserving all 49 separate RW `PT_LOAD`
     segments with exact 4 KiB unmapped MMU guard gaps;
   - Live multi-core concurrent zero-copy byte-sum across **1, 2, 4, 8, 16 real OS threads**
     matching sequential & `Par.parReduceStrided` sum;
   - Live Linux MMU hardware `SIGSEGV` (`exit = 139`) negative control proving any worker write
     to `sharedInputBase` immediately faults;
   - Empty `ByteArray.empty` normalization check (emits 52 program headers with no empty `PT_LOAD`).
3. **`IxCC.Cli.Thread` CLI handler (`runThreadExe`, `buildThreadExe`, `verifyThreadExe`, `parseArgs`)**:
   - Flag parsing, path-clash refusal, bounds validation, help output, exit codes (`0`/`1`/`2`/`3`),
     live ELF generation + independent `verify` subcommand + live multi-core execution of CLI-built ELFs.
-/

set_option autoImplicit false

namespace IxCCTests.Sys.ThreadCliTests

open IxCC
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Par
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.Cli.Thread
open System

/-! ## Helpers -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def dummyProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

private def movI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.mov .w64 r (.imm (UInt64.ofNat v))
private def movR (d s : GPR) : X86.Instr := X86.Instr.mov .w64 d (.reg s)
private def addI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v))
private def addR (d s : GPR) : X86.Instr := X86.Instr.alu .add .w64 d (.reg s)
private def imulR (d s : GPR) : X86.Instr := X86.Instr.imul .w64 d s
private def shlI (r : GPR) (n : Nat) : X86.Instr :=
  .op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)]
private def at_ (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : X86.Instr := X86.Instr.load .w64 d a
private def ld8 (d : GPR) (a : MemAddr) : X86.Instr := X86.Instr.load .w8 d a
private def st8 (a : MemAddr) (s : GPR) : X86.Instr := X86.Instr.store .w8 a s

/-- Minimal worker `.o` (`arity = 3`): `(nThreads, tid, arg) ↦ (tid + 1) * arg + nThreads`. -/
private def buildComputeWorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[movI .rax 0], terminator := .ret },
      { instructions := #[
          movR .r8 .rdx, addI .r8 1, imulR .r8 .rcx, addR .r8 .rsi,
          shlI .r8 1, addI .r8 1, movR .rdx .r8, movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode compute worker failed"
  (ELF.write {
    encoded, entryBlock := 0, exportName := "cx_init",
    exports := [("cx_worker", 1)], provenance := dummyProvenance
  }).mapError fun _ => "ELF.write compute worker failed"

/-- C2 read-only shared-input worker `.o` (`arity = 2`: `(nThreads, tid)`):
Reads `ptr = [ctrlBase + 32]` (`sharedInputBase`), `len = [ctrlBase + 40]`, sums every byte
at strided indices `i = tid, tid + nThreads, ... < len` concurrently with zero copy, and
returns `(status = 0, tagged 2*sum + 1)`. -/
private def buildSharedInputSumWorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0 (`cx_init`): return 0
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): rsi = nThreads, rdx = tid
      --   r8 := ctrlBase; r9 := [r8 + 32] (sharedPtr); r10 := [r8 + 40] (sharedLen)
      --   r11 := tid (index); rax := 0 (byte accumulator)
      { instructions := #[
          movI .r8 ctrlBase,
          ld .r9 (at_ .r8 sharedInputPtrOff),
          ld .r10 (at_ .r8 sharedInputLenOff),
          movR .r11 .rdx,
          movI .rax 0],
        terminator := .jump 2 },
      -- Block 2 (loop header): if r11 >= r10 (len) -> done (blk 4), else body (blk 3)
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .r11, right := .reg .r10 } .unsignedGe 4 3 },
      -- Block 3 (loop body): rcx := byte [r9 + r11]; rax += rcx; r11 += rsi (nThreads)
      { instructions := #[
          ld8 .rcx (at_ .r9 0 (some .r11) .one),
          addR .rax .rcx,
          addR .r11 .rsi],
        terminator := .jump 2 },
      -- Block 4 (done): return tagged 2*rax + 1 in rdx, status = 0 in rax
      { instructions := #[
          shlI .rax 1,
          addI .rax 1,
          movR .rdx .rax,
          movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode shared-input worker failed"
  (ELF.write {
    encoded, entryBlock := 0, exportName := "cx_init",
    exports := [("cx_worker", 1)], provenance := dummyProvenance
  }).mapError fun _ => "ELF.write shared-input worker failed"

/-- Negative-control C2 worker `.o` (`arity = 2`):
- When `tid == 0`: reads byte `[sharedInputBase + 0]` and returns it (succeeds!).
- When `tid == 1`: attempts to WRITE `0x42` to `[sharedInputBase + 0]` — MUST trigger hardware
  `SIGSEGV` (`exit = 139`) because the shared-input `PT_LOAD` is strictly `PF_R` (`flags = 4`)! -/
private def buildSharedInputWriteFaultWorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): r8 := [ctrlBase + 32] (sharedInputBase); if tid == 1 -> blk 2 (fault), else blk 3 (read)
      { instructions := #[movI .r9 ctrlBase, ld .r8 (at_ .r9 sharedInputPtrOff)],
        terminator := Terminator.compare { width := .w64, left := .rdx, right := .imm 1 } .eq 2 3 },
      -- Block 2 (tid == 1): illegal write to PF_R sharedInputBase -> hardware SIGSEGV!
      { instructions := #[movI .rcx 0x42, st8 (at_ .r8 0) .rcx, movI .rax 0, movI .rdx 1],
        terminator := .ret },
      -- Block 3 (tid != 1): legal read of [sharedInputBase + 0] (only tid 0 returns it, others return 0)
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rdx, right := .imm 0 } .eq 4 5 },
      -- Block 4 (tid == 0): read byte [r8 + 0], tag and return
      { instructions := #[ld8 .rax (at_ .r8 0), shlI .rax 1, addI .rax 1, movR .rdx .rax, movI .rax 0],
        terminator := .ret },
      -- Block 5 (tid > 1): return 0
      { instructions := #[movI .rax 0, movI .rdx 1], terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode write-fault worker failed"
  (ELF.write {
    encoded, entryBlock := 0, exportName := "cx_init",
    exports := [("cx_worker", 1)], provenance := dummyProvenance
  }).mapError fun _ => "ELF.write write-fault worker failed"

private def makeFrozenInput (n : Nat) : ByteArray := Id.run do
  let mut arr : ByteArray := ByteArray.emptyWithCapacity n
  for k in [:n] do
    arr := arr.push (UInt8.ofNat ((k * 37 + 13) % 251))
  return arr

private def runElf (exe : FilePath) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := exe.toString, args }
  return (out.exitCode, out.stdout, out.stderr)

/-! ## Main Test Runner -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0

  -- 1. Pure Lean Parallel Combinators (`IxCC.Sys.Thread.Par`)
  for nT in [0, 1, 2, 3, 4, 7, 16] do
    for tot in [0, 1, 5, 17, 64] do
      let f : Nat → Nat := fun i => i * i + 3 * i + 1
      let mapped := parMapRange nT tot f
      let seqMapped := (List.range tot).map f
      checkCond failures s!"parMapRange_T{nT}_N{tot}" (mapped == seqMapped)
        s!"mismatch for nT={nT} tot={tot}"
      let redNat := parReduce nT tot natAddMonoid.op natAddMonoid.unit f
      let seqNat := Nat.fold tot (fun i _ acc => acc + f i) 0
      checkCond failures s!"parReduce_nat_T{nT}_N{tot}" (redNat == seqNat)
        s!"got {redNat}, expected {seqNat}"
      let stridedNat := parReduceStrided nT tot natAddMonoid.op natAddMonoid.unit f
      checkCond failures s!"parReduceStrided_nat_T{nT}_N{tot}" (stridedNat == seqNat)
        s!"got {stridedNat}, expected {seqNat}"
      let revOrder := (List.range (effectiveThreads nT)).reverse
      let permNat := parReduceWithOrder nT tot natAddMonoid.op natAddMonoid.unit f revOrder
      checkCond failures s!"parReduceWithOrder_rev_T{nT}_N{tot}" (permNat == seqNat)
        s!"got {permNat}, expected {seqNat}"
      let fu64 : Nat → UInt64 := fun i => UInt64.ofNat (i * 97 + 11)
      let xorPar := parReduceStrided nT tot u64XorMonoid.op u64XorMonoid.unit fu64
      let xorSeq := (List.range tot).foldl (fun acc i => acc ^^^ fu64 i) 0
      checkCond failures s!"parReduceStrided_xor_T{nT}_N{tot}" (xorPar == xorSeq)
        s!"got {xorPar}, expected {xorSeq}"
      -- Non-commutative associative monoid (List append) with parReduceAssoc:
      let listPar := parReduceAssoc nT tot (· ++ ·) ([] : List Nat) (fun i => [i])
      checkCond failures s!"parReduceAssoc_noncomm_T{nT}_N{tot}" (listPar == List.range tot)
        s!"non-commutative order not preserved"

  let sampleList := List.range 53
  checkCond failures "parMap_list" (parMap 6 (· * 3) sampleList == sampleList.map (· * 3))
    "parMap mismatch"
  checkCond failures "parReduceList_sum"
    (parReduceList 6 (· + ·) 0 (· * 2 + 1) sampleList ==
      sampleList.foldl (fun acc x => acc + (x * 2 + 1)) 0)
    "parReduceList mismatch"

  -- 2. Full C2 Read-Only Shared Input Segment (100,000-byte frozen ByteArray)
  let workDir : FilePath := "/tmp/ixcc-mt-cli-tests"
  IO.FS.createDirAll workDir

  let computeObj ← IO.ofExcept buildComputeWorkerObj
  let sharedSumObj ← IO.ofExcept buildSharedInputSumWorkerObj
  let writeFaultObj ← IO.ofExcept buildSharedInputWriteFaultWorkerObj

  let frozenBytes := makeFrozenInput 100000
  let expectedSum : Nat := frozenBytes.foldl (fun acc b => acc + b.toNat) 0
  let parCheckSum : Nat :=
    parReduceStrided 8 frozenBytes.size natAddMonoid.op natAddMonoid.unit
      (fun i => (frozenBytes.get! i).toNat)
  checkCond failures "parReduceStrided_matches_bytearray_sum" (parCheckSum == expectedSum)
    s!"parCheckSum={parCheckSum} expected={expectedSum}"

  let layout24 : ThreadLayout := { maxThreads := 24, stack := 65536, region := 65536 }

  -- Empty ByteArray normalization: must emit 52 phdrs (no empty PT_LOAD)
  let emptyShCert ← IO.ofExcept ((ThreadShell.writeChecked {
    object := sharedSumObj, root := "cx_worker", arity := 2, reduce := .sum,
    layout := layout24, sharedInput := some ByteArray.empty
  }).mapError Error.render)
  checkCond failures "empty_shared_input_normalized" (emptyShCert.checked.sharedPlan == none)
    "empty shared input should normalize to none"
  match verifyThreadExe emptyShCert.checked.bytes with
  | .error e => checkCond failures "empty_shared_verify" false e
  | .ok sum =>
      checkCond failures "empty_shared_phdr_52" (sum.phdrCount == 52 && !sum.hasSharedInput)
        s!"expected 52 phdrs & hasSharedInput=false, got {repr sum}"

  -- Full 100,000-byte C2 read-only shared input executable
  let sharedCert ← IO.ofExcept ((ThreadShell.writeChecked {
    object := sharedSumObj, root := "cx_worker", arity := 2, reduce := .sum,
    layout := layout24, sharedInput := some frozenBytes
  }).mapError Error.render)
  let writeFaultCert ← IO.ofExcept ((ThreadShell.writeChecked {
    object := writeFaultObj, root := "cx_worker", arity := 2, reduce := .sum,
    layout := layout24, sharedInput := some frozenBytes
  }).mapError Error.render)

  -- Verify 53 phdrs (49 RW PT_LOADs with 4 KiB unmapped gaps + 1 PF_R sharedInput at 0x0C000000)
  match verifyThreadExe sharedCert.checked.bytes with
  | .error e => checkCond failures "c2_shared_verify_elf" false e
  | .ok summary =>
      checkCond failures "c2_shared_phdr_53"
        (summary.phdrCount == 53 && summary.rwSegmentCount == 49 &&
         summary.hasSharedInput && summary.sharedInputSize == 100000 &&
         summary.guardGapsVerified && summary.nonExecStack)
        s!"unexpected summary: {repr summary}"

  match parseMultiPhdr sharedCert.checked.bytes with
  | none => checkCond failures "c2_shared_parseMultiPhdr" false "parseMultiPhdr returned none"
  | some view =>
      let shPhdrs := view.programs.filter fun ph => ph.kind == 1 && ph.address == sharedInputBase
      match shPhdrs with
      | [ph] =>
          let sliceOk := ELFRead.slice sharedCert.checked.bytes ph.offset ph.fileSize == some frozenBytes
          checkCond failures "c2_shared_phdr_pf_r_only"
            (ph.flags == 4 && (ph.flags &&& 2) == 0 && (ph.flags &&& 1) == 0 &&
             ph.offset % 0x1000 == 0 && sliceOk)
            s!"bad shared phdr flags={ph.flags} offset={ph.offset} sliceOk={sliceOk}"
      | _ =>
          checkCond failures "c2_shared_phdr_unique" false s!"found {shPhdrs.length} shared phdrs"

  let sharedExe := workDir / "c2_shared_sum.elf"
  let faultExe := workDir / "c2_shared_write_fault.elf"
  for (p, bs) in [(sharedExe, sharedCert.checked.bytes), (faultExe, writeFaultCert.checked.bytes)] do
    IO.FS.writeBinFile p bs
    IO.setAccessRights p { user := { read := true, write := true, execution := true } }

  -- Live concurrent zero-copy reads across 1, 2, 4, 8, 16 real OS threads
  for n in [1, 2, 4, 8, 16] do
    let (code, out, err) ← runElf sharedExe #[toString n]
    let exp := s!"{expectedSum}\n"
    checkCond failures s!"live_c2_shared_sum_T{n}" (code == 0 && out == exp && err == "")
      s!"exit={code} out={repr out} exp={repr exp} err={repr err}"

  -- Live Linux MMU hardware SIGSEGV negative control on write to PF_R sharedInputBase
  let (cReadOk, outReadOk, errReadOk) ← runElf faultExe #["1"]
  let expByte0 := s!"{(frozenBytes.get! 0).toNat}\n"
  checkCond failures "live_c2_shared_read_ok_T1" (cReadOk == 0 && outReadOk == expByte0 && errReadOk == "")
    s!"exit={cReadOk} out={repr outReadOk} exp={repr expByte0} err={repr errReadOk}"
  let (cWriteFault, _, _) ← runElf faultExe #["4"]
  checkCond failures "live_c2_shared_write_sigsegv_T4" (cWriteFault == 139)
    s!"expected SIGSEGV (139) on write to PF_R sharedInputBase, got exit={cWriteFault}"

  -- 3. `IxCC.Cli.Thread` CLI parsing, refusals & live execution tests
  checkCond failures "cli_parse_help"
    ((parseArgs ["--help"]).toOption.map (·.command) == some .help)
    "help flag failed"
  checkCond failures "cli_parse_refuse_empty" (!(parseArgs []).isOk) "empty args should fail"
  checkCond failures "cli_parse_refuse_clash_obj"
    (!(parseArgs ["--obj", "/tmp/a.o", "-o", "/tmp/a.o"]).isOk)
    "output=obj clash should fail"
  checkCond failures "cli_parse_refuse_clash_shared"
    (!(parseArgs ["--obj", "/tmp/a.o", "--shared-input", "/tmp/in.bin", "-o", "/tmp/in.bin"]).isOk)
    "output=shared-input clash should fail"
  checkCond failures "cli_parse_refuse_threads_0"
    (!(parseArgs ["--obj", "a.o", "-o", "b.elf", "--threads", "0"]).isOk)
    "threads=0 should fail"
  checkCond failures "cli_parse_refuse_threads_65"
    (!(parseArgs ["--obj", "a.o", "-o", "b.elf", "--threads", "65"]).isOk)
    "threads=65 should fail"
  checkCond failures "cli_parse_refuse_arity_1"
    (!(parseArgs ["--obj", "a.o", "-o", "b.elf", "--arity", "1"]).isOk)
    "arity=1 should fail"
  checkCond failures "cli_parse_refuse_bad_reduce"
    (!(parseArgs ["--obj", "a.o", "-o", "b.elf", "--reduce", "mul"]).isOk)
    "bad reduce should fail"

  -- End-to-end `runThreadExe` build + verify + live execution
  let computeObjPath := workDir / "compute_worker.o"
  let sharedObjPath := workDir / "shared_sum_worker.o"
  let frozenPath := workDir / "frozen_input.bin"
  let cliComputeExe := workDir / "cli_compute_xor.elf"
  let cliSharedExe := workDir / "cli_shared_sum.elf"
  let badElfPath := workDir / "corrupt.elf"
  IO.FS.writeBinFile computeObjPath computeObj
  IO.FS.writeBinFile sharedObjPath sharedSumObj
  IO.FS.writeBinFile frozenPath frozenBytes
  IO.FS.writeBinFile badElfPath (ByteArray.mk #[0x00, 0x01, 0x02, 0x03])

  let rcHelp ← runThreadExe ["--help"]
  checkCond failures "cli_run_help_exit0" (rcHelp == 0) s!"got {rcHelp}"

  let rcUsage ← runThreadExe ["--unknown-flag"]
  checkCond failures "cli_run_usage_exit2" (rcUsage == 2) s!"got {rcUsage}"

  let rcMissingExport ← runThreadExe [
    "--obj", computeObjPath.toString, "-o", (workDir / "unused.elf").toString,
    "--root", "does_not_exist", "--arity", "3", "--threads", "8",
    "--stack", "65536", "--region", "65536"
  ]
  checkCond failures "cli_run_declined_exit1" (rcMissingExport == 1) s!"got {rcMissingExport}"

  let rcBadVerify ← runThreadExe ["verify", badElfPath.toString]
  checkCond failures "cli_run_verify_rejected_exit3" (rcBadVerify == 3) s!"got {rcBadVerify}"

  let rcBuildCompute ← IxCC.Cli.Thread.run [
    "thread-exe", "--obj", computeObjPath.toString, "-o", cliComputeExe.toString,
    "--root", "worker", "--arity", "3", "--reduce", "xor", "--threads", "16",
    "--stack", "65536", "--region", "65536", "--stats"
  ]
  checkCond failures "cli_build_compute_exit0" (rcBuildCompute == 0) s!"got {rcBuildCompute}"

  let rcVerifyCompute ← runThreadExe ["verify", cliComputeExe.toString, "--stats"]
  checkCond failures "cli_verify_compute_exit0" (rcVerifyCompute == 0) s!"got {rcVerifyCompute}"

  let rcBuildShared ← runThreadExe [
    "--obj", sharedObjPath.toString, "-o", cliSharedExe.toString,
    "--shared-input", frozenPath.toString,
    "--root", "worker", "--arity", "2", "--reduce", "sum", "--threads", "16",
    "--stack", "65536", "--region", "65536", "--stats"
  ]
  checkCond failures "cli_build_shared_exit0" (rcBuildShared == 0) s!"got {rcBuildShared}"

  let rcVerifyShared ← runThreadExe ["verify", cliSharedExe.toString, "--stats"]
  checkCond failures "cli_verify_shared_exit0" (rcVerifyShared == 0) s!"got {rcVerifyShared}"

  -- Execute CLI-built compute XOR executable live on 8 threads
  let (cXor, outXor, errXor) ← runElf cliComputeExe #["8", "7777"]
  let expXor := (List.range 8).foldl (fun acc tid => acc ^^^ UInt64.ofNat ((tid + 1) * 7777 + 8)) 0
  checkCond failures "cli_live_compute_xor_T8" (cXor == 0 && outXor == s!"{expXor}\n" && errXor == "")
    s!"exit={cXor} out={repr outXor} exp={expXor} err={repr errXor}"

  -- Execute CLI-built C2 shared-input executable live on 8 threads
  let (cSh, outSh, errSh) ← runElf cliSharedExe #["8"]
  checkCond failures "cli_live_shared_sum_T8" (cSh == 0 && outSh == s!"{expectedSum}\n" && errSh == "")
    s!"exit={cSh} out={repr outSh} exp={expectedSum} err={repr errSh}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "ThreadCliTests: ALL PASSED (Par combinators + 100KB C2 PF_R shared input across 1/2/4/8/16 OS threads + live MMU SIGSEGV non-writability control + 53-phdr 4KiB guard gaps + IxCC.Cli.Thread build/verify/refusal/live execution)"
    return 0
  else
    IO.eprintln s!"ThreadCliTests: {nFail} FAILED"
    return 1

end IxCCTests.Sys.ThreadCliTests

def main : IO UInt32 :=
  IxCCTests.Sys.ThreadCliTests.runAll
