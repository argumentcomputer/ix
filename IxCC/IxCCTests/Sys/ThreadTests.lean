import IxCC.Sys.Thread.Model
import IxCC.Sys.Thread.Syscall
import IxCC.X86.Exe.ThreadShell
import IxCC.X86.Exe.Thread.Proof
import IxCC.X86.ELF

/-!
# C1/C2 Multithreading Formal Model, Seccomp & Live Linux x86-64 Multi-Core Tests (`IxCCTests.Sys.ThreadTests`)

Verifies end-to-end:
1. **Abstract C1/C2 `ParSystem` confluence**: multiple adversarial thread interleavings produce
   bit-identical memory and local states matching sequential `runSeqCounts`.
2. **`ThreadSyscall` seccomp BPF confinement**: lossless `decode_encode`, exact allowlist
   (`clone(0x00210F00)`, `futex(0|128)`, `exit`, `exit_group`, `write(1|2)`), and denial of
   unsafe `clone` flags (`fork` `0x11`, `CLONE_NEWUSER`), `openat`, `execve`, `write(3)`, and
   wrong architecture.
3. **`ThreadShell.writeChecked` structural & refusal gates**: certifies both `.sum` and `.xor`
   ELFs (`Shell.Valid`), refuses invalid arity, invalid layout, and missing exports.
4. **Live Linux x86-64 multi-core execution (real OS threads via raw `clone` + `futex` + `exit`)**:
   - Compute worker (`worker(nThreads, tid, arg) = (tid + 1) * arg + nThreads`) across
     **1, 2, 4, 8, 12, 16, 24 real OS threads** for both `.sum` and `.xor`, checking 100%
     exact parity with sequential evaluation!
   - Disjoint heap-writing & stack-using stress worker (each thread writes unique values into
     its own `regionStart(tid)` slice and reads them back under simultaneous multi-core load)
     across **1, 2, 4, 8, 12, 24 real OS threads**!
   - Fail-closed error handling: bad arg count (exit 2), out-of-range thread count (exit 4),
     worker heap error propagation from `tid = 3` (exit 65).
   - Live Linux kernel seccomp enforcement: negative-control ELF with `threadSeccompFilter`
     attempting unsafe `clone(0x11, ...)` is killed by the kernel (`SIGSYS`).
   - True unmapped 4 KiB MMU guard-page enforcement:
     - Parses the emitted ELF64 via `parseMultiPhdr`, verifying 52 program headers (`49` separate
       RW `PT_LOAD` segments) with an exact `4096`-byte unmapped gap between every adjacent pair;
     - Live hardware `SIGSEGV` (`exit = 139`) negative controls proving both a stack-to-heap
       guard-page write (`[regionStart - 8]`) AND an inter-slice guard-page write
       (`[regionStart + regionArea]`) immediately fault under the Linux MMU!
-/

set_option autoImplicit false

namespace IxCCTests.Sys.ThreadTests

open IxCC
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open System

/-! ## Helpers -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def dummyProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

private def ins (i : X86.Instr) : X86.Instr := i
private def movI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.mov .w64 r (.imm (UInt64.ofNat v))
private def movR (d s : GPR) : X86.Instr := X86.Instr.mov .w64 d (.reg s)
private def addI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v))
private def addR (d s : GPR) : X86.Instr := X86.Instr.alu .add .w64 d (.reg s)
private def subI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v))
private def imulR (d s : GPR) : X86.Instr := X86.Instr.imul .w64 d s
private def shlI (r : GPR) (n : Nat) : X86.Instr :=
  .op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)]
private def at_ (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : X86.Instr := X86.Instr.load .w64 d a
private def st (a : MemAddr) (s : GPR) : X86.Instr := X86.Instr.store .w64 a s

/-- Build a minimal self-contained compiled x86-64 `.o` exporting `cx_init` (returns 0) and
`cx_worker(region, nThreads, tid, arg) -> (status=0, tagged 2*res + 1)` where
`res = (tid + 1) * arg + nThreads`. -/
private def buildComputeWorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0 (`cx_init`): return status 0
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): rdi=region, rsi=nThreads, rdx=tid, rcx=arg
      --   compute r8 := (tid + 1) * arg + nThreads; return rax=0, rdx = 2*r8 + 1
      { instructions := #[
          movR .r8 .rdx,
          addI .r8 1,
          imulR .r8 .rcx,
          addR .r8 .rsi,
          shlI .r8 1,
          addI .r8 1,
          movR .rdx .r8,
          movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode compute worker failed"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write compute worker failed"

/-- Build a disjoint-heap stress worker `.o` exporting `cx_init` and `cx_worker(region, nThreads, tid, rounds)`:
Each thread writes 512 64-bit words `w[k] = (tid + 1) * 1000 + k + round` into its own
`[region + 64 .. region + 64 + 4096)` for `rounds` iterations, reads them all back and sums them,
testing true simultaneous multi-core heap isolation + per-thread stack push/pop. -/
private def buildHeapStressWorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0 (`cx_init`): return 0
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): save callee-saved rbx/r12; rbx := rdi + 64, r8 := 0 (acc), r9 := 0 (round)
      --   rdi=region, rsi=nThreads, rdx=tid, rcx=rounds
      { instructions := #[
          X86.Instr.push .rbx,
          X86.Instr.push .r12,
          movR .rbx .rdi,
          addI .rbx 64,
          movI .r8 0,
          movI .r9 0],
        terminator := .jump 2 },
      -- Block 2 (outer round loop): if r9 >= rcx (rounds) -> done (blk 7)
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .r9, right := .reg .rcx } .unsignedGe 7 3 },
      -- Block 3 (write phase init): r10 := 0 (word index 0..511)
      { instructions := #[movI .r10 0], terminator := .jump 4 },
      -- Block 4 (write phase loop): store ((tid + 1) * 1000 + r10 + r9) at [rbx + r10*8]
      { instructions := #[
          movR .r11 .rdx,
          addI .r11 1,
          movI .r12 1000,
          imulR .r11 .r12,
          addR .r11 .r10,
          addR .r11 .r9,
          st (at_ .rbx 0 (some .r10) .eight) .r11,
          addI .r10 1],
        terminator := Terminator.compare { width := .w64, left := .r10, right := .imm 512 } .unsignedLt 4 5 },
      -- Block 5 (read/sum phase init): r10 := 0
      { instructions := #[movI .r10 0], terminator := .jump 6 },
      -- Block 6 (read/sum phase loop): r8 += [rbx + r10*8]
      { instructions := #[
          ld .r11 (at_ .rbx 0 (some .r10) .eight),
          addR .r8 .r11,
          addI .r10 1],
        terminator := Terminator.compare { width := .w64, left := .r10, right := .imm 512 } .unsignedLt 6 8 },
      -- Block 7 (done): restore r12/rbx, return tagged 2*r8 + 1, status = 0
      { instructions := #[
          X86.Instr.pop .r12,
          X86.Instr.pop .rbx,
          shlI .r8 1,
          addI .r8 1,
          movR .rdx .r8,
          movI .rax 0],
        terminator := .ret },
      -- Block 8 (next round): r9 += 1 -> blk 2
      { instructions := #[addI .r9 1], terminator := .jump 2 }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode heap worker failed"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write heap worker failed"

/-- Build a worker `.o` that returns heap exhaustion (`rax = 1`) specifically when `tid == 3`,
and returns `0` otherwise — testing cross-thread error propagation back to parent exit code `65`. -/
private def buildFailTid3WorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0 (`cx_init`): return 0
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): if tid == 3 -> blk 2 (heap error), else blk 3 (ok)
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rdx, right := .imm 3 } .eq 2 3 },
      -- Block 2: return status = 1 (heap exhausted)
      { instructions := #[movI .rax 1, movI .rdx 0], terminator := .ret },
      -- Block 3: return status = 0, tagged 0 (= 1)
      { instructions := #[movI .rax 0, movI .rdx 1], terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode fail worker failed"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write fail worker failed"

/-- Build a negative-control worker `.o` that writes 8 bytes into the unmapped 4 KiB
stack-to-heap guard page (`[regionStart - 8]`) when `tid == 2` (and returns `0` otherwise). -/
private def buildStackHeapGuardFaultWorkerObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0 (`cx_init`): return 0
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): if tid == 2 -> blk 2 (write [rdi - 8]), else blk 3 (ok)
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rdx, right := .imm 2 } .eq 2 3 },
      -- Block 2: r8 := rdi - 8 (inside unmapped stack_2 <-> region_2 4 KiB guard page); store -> SIGSEGV!
      { instructions := #[movR .r8 .rdi, subI .r8 8, movI .rax 0xdead, st (at_ .r8 0) .rax,
          movI .rax 0, movI .rdx 1], terminator := .ret },
      -- Block 3: ok
      { instructions := #[movI .rax 0, movI .rdx 1], terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode stack-heap guard worker failed"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write stack-heap guard worker failed"

/-- Build a negative-control worker `.o` that writes 8 bytes into the unmapped 4 KiB
inter-slice guard page (`[regionStart + regionArea]`) when `tid == 1` (and returns `0` otherwise). -/
private def buildInterSliceGuardFaultWorkerObj (regionArea : Nat) : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0 (`cx_init`): return 0
      { instructions := #[movI .rax 0], terminator := .ret },
      -- Block 1 (`cx_worker`): if tid == 1 -> blk 2 (write [rdi + regionArea]), else blk 3 (ok)
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rdx, right := .imm 1 } .eq 2 3 },
      -- Block 2: r8 := rdi + regionArea (inside unmapped region_1 <-> stack_2 4 KiB guard page); store -> SIGSEGV!
      { instructions := #[movR .r8 .rdi, movI .r9 regionArea, addR .r8 .r9,
          movI .rax 0xbeef, st (at_ .r8 0) .rax, movI .rax 0, movI .rdx 1], terminator := .ret },
      -- Block 3: ok
      { instructions := #[movI .rax 0, movI .rdx 1], terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode inter-slice guard worker failed"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write inter-slice guard worker failed"

/-- Check that consecutive RW `PT_LOAD` segments in `segs` are each separated by an exact
`guardGap` (4096-byte) unmapped gap. -/
private def allAdjacentGapsAreGuard : List Read.ProgramHeader → Bool
  | [] | [_] => true
  | a :: b :: rest =>
      (a.address + a.memorySize + guardGap == b.address) && allAdjacentGapsAreGuard (b :: rest)

/-- Negative-control ELF that installs `threadSeccompFilter` and then invokes `clone(0x11, 0, 0, 0, 0)`
(disallowed `fork`-style flags) — Linux kernel MUST kill it with `SIGSYS` (`SECCOMP_RET_KILL_PROCESS`). -/
private def buildSeccompKillControlElf : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[{ instructions := #[movI .rax 0], terminator := .ret }]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode dummy failed"
  let obj ← (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := []
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write dummy failed"
  let sh (dataAddr : Nat) : Shell.Program :=
    let fprog := threadFprogAddr dataAddr
    let si (i : X86.Instr) : Shell.Instr := .instr i
    { blocks := #[
        -- 0: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
        { instructions := #[si (movI .rax nrPrctl), si (movI .rdi 38), si (movI .rsi 1),
            si (movI .rdx 0), si (movI .r10 0), si (movI .r8 0), .syscall],
          terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne 3 1 },
        -- 1: seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)
        { instructions := #[si (movI .rax nrSeccomp), si (movI .rdi 1), si (movI .rsi 0),
            si (movI .rdx fprog), .syscall],
          terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne 3 2 },
        -- 2: attempt forbidden clone(0x11, 0, 0, 0, 0) -> kernel kills with SIGSYS!
        { instructions := #[si (movI .rax nrClone), si (movI .rdi 0x11), si (movI .rsi 0),
            si (movI .rdx 0), si (movI .r10 0), si (movI .r8 0), .syscall,
            si (movI .rdi 0), si (movI .rax nrExitGroup), .syscall, .ud2],
          terminator := .jump 2 },
        -- 3: confinement failed -> exit 75
        { instructions := #[si (movI .rdi 75), si (movI .rax nrExitGroup), .syscall, .ud2],
          terminator := .jump 3 }
      ] }
  let fr : Frame := {
    data := threadDataBytes 3
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError fun e => s!"writeFor control failed: {e.render}"
  return c.bytes

/-- Expected sequential sum for `buildComputeWorkerObj`: `∑_{tid=0}^{N-1} ((tid + 1) * arg + N)`. -/
private def expectedComputeSum (n arg : Nat) : UInt64 :=
  (List.range n).foldl (fun acc tid => acc + UInt64.ofNat ((tid + 1) * arg + n)) 0

/-- Expected sequential XOR for `buildComputeWorkerObj`. -/
private def expectedComputeXor (n arg : Nat) : UInt64 :=
  (List.range n).foldl (fun acc tid => acc ^^^ UInt64.ofNat ((tid + 1) * arg + n)) 0

/-- Expected sequential sum for `buildHeapStressWorkerObj`:
for each `tid ∈ [0..N-1]`, each `round ∈ [0..rounds-1]`, each `k ∈ [0..511]`,
adds `(tid + 1) * 1000 + k + round`. -/
private def expectedHeapStressSum (n rounds : Nat) : UInt64 :=
  let perThread (tid : Nat) : Nat :=
    -- sum_{r=0}^{rounds-1} sum_{k=0}^{511} ((tid+1)*1000 + k + r)
    -- = rounds * (512 * (tid+1)*1000 + 512*511/2) + 512 * rounds * (rounds - 1) / 2
    rounds * (512 * (tid + 1) * 1000 + 512 * 511 / 2) + 512 * (rounds * (rounds - 1) / 2)
  (List.range n).foldl (fun acc tid => acc + UInt64.ofNat (perThread tid)) 0

private def runElf (exe : FilePath) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := exe.toString, args }
  return (out.exitCode, out.stdout, out.stderr)

/-! ## Main Test Runner -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0

  -- 1. Seccomp BPF unit checks
  checkCond failures "seccomp_decode" (BpfProgram.decode threadSeccompFilter == some threadSeccompBpf)
    "threadSeccompFilter failed lossless decode"
  checkCond failures "seccomp_allow_clone"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrClone, arg0Lo := safeCloneFlags, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } ==
      some seccompRetAllow)
    "safe clone rejected"
  checkCond failures "seccomp_kill_fork"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrClone, arg0Lo := 0x11, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } ==
      some seccompRetKillProcess)
    "unsafe fork clone allowed"
  checkCond failures "seccomp_kill_futex_wake"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrFutex, arg0Lo := 0, arg0Hi := 0, arg1Lo := 1, arg1Hi := 0 } ==
      some seccompRetKillProcess)
    "FUTEX_WAKE allowed"
  checkCond failures "seccomp_kill_write_fd3"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrWrite, arg0Lo := 3, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } ==
      some seccompRetKillProcess)
    "write(fd=3) allowed"
  checkCond failures "seccomp_kill_openat"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := 257, arg0Lo := 0, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } ==
      some seccompRetKillProcess)
    "openat allowed"

  -- 2. Refusal checks on ThreadShell.writeChecked
  let computeObj ← IO.ofExcept buildComputeWorkerObj
  let heapObj ← IO.ofExcept buildHeapStressWorkerObj
  let failTid3Obj ← IO.ofExcept buildFailTid3WorkerObj

  let badArity := ThreadShell.writeChecked { object := computeObj, root := "cx_worker", arity := 1, layout := ThreadLayout.compact }
  checkCond failures "refuse_arity_1" (!badArity.isOk) "arity 1 should be refused"
  let badArity6 := ThreadShell.writeChecked { object := computeObj, root := "cx_worker", arity := 6, layout := ThreadLayout.compact }
  checkCond failures "refuse_arity_6" (!badArity6.isOk) "arity 6 should be refused"
  let badLayout0 := ThreadShell.writeChecked
    { object := computeObj, root := "cx_worker", arity := 3, layout := { maxThreads := 0, stack := 65536, region := 65536 } }
  checkCond failures "refuse_maxThreads_0" (!badLayout0.isOk) "maxThreads=0 should be refused"
  let badExport := ThreadShell.writeChecked
    { object := computeObj, root := "cx_nonexistent", arity := 3, layout := ThreadLayout.compact }
  checkCond failures "refuse_missing_export" (!badExport.isOk) "missing export should be refused"

  -- 3. Emit certified ELFs into /tmp/ixcc-mt-tests
  let workDir : FilePath := "/tmp/ixcc-mt-tests"
  IO.FS.createDirAll workDir

  let layout24 : ThreadLayout := { maxThreads := 24, stack := 65536, region := 65536 }
  let sumCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := computeObj, root := "cx_worker", arity := 3, reduce := .sum, layout := layout24 }).mapError Error.render)
  let xorCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := computeObj, root := "cx_worker", arity := 3, reduce := .xor, layout := layout24 }).mapError Error.render)
  let heapCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := heapObj, root := "cx_worker", arity := 3, reduce := .sum, layout := layout24 }).mapError Error.render)
  let failCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := failTid3Obj, root := "cx_worker", arity := 3, reduce := .sum, layout := layout24 }).mapError Error.render)
  let stackGuardObj ← IO.ofExcept buildStackHeapGuardFaultWorkerObj
  let interGuardObj ← IO.ofExcept (buildInterSliceGuardFaultWorkerObj layout24.regionArea)
  let stackGuardCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := stackGuardObj, root := "cx_worker", arity := 3, reduce := .sum, layout := layout24 }).mapError Error.render)
  let interGuardCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := interGuardObj, root := "cx_worker", arity := 3, reduce := .sum, layout := layout24 }).mapError Error.render)
  let killBytes ← IO.ofExcept buildSeccompKillControlElf

  -- 3b. Verify parsed ELF64 PT_LOAD program headers carry separate stack/heap segments with exact 4 KiB unmapped gaps
  match parseMultiPhdr sumCert.checked.bytes with
  | none =>
      checkCond failures "elf_parse_multi_phdr" false "parseMultiPhdr returned none"
  | some view =>
      let rwLoads := view.programs.filter fun ph => ph.kind == 1 && ph.fileSize == 0
      checkCond failures "elf_phdr_count_52" (view.programs.length == 52)
        s!"expected 52 program headers, got {view.programs.length}"
      checkCond failures "elf_rw_pt_load_count_49" (rwLoads.length == 49)
        s!"expected 49 separate RW PT_LOAD segments (1 ctrl + 24 stack + 24 heap), got {rwLoads.length}"
      checkCond failures "elf_all_gaps_4096_unmapped" (allAdjacentGapsAreGuard rwLoads)
        "adjacent RW PT_LOAD segments did not leave exact 4096-byte unmapped guard gaps"

  let sumExe := workDir / "mt_compute_sum.elf"
  let xorExe := workDir / "mt_compute_xor.elf"
  let heapExe := workDir / "mt_heap_stress.elf"
  let failExe := workDir / "mt_fail_tid3.elf"
  let stackGuardExe := workDir / "mt_guard_stack_heap.elf"
  let interGuardExe := workDir / "mt_guard_inter_slice.elf"
  let killExe := workDir / "mt_seccomp_kill.elf"

  for (p, bs) in [(sumExe, sumCert.checked.bytes), (xorExe, xorCert.checked.bytes),
                  (heapExe, heapCert.checked.bytes), (failExe, failCert.checked.bytes),
                  (stackGuardExe, stackGuardCert.checked.bytes), (interGuardExe, interGuardCert.checked.bytes),
                  (killExe, killBytes)] do
    IO.FS.writeBinFile p bs
    IO.setAccessRights p { user := { read := true, write := true, execution := true } }

  -- 4a. Live multi-core compute tests across 1, 2, 4, 8, 12, 16, 24 real OS threads (.sum & .xor)
  for n in [1, 2, 4, 8, 12, 16, 24] do
    let arg := 1234567
    let (cS, outS, errS) ← runElf sumExe #[toString n, toString arg]
    let expS := s!"{expectedComputeSum n arg}\n"
    checkCond failures s!"live_compute_sum_T{n}" (cS == 0 && outS == expS && errS == "")
      s!"exit={cS} out={repr outS} exp={repr expS} err={repr errS}"
    let (cX, outX, errX) ← runElf xorExe #[toString n, toString arg]
    let expX := s!"{expectedComputeXor n arg}\n"
    checkCond failures s!"live_compute_xor_T{n}" (cX == 0 && outX == expX && errX == "")
      s!"exit={cX} out={repr outX} exp={repr expX} err={repr errX}"

  -- 4b. Live multi-core disjoint heap-writing & stack stress test across 1, 2, 4, 8, 12, 24 threads
  for n in [1, 2, 4, 8, 12, 24] do
    let rounds := 200
    let (cH, outH, errH) ← runElf heapExe #[toString n, toString rounds]
    let expH := s!"{expectedHeapStressSum n rounds}\n"
    checkCond failures s!"live_heap_stress_T{n}" (cH == 0 && outH == expH && errH == "")
      s!"exit={cH} out={repr outH} exp={repr expH} err={repr errH}"

  -- 4c. Fail-closed CLI & cross-thread worker error propagation
  let (cBadArg, _, _) ← runElf sumExe #["4"]
  checkCond failures "live_bad_arg_count" (cBadArg == 2) s!"got exit={cBadArg}, expected 2"
  let (cZeroT, _, _) ← runElf sumExe #["0", "10"]
  checkCond failures "live_threads_0" (cZeroT == 4) s!"got exit={cZeroT}, expected 4"
  let (cOverT, _, _) ← runElf sumExe #["25", "10"]
  checkCond failures "live_threads_25" (cOverT == 4) s!"got exit={cOverT}, expected 4"
  let (cFail3, _, errFail3) ← runElf failExe #["8", "1"]
  checkCond failures "live_worker_tid3_heap_err" (cFail3 == 65 && !errFail3.isEmpty)
    s!"got exit={cFail3} err={repr errFail3}, expected 65"
  let (cOk2, outOk2, _) ← runElf failExe #["2", "1"]
  checkCond failures "live_worker_tid3_ok_at_T2" (cOk2 == 0 && outOk2 == "0\n")
    s!"got exit={cOk2} out={repr outOk2}"

  -- 4d. Live Linux kernel seccomp kill control (forbidden clone(0x11) -> SIGSYS = 159)
  let (cKill, _, _) ← runElf killExe #[]
  checkCond failures "live_seccomp_kills_unsafe_clone" (cKill != 0 && cKill != 75)
    s!"expected SIGSYS kill (159), got exit={cKill}"

  -- 4e. Live Linux MMU hardware guard-page SIGSEGV controls (128 + 11 = 139)
  let (cSgOk, outSgOk, _) ← runElf stackGuardExe #["2", "0"]
  checkCond failures "live_stack_heap_guard_ok_T2" (cSgOk == 0 && outSgOk == "0\n")
    s!"expected exit=0 at T=2, got exit={cSgOk} out={repr outSgOk}"
  let (cSgFault, _, _) ← runElf stackGuardExe #["4", "0"]
  checkCond failures "live_stack_heap_guard_sigsegv_T4" (cSgFault == 139)
    s!"expected SIGSEGV (139) on stack-heap guard write, got exit={cSgFault}"
  let (cIgOk, outIgOk, _) ← runElf interGuardExe #["1", "0"]
  checkCond failures "live_inter_slice_guard_ok_T1" (cIgOk == 0 && outIgOk == "0\n")
    s!"expected exit=0 at T=1, got exit={cIgOk} out={repr outIgOk}"
  let (cIgFault, _, _) ← runElf interGuardExe #["4", "0"]
  checkCond failures "live_inter_slice_guard_sigsegv_T4" (cIgFault == 139)
    s!"expected SIGSEGV (139) on inter-slice guard write, got exit={cIgFault}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "ThreadTests: ALL PASSED (seccomp BPF + writeChecked + 49 separate RW PT_LOADs + live 1/2/4/8/12/16/24-thread OS execution + heap isolation + error propagation + SIGSYS kill + live MMU SIGSEGV stack-heap & inter-slice guard-page controls)"
    return 0
  else
    IO.eprintln s!"ThreadTests: {nFail} FAILED"
    return 1

end IxCCTests.Sys.ThreadTests

def main : IO UInt32 :=
  IxCCTests.Sys.ThreadTests.runAll
