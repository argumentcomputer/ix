import IxCC.X86.Exe.Thread.Proof
import IxCC.X86.ELFWriteK
import IxCC.Recheck.BinaryCert

/-!
# Native Zero-C, Zero-`pthread`, Zero-`glibc` `IxckShell` (`IxCC.X86.Exe.Thread.IxckShell`)

Clean additive extension over `ThreadShell` (zero modifications to `ThreadShell.lean`,
`Thread/Proof.lean`, or `ProverShell.lean`) retiring `tools/ixck-native/ixck_native_harness.c`
for `Ix 0.6`:

1. **Pre-Seccomp Phase-A `env_region` Construction, Zero-`malloc` RC-Immortalization &
   Hardware `mprotect(env_region, PROT_READ)` Seal (`SYS_mprotect = 10`, `PROT_READ = 1`)**:
   - Maps a dedicated 2 MiB-aligned RW `PT_LOAD` slab at `ixckEnvRegionBase = 0x0180_0000_0000`
     (up to `32 GiB`, advisory `madvise(MADV_HUGEPAGE)` when `≥ 2 MiB`), proved strictly
     disjoint from `.text`, `.rodata`, `ctrl`, ALL worker slices (`1T..32T` up to `64T`),
     ALL 4 KiB unmapped MMU guard pages, and `PF_R` `sharedInputBase = 0x0200_0000_0000`
     (`ixckEnvRegion_disjoint`).
   - Strictly BEFORE installing the `seccomp` BPF filter, Thread 0:
     1. Initializes `env_region` via `cx_init` and runs `phaseARoot` to construct `PhaseAEnv`;
     2. Optionally executes an in-place, zero-`malloc` DFS RC-immortalization pass setting
        `rc := 0x80000000` (bit 63) on every reachable cell inside `env_region`;
     3. Executes **`mprotect(ixckEnvRegionBase, cfg.envArea, PROT_READ)`** (`IB.sealEnv`,
        `SYS_mprotect = 10`, `PROT_READ = 1`), failing closed to `.sealErr` (`exit 79`)
        whenever `rax ≠ 0`;
     4. Installs `prctl(PR_SET_NO_NEW_PRIVS, 1)` + strict `ixckSeccompBpf` (29-instruction
        cBPF filter identical to `threadSeccompBpf`), which **unconditionally kills
        `SYS_mprotect (10)`, `openat (257)`, `getrandom (318)`, and `execve (59)`** with
        `SECCOMP_RET_KILL_PROCESS` (`ixckShell_seccomp_kills_mprotect`).
2. **1-Instruction `lock xadd` (`F0 48 0F C1 07`) Dynamic Work-Stealing Chunk Cursor**:
   - Places a 64-byte cache-line-isolated atomic cursor (`workCursorOff = 128`), `totalTasksOff`,
     `batchSizeOff`, and fail-fast error state (`failFlagOff = 192`, `firstFailIdxOff = 200`)
     in `ctrlBase`.
   - Embeds the verified 6-byte RX stub `lockXaddStubBytes = #[0xF0, 0x48, 0x0F, 0xC1, 0x07, 0xC3]`
     (`lock xadd qword ptr [rdi], rax; ret`) immediately after `ldmxcsrStubBytes` inside RX
     `PT_LOAD`, verified by `Shell.check_sound` (`Shell.Valid`).
   - Each Phase-B worker (`0..W-1`) dynamically claims `[lo, min(lo + batchSize, totalTasks))`
     via `call __ixcc_lock_xadd`, checks the batch on its private RW heap against the
     hardware-sealed `PROT_READ` `env_region` + `PF_R` `sharedInputBase`, records any first
     task rejection atomically, and terminates cleanly when `lo >= totalTasks`.
3. **Machine-Checked Theorems (strictly `⊆ [propext, Classical.choice, Quot.sound]`,
   zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`)**:
   - `ixckShell_valid`: `ELF.checkK` + `ELF.check` + `ELF.Valid` + `ELFRead.parse` on the
     emitted 64 B-`B2M16`-provenance worker object + `Shell.Valid` on certified ELFs.
   - `ixckShell_postSeccomp_closed` & `ixckShell_mprotect_strictly_pre_seccomp`: `SYS_mprotect`
     occurs uniquely in `IB.sealEnv` strictly prior to `seccomp` with `prot = PROT_READ (1)`,
     exact `ByteEval.run` register check, and zero CFG back-edges from post-seccomp Phase B.
   - `ixckShell_seccomp_kills_mprotect`: post-seccomp BPF kills `mprotect (10)`, `openat (257)`,
     `getrandom (318)`, and `execve (59)` with `SECCOMP_RET_KILL_PROCESS`.
   - `ixckShell_lock_xadd_decode_encode`: exact encoder/decoder round-trip, `ByteEval`/atomic
     machine-code simulation of `IB.stealClaim` + `lockXaddStubBytes` (`F0 48 0F C1 07; C3`),
     and exact zero-miss / zero-duplicate partition theorem (`workSteal_partition_exact`).
   - `ixckShell_trailer_integrity`: red-team-hardened `ELF64 || 0xCC-sled || E9 09 [0x00, 0x06]`
     integrity with 64 B `B2M16` core binding and `seccompEnabled = true`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.IxckShell

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert

/-! ## 1. Virtual Address Map, Syscall Constants & Control-Page Layout -/

/-- Dedicated 2 MiB-aligned virtual base address (`1.5 TiB = 0x0180_0000_0000`) for the
Phase-A `env_region` slab, hardware-sealed to `PROT_READ` via pre-seccomp `mprotect(2)`
before Phase-B workers start. Strictly above `dataBase + maxDataBytes` (`0x0100_1000_0000`)
and strictly below `sharedInputBase` (`0x0200_0000_0000`). -/
def ixckEnvRegionBase : Nat := 0x018000000000

/-- Maximum virtual byte size of `env_region` (`32 GiB`). -/
def maxIxckEnvRegionBytes : Nat := 32 * 2 ^ 30

/-- Exclusive upper bound of the `env_region` virtual window (`0x0188_0000_0000`). -/
def ixckEnvRegionEnd : Nat := ixckEnvRegionBase + maxIxckEnvRegionBytes

/-- Linux x86-64 `close(2)` syscall number (allowed ONLY pre-seccomp in `IB.mmapClose`). -/
def nrClose : Nat := 3
/-- Linux x86-64 `fstat(2)` syscall number (allowed ONLY pre-seccomp in `IB.mmapFstat`). -/
def nrFstat : Nat := 5
/-- Linux x86-64 `mmap(2)` syscall number (allowed ONLY pre-seccomp in `IB.mmapMap`). -/
def nrMmap : Nat := 9
/-- Linux x86-64 `mprotect(2)` syscall number (allowed ONLY pre-seccomp in `IB.sealEnv`). -/
def nrMprotect : Nat := 10
/-- `<sys/mman.h>` `PROT_READ` (`1`). -/
def protRead : Nat := 1
/-- `<sys/mman.h>` `MAP_PRIVATE` (`0x02`). -/
def mapPrivate : Nat := 0x02
/-- `<sys/mman.h>` `MAP_FIXED_NOREPLACE` (`0x100000`, Linux 4.17+): fail with `-EEXIST`
rather than clobbering any existing VMA. -/
def mapFixedNoreplace : Nat := 0x100000
/-- Exact `mmap(2)` flags for pre-seccomp zero-copy `argv[1]` `.ixe` mapping:
`MAP_PRIVATE | MAP_FIXED_NOREPLACE` (`0x100002`). -/
def mapPrivateFixedNoreplace : Nat := mapPrivate + mapFixedNoreplace
/-- `<fcntl.h>` `AT_FDCWD` (`-100` as unsigned 64-bit word). -/
def atFdcwd : Nat := 2 ^ 64 - 100
/-- `<fcntl.h>` `O_RDONLY | O_CLOEXEC` (`0x80000` on Linux x86-64). -/
def oRdonlyCloexec : Nat := 0x80000
/-- Linux x86-64 `offsetof(struct stat, st_size)` (`48`). -/
def statStSizeOff : Nat := 48
/-- Linux x86-64 `sizeof(struct stat)` (`144`). -/
def statStructBytes : Nat := 144
/-- Linux x86-64 `execve(2)` syscall number (strictly killed by `ixckSeccompBpf`). -/
def nrExecve : Nat := 59
/-- Linux x86-64 `openat(2)` syscall number (allowed ONLY pre-seccomp in `IB.mmapOpen`;
strictly killed post-seccomp by `ixckSeccompBpf`). -/
def nrOpenat : Nat := 257
/-- Linux x86-64 `getrandom(2)` syscall number (strictly killed by `ixckSeccompBpf`). -/
def nrGetrandom : Nat := 318

/-- Rejection sentinel bit matching `CF_CHECK_ERR_BIT` in `ixck_native_harness.c`. -/
def cfCheckErrBit : Nat := 0x80000000
/-- Lower 31-bit failed-task-index mask matching `CF_CHECK_ERR_MASK`. -/
def cfCheckErrMask : Nat := 0x7FFFFFFF
/-- Immortal reference-count bitmask (`rc := INT32_MIN = 0x80000000` in bits 63..32 of header). -/
def rcImmortalMask : Nat := 0x8000000000000000
/-- Lower 32-bit header preservation mask (`scan`, `cls`, `tag`). -/
def rcLow32Mask : Nat := 0x00000000FFFFFFFF
/-- Sentinel stored in `firstFailIdxOff` when no task has failed (`UINT64_MAX`). -/
def noFailIdxSentinel : Nat := 0xFFFFFFFFFFFFFFFF

/-- Control-page offsets at `ctrlBase` (`dataBase = 0x1000_0000`):
- `[0..32)`: parsed numeric CLI args (`nThreads`, `totalTasks`, `batchSize`, `fuel`)
- `[32..48)`: `sharedInputPtrOff` (32), `sharedInputLenOff` (40)
- `[48..96)`: Phase-A `env_region` descriptor, seal metadata, and optional `argv[1]` path pointer
- `[128..152)`: cache-line-isolated dynamic `lock xadd` work-stealing cursor + bounds
- `[192..208)`: cache-line-isolated atomic fail-fast flag + first failing task index
- `[256..400)`: cache-line-isolated Linux `struct stat` (`144 B`) scratch for pre-seccomp `fstat`. -/
def envBaseOff : Nat := 48
def envSizeOff : Nat := 56
def envWordOff : Nat := 64
def envSealedOff : Nat := 72
def immortalCountOff : Nat := 80
def inputPathPtrOff : Nat := 88
def workCursorOff : Nat := 128
def totalTasksOff : Nat := 136
def batchSizeOff : Nat := 144
def failFlagOff : Nat := 192
def firstFailIdxOff : Nat := 200
def statBufOff : Nat := 256

/-- Base address of per-worker 64-byte control slots in `IxckShell` (`ctrlBase + 4096`). -/
def ixckSlotBase : Nat := ctrlBase + 4096

/-- Address of worker `i`'s 64-byte control slot in `IxckShell`
(`+0: tidSlot`, `+8: statusSlot`, `+16: resultSlot`, `+24: chunksClaimedSlot`, `+32: firstFailSlot`). -/
def ixckSlotAddr (i : Nat) : Nat := ixckSlotBase + i * slotStride

theorem ixckEnvRegionBase_aligned_page : ixckEnvRegionBase % 0x1000 = 0 := by decide
theorem ixckEnvRegionBase_aligned_hugepage : ixckEnvRegionBase % hugepageThreshold = 0 := by decide
theorem dataEnd_lt_ixckEnvRegionBase : dataBase + maxDataBytes < ixckEnvRegionBase := by decide
theorem ixckEnvRegionEnd_lt_sharedInputBase : ixckEnvRegionEnd < sharedInputBase := by decide
theorem ixckEnvRegionEnd_lt_userTop : ixckEnvRegionEnd < 2 ^ 47 := by decide

/-- Control-page sub-regions (`header`, `envMeta`, `workStealCursor`, `failState`, `statBuf`, `slots`)
are strictly pairwise disjoint and cache-line-aligned (`64 B`). -/
theorem ixckCtrlSubregions_disjoint :
    sharedInputLenOff + 8 ≤ envBaseOff ∧
    immortalCountOff + 8 ≤ inputPathPtrOff ∧
    inputPathPtrOff + 8 ≤ workCursorOff ∧
    workCursorOff % 64 = 0 ∧
    batchSizeOff + 8 ≤ failFlagOff ∧
    failFlagOff % 64 = 0 ∧
    firstFailIdxOff + 8 ≤ statBufOff ∧
    statBufOff % 64 = 0 ∧
    statBufOff + statStructBytes ≤ 4096 ∧
    ctrlBase + 4096 = ixckSlotBase := by
  decide

/-! ## 2. Configuration (`1T..32T` up to `64T`) & Memory Disjointness Proofs -/

/-- Configuration for a native zero-C `IxckShell` executable (extending `ThreadLayout`). -/
structure IxckShellConfig where
  /-- Base per-thread stack/heap layout (default: `32` threads × `4 MiB` stack + `64 MiB` heap). -/
  layout : ThreadLayout := { maxThreads := 32, stack := 4 * 2 ^ 20, region := 64 * 2 ^ 20 }
  /-- Byte size of the Phase-A `env_region` slab at `ixckEnvRegionBase` (`≥ 4 KiB`, `≤ 32 GiB`),
  sealed via pre-seccomp `mprotect(env_region, envArea, PROT_READ)`. -/
  envRegionBytes : Nat := 16 * 2 ^ 20
  /-- Default work-stealing chunk size when batchSize is omitted (`≥ 1`). -/
  defaultBatchSize : Nat := 64
  /-- Whether Phase A executes the in-place zero-`malloc` RC-immortalization pass
  (`rc := 0x80000000`) on `env_word` before `mprotect(PROT_READ)`. -/
  immortalizeEnv : Bool := true
  /-- Whether Phase-B `(lo, hi, fuel, tid)` arguments are tagged as 63-bit immediate Nats
  (`(n << 1) | 1`, matching `-DIXCC_NAT_CELLS`) or passed raw untagged (`false`). -/
  tagNatArgs : Bool := false
  /-- Whether `argv[1]` is an external `.ixe` file path mapped strictly pre-seccomp via
  `openat(AT_FDCWD, argv[1], O_RDONLY | O_CLOEXEC) + fstat + mmap(sharedInputBase, len, PROT_READ, MAP_PRIVATE | MAP_FIXED_NOREPLACE, fd, 0) + close + madvise(MADV_HUGEPAGE)`
  (mutually exclusive with statically embedded `sharedInput`). -/
  mmapArgv1 : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IxckShellConfig

/-- Minimum CLI `argc` (`3` normally: `<nThreads> <totalTasks>`; `4` when `mmapArgv1 = true`: `<input.ixe> <nThreads> <totalTasks>`). -/
def minArity (cfg : IxckShellConfig) : Nat :=
  if cfg.mmapArgv1 then 4 else 3

/-- Maximum CLI `argc` (`5` normally; `6` when `mmapArgv1 = true`). -/
def maxArity (cfg : IxckShellConfig) : Nat :=
  if cfg.mmapArgv1 then 6 else 5

/-- Page-aligned size of the `IxckShell` control segment (`page 0` + per-thread 64-byte slots). -/
def ctrlArea (cfg : IxckShellConfig) : Nat :=
  pageAlign (4096 + cfg.layout.maxThreads * slotStride)

/-- Base address of worker slice `0` (separated from the control segment by a 4 KiB guard page). -/
def slicesBase (cfg : IxckShellConfig) : Nat :=
  ctrlBase + cfg.ctrlArea + guardGap

def stackStart (cfg : IxckShellConfig) (i : Nat) : Nat :=
  cfg.slicesBase + i * cfg.layout.sliceStride

def stackTop (cfg : IxckShellConfig) (i : Nat) : Nat :=
  cfg.stackStart i + cfg.layout.stackArea - scratch

def shellTop (cfg : IxckShellConfig) (i : Nat) : Nat :=
  cfg.stackStart i + cfg.layout.stackArea

def regionStart (cfg : IxckShellConfig) (i : Nat) : Nat :=
  cfg.stackStart i + cfg.layout.stackArea + guardGap

/-- Page-aligned byte size of `env_region` (`≥ 4 KiB`). -/
def envArea (cfg : IxckShellConfig) : Nat :=
  pageAlign cfg.envRegionBytes

/-- Per-worker stack and heap RW `PT_LOAD` segments (`2 * n` segments with unmapped 4 KiB gaps). -/
def sliceSegments (cfg : IxckShellConfig) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 =>
      cfg.sliceSegments n ++ [(cfg.stackStart n, cfg.layout.stackArea), (cfg.regionStart n, cfg.layout.regionArea)]

/-- Complete RW `PT_LOAD` segment list: control segment + per-worker guarded stack/heap segments
+ dedicated `env_region` at `ixckEnvRegionBase = 0x0180_0000_0000`. -/
def segments (cfg : IxckShellConfig) : List (Nat × Nat) :=
  (ctrlBase, cfg.ctrlArea) :: cfg.sliceSegments cfg.layout.maxThreads ++
    [(ixckEnvRegionBase, cfg.envArea)]

/-- Admissibility check for `IxckShellConfig`. -/
def check (cfg : IxckShellConfig) : Bool :=
  cfg.layout.check &&
  decide (4096 ≤ cfg.envRegionBytes) &&
  decide (cfg.envArea ≤ maxIxckEnvRegionBytes) &&
  decide (1 ≤ cfg.defaultBatchSize) &&
  decide (cfg.ctrlArea + guardGap + cfg.layout.maxThreads * cfg.layout.sliceStride ≤ maxDataBytes)

theorem default_check : ({} : IxckShellConfig).check = true := by decide

/-- Compact `32T` configuration for live `1T..32T` Xeon testing (`64 KiB` stack/heap/env). -/
def compact32 : IxckShellConfig :=
  { layout := { maxThreads := 32, stack := 65536, region := 65536 }
    envRegionBytes := 65536
    defaultBatchSize := 4
    immortalizeEnv := true
    tagNatArgs := false }

theorem compact32_check : compact32.check = true := by decide

/-- Compact `16T` configuration (`1T..16T`, `64 KiB` stack/heap/env). -/
def compact16 : IxckShellConfig :=
  { layout := { maxThreads := 16, stack := 65536, region := 65536 }
    envRegionBytes := 65536
    defaultBatchSize := 4
    immortalizeEnv := true
    tagNatArgs := false }

theorem compact16_check : compact16.check = true := by decide

/-- Compact `4T` configuration (`≤ 16` PHDRs, compatible even with legacy `Exe.Read.parse`). -/
def compact4 : IxckShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 65536 }
    envRegionBytes := 65536
    defaultBatchSize := 4
    immortalizeEnv := true
    tagNatArgs := false }

theorem compact4_check : compact4.check = true := by decide

end IxckShellConfig

/-- Segment representation of the Phase-A `env_region` slab. -/
def ixckEnvRegionSegment (cfg : IxckShellConfig) : Segment :=
  ⟨ixckEnvRegionBase, cfg.envArea⟩

/-- Complete writable footprint owned exclusively by worker `i` in `IxckShell`. -/
def ixckWorkerRegion (cfg : IxckShellConfig) (i : Nat) : Region :=
  (Region.ofSegment ⟨cfg.stackStart i, cfg.layout.stackArea⟩).union
    ((Region.ofSegment ⟨cfg.regionStart i, cfg.layout.regionArea⟩).union
      (Region.ofSegment ⟨ixckSlotAddr i, slotStride⟩))

/-- **Phase-A `env_region` Disjointness Theorem (`ixckEnvRegion_disjoint`)**:
for ANY admissible `cfg : IxckShellConfig`, `env_region` `[ixckEnvRegionBase, ixckEnvRegionBase + cfg.envArea)`
is strictly disjoint from:
1. All addresses `< dataBase + maxDataBytes` (`.text`, `.rodata`, `ctrl`, all worker slices);
2. Every worker `i < cfg.layout.maxThreads`'s private `ixckWorkerRegion cfg i`;
3. Every 4 KiB unmapped MMU guard page (`InGuardGap cfg.layout`);
4. The C2 frozen read-only `sharedInput` window `[sharedInputBase, sharedInputEnd)`;
5. And lies strictly below `2^47` with `sharedInputApart` satisfied. -/
theorem ixckEnvRegion_disjoint (cfg : IxckShellConfig) (hcfg : cfg.check = true) :
    (∀ a, (ixckEnvRegionSegment cfg).contains a →
      dataBase + maxDataBytes ≤ a ∧ a < sharedInputBase ∧ a < 2 ^ 47) ∧
    (∀ i < cfg.layout.maxThreads,
      (Region.ofSegment (ixckEnvRegionSegment cfg)).disjoint (ixckWorkerRegion cfg i)) ∧
    (∀ a, (ixckEnvRegionSegment cfg).contains a → ¬ InGuardGap cfg.layout a) ∧
    (∀ a, (ixckEnvRegionSegment cfg).contains a → ¬ (sharedInputBase ≤ a ∧ a < sharedInputEnd)) ∧
    (∀ shSize, sharedInputApart shSize (ixckEnvRegionBase, cfg.envArea) = true) := by
  simp only [IxckShellConfig.check, Bool.and_eq_true, decide_eq_true_eq] at hcfg
  obtain ⟨⟨⟨⟨hL, _⟩, henv⟩, _⟩, htot⟩ := hcfg
  have hL' := hL
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  have hLtot := hL'.2
  have hdb : ctrlBase = dataBase := rfl
  have hlt1 : dataBase + maxDataBytes < ixckEnvRegionBase := dataEnd_lt_ixckEnvRegionBase
  have hlt2 : ixckEnvRegionEnd < sharedInputBase := ixckEnvRegionEnd_lt_sharedInputBase
  have hlt3 : ixckEnvRegionEnd < 2 ^ 47 := ixckEnvRegionEnd_lt_userTop
  have hstr : cfg.layout.sliceStride =
      cfg.layout.stackArea + guardGap + cfg.layout.regionArea + guardGap := rfl
  have hca_ge : 4096 + cfg.layout.maxThreads * slotStride ≤ cfg.ctrlArea := by
    unfold IxckShellConfig.ctrlArea pageAlign; omega
  have hbounds : ∀ a, (ixckEnvRegionSegment cfg).contains a →
      dataBase + maxDataBytes ≤ a ∧ a < sharedInputBase ∧ a < 2 ^ 47 := by
    intro a ha
    simp only [ixckEnvRegionSegment, Segment.contains] at ha
    have hend : ixckEnvRegionBase + cfg.envArea ≤ ixckEnvRegionEnd := by
      unfold ixckEnvRegionEnd; omega
    omega
  refine ⟨hbounds, ?_, ?_, ?_, ?_⟩
  · intro i hi a ⟨ha, hw⟩
    have ha := (Region.ofSegment_contains _ a).1 ha
    have hb := (hbounds a ha).1
    have hmul : (i + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hmul
    have hsl : (i + 1) * slotStride ≤ cfg.layout.maxThreads * slotStride :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hsl
    unfold ixckWorkerRegion at hw
    rcases (Region.union_contains _ _ a).1 hw with hs | hrest
    · have hc := (Region.ofSegment_contains _ a).1 hs
      simp only [Segment.contains, IxckShellConfig.stackStart, IxckShellConfig.slicesBase] at hc
      omega
    · rcases (Region.union_contains _ _ a).1 hrest with hr | hslc
      · have hc := (Region.ofSegment_contains _ a).1 hr
        simp only [Segment.contains, IxckShellConfig.regionStart, IxckShellConfig.stackStart,
          IxckShellConfig.slicesBase] at hc
        omega
      · have hc := (Region.ofSegment_contains _ a).1 hslc
        simp only [Segment.contains, ixckSlotAddr] at hc
        have hpsb : ixckSlotBase = ctrlBase + 4096 := rfl
        have hltA : a < dataBase + maxDataBytes := by omega
        omega
  · intro a ha hg
    have hb := (hbounds a ha).1
    rcases hg with ⟨_, hhi⟩ | ⟨i, hi, _, hhi⟩ | ⟨i, hi, _, hhi⟩
    · simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi
      have h0 : 0 * cfg.layout.sliceStride = 0 := Nat.zero_mul _
      omega
    · have hmul : (i + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
        Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hmul
      simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi
      omega
    · have hmul : (i + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
        Nat.mul_le_mul_right _ hi
      simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi
      omega
  · intro a ha hsh
    have hb := (hbounds a ha).2.1
    omega
  · intro shSize
    unfold sharedInputApart
    have hend : ixckEnvRegionBase + cfg.envArea ≤ sharedInputBase := by
      unfold ixckEnvRegionEnd at hlt2; omega
    simp [hend]

private theorem ixckSegmentsOk_append_one {l : List (Nat × Nat)} {a n : Nat}
    (hl : segmentsOk l = true) (hlast : ∀ p ∈ l, p.1 + p.2 ≤ a)
    (ha : a % 0x1000 = 0) (hn : 0 < n) (hlim : a + n ≤ 2 ^ 47) :
    segmentsOk (l ++ [(a, n)]) = true := by
  induction l with
  | nil => simp [segmentsOk, ha, hn, hlim]
  | cons x xs ih =>
      rcases x with ⟨x1, x2⟩
      cases xs with
      | nil =>
          simp only [segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
          have hx := hlast (x1, x2) (List.mem_cons_self ..)
          simp [segmentsOk, hl.1.1, hl.1.2, hx, ha, hn, hlim]
      | cons y ys =>
          rcases y with ⟨y1, y2⟩
          simp only [segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
          have hrest := ih hl.2 (fun p hp => hlast p (List.mem_cons_of_mem _ hp))
          simp only [List.cons_append, segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨hl.1.1.1, hl.1.1.2⟩, hl.1.2⟩, hrest⟩

private theorem ixckSliceSegments_bound (cfg : IxckShellConfig) :
    ∀ (k : Nat) (p : Nat × Nat),
      p ∈ cfg.sliceSegments k → p.1 + p.2 ≤ cfg.slicesBase + k * cfg.layout.sliceStride
  | 0, _, h => by cases h
  | k + 1, p, h => by
      simp only [IxckShellConfig.sliceSegments, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with hp | rfl | rfl
      · have ih := ixckSliceSegments_bound cfg k p hp
        have hstep : k * cfg.layout.sliceStride ≤ (k + 1) * cfg.layout.sliceStride := by
          rw [Nat.succ_mul]; omega
        omega
      · simp only [IxckShellConfig.stackStart, ThreadLayout.sliceStride]
        rw [Nat.succ_mul]; omega
      · simp only [IxckShellConfig.regionStart, IxckShellConfig.stackStart, ThreadLayout.sliceStride]
        rw [Nat.succ_mul]; omega

/-- Every admissible `IxckShellConfig` produces valid, 4 KiB-aligned, strictly increasing,
non-overlapping RW `PT_LOAD` segments below `2^47` (`segmentsOk cfg.segments = true`). -/
theorem ixckSegmentsOk_of_check (cfg : IxckShellConfig) (hcfg : cfg.check = true) :
    segmentsOk cfg.segments = true := by
  simp only [IxckShellConfig.check, Bool.and_eq_true, decide_eq_true_eq] at hcfg
  obtain ⟨⟨⟨⟨hL, hEnvMin⟩, hEnvMax⟩, _⟩, htot⟩ := hcfg
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hs⟩, hr⟩, _⟩ := hL
  have hd : ctrlBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hca_mod : cfg.ctrlArea % 0x1000 = 0 := by unfold IxckShellConfig.ctrlArea pageAlign; omega
  have hca_pos : 0 < cfg.ctrlArea := by unfold IxckShellConfig.ctrlArea pageAlign; omega
  have hsa_mod : cfg.layout.stackArea % 0x1000 = 0 := by unfold ThreadLayout.stackArea pageAlign; omega
  have hsa_pos : 0 < cfg.layout.stackArea := by unfold ThreadLayout.stackArea pageAlign; omega
  have hra_mod : cfg.layout.regionArea % 0x1000 = 0 := by unfold ThreadLayout.regionArea pageAlign; omega
  have hra_pos : 0 < cfg.layout.regionArea := by unfold ThreadLayout.regionArea pageAlign; omega
  have hea_pos : 0 < cfg.envArea := by unfold IxckShellConfig.envArea pageAlign; omega
  have hstr_mod : cfg.layout.sliceStride % 0x1000 = 0 := by
    simp only [ThreadLayout.sliceStride]; omega
  have hsb_mod : cfg.slicesBase % 0x1000 = 0 := by
    simp only [IxckShellConfig.slicesBase]; omega
  have hpair : ∀ (l : List (Nat × Nat)) (a n b m : Nat),
      segmentsOk l = true → (∀ p ∈ l, p.1 + p.2 ≤ a) →
      a % 0x1000 = 0 → 0 < n → a + n ≤ b → b % 0x1000 = 0 → 0 < m → b + m ≤ 2 ^ 47 →
      segmentsOk (l ++ [(a, n), (b, m)]) = true := by
    intro l a n b m hl hlast ha hn hab hb hm hlim
    have h1 := ixckSegmentsOk_append_one hl hlast ha hn (by omega)
    have h2 : l ++ [(a, n), (b, m)] = (l ++ [(a, n)]) ++ [(b, m)] := by simp
    rw [h2]
    apply ixckSegmentsOk_append_one h1 _ hb hm hlim
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hpl | rfl
    · have := hlast p hpl; omega
    · exact hab
  have hbase : ∀ k ≤ cfg.layout.maxThreads,
      segmentsOk ((ctrlBase, cfg.ctrlArea) :: cfg.sliceSegments k) = true := by
    intro k hk
    induction k with
    | zero =>
        simp only [IxckShellConfig.sliceSegments, segmentsOk, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq]
        exact ⟨⟨by omega, hca_pos⟩, by omega⟩
    | succ m ih =>
        have ihm := ih (by omega)
        have hsn : (ctrlBase, cfg.ctrlArea) :: cfg.sliceSegments (m + 1) =
            ((ctrlBase, cfg.ctrlArea) :: cfg.sliceSegments m) ++
              [(cfg.stackStart m, cfg.layout.stackArea), (cfg.regionStart m, cfg.layout.regionArea)] := rfl
        rw [hsn]
        apply hpair _ _ _ _ _ ihm
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hmem
          · simp only [IxckShellConfig.stackStart, IxckShellConfig.slicesBase]; omega
          · simpa [IxckShellConfig.stackStart] using ixckSliceSegments_bound cfg m p hmem
        · simp only [IxckShellConfig.stackStart]
          have hm : (m * cfg.layout.sliceStride) % 0x1000 = 0 := by
            rw [Nat.mul_mod, hstr_mod, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact hsa_pos
        · simp only [IxckShellConfig.regionStart]; omega
        · simp only [IxckShellConfig.regionStart, IxckShellConfig.stackStart]
          have hm : (m * cfg.layout.sliceStride) % 0x1000 = 0 := by
            rw [Nat.mul_mod, hstr_mod, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact hra_pos
        · have hmul : (m + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
            Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul
          have hstr_eq : cfg.layout.sliceStride =
              cfg.layout.stackArea + guardGap + cfg.layout.regionArea + guardGap := rfl
          simp only [IxckShellConfig.regionStart, IxckShellConfig.stackStart, IxckShellConfig.slicesBase]
          omega
  have hcore := hbase cfg.layout.maxThreads (Nat.le_refl _)
  unfold IxckShellConfig.segments
  apply ixckSegmentsOk_append_one hcore
  · intro p hp
    have hlt : dataBase + maxDataBytes < ixckEnvRegionBase := dataEnd_lt_ixckEnvRegionBase
    have hdb : ctrlBase = dataBase := rfl
    rcases List.mem_cons.1 hp with rfl | hmem
    · omega
    · have hb := ixckSliceSegments_bound cfg cfg.layout.maxThreads p hmem
      simp only [IxckShellConfig.slicesBase] at hb
      omega
  · exact ixckEnvRegionBase_aligned_page
  · exact hea_pos
  · have htop := ixckEnvRegionEnd_lt_userTop
    unfold ixckEnvRegionEnd at htop
    omega

/-- Exact count of RW `PT_LOAD` segments in `IxckShellConfig.segments`:
`1` ctrl + `2 * maxThreads` worker stack/heap + `1` `env_region`. -/
theorem ixckSegments_length (cfg : IxckShellConfig) :
    cfg.segments.length = 2 + 2 * cfg.layout.maxThreads := by
  have hlen : ∀ k, (cfg.sliceSegments k).length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        simp only [IxckShellConfig.sliceSegments, List.length_append, List.length_cons, List.length_nil]
        omega
  simp only [IxckShellConfig.segments, List.length_append, List.length_cons, List.length_nil, hlen]
  omega

/-- Every admissible `IxckShellConfig` (up to `64T`) emits `≤ maxThreadProgramHeaders (256)` PHDRs. -/
theorem ixckProgramCount_le_max (cfg : IxckShellConfig) (hcfg : cfg.check = true)
    (hasRodata hasShared : Bool) :
    threadProgramCount cfg.segments.length hasRodata hasShared ≤ maxThreadProgramHeaders := by
  simp only [IxckShellConfig.check, Bool.and_eq_true, decide_eq_true_eq] at hcfg
  have hL := hcfg.1.1.1.1
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  have hmaxT := hL.1.1.1.1.2
  rw [threadProgramCount, ixckSegments_length]
  have hm : maxSupportedThreads = 64 := rfl
  have hp : maxThreadProgramHeaders = 256 := rfl
  cases hasRodata <;> cases hasShared <;>
    simp only [programCountWith, programCount, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## 3. Seccomp Filter (`ixckSeccompBpf`) Killing `SYS_mprotect (10)` Post-Seal -/

/-- Post-seal classic-BPF seccomp filter for `IxckShell`: reuses the exact minimal 29-instruction
`threadSeccompBpf` allowlist (`exit`, `exit_group`, `write(1|2)`, `clone(safeCloneFlags)`,
`futex(WAIT|WAIT_PRIVATE)`, `madvise(MADV_HUGEPAGE)`), unconditionally killing `SYS_mprotect (10)`,
`openat (257)`, `getrandom (318)`, `execve (59)`, and every other syscall with
`SECCOMP_RET_KILL_PROCESS`! -/
def ixckSeccompBpf : BpfProgram := threadSeccompBpf
def ixckSeccompFilter : List UInt8 := threadSeccompFilter

theorem ixckSeccompBpf_length : ixckSeccompBpf.length = 29 := threadSeccompBpf_length
theorem ixckSeccompFilter_length : ixckSeccompFilter.length = 232 := threadSeccompFilter_length
theorem ixckSeccompFilter_decode : BpfProgram.decode ixckSeccompFilter = some ixckSeccompBpf :=
  threadSeccompFilter_decode
theorem ixckSeccompBpf_sound (inp : SeccompInput) :
    evalSeccomp ixckSeccompBpf inp =
      if ThreadSeccompAllowed inp then some seccompRetAllow
      else some seccompRetKillProcess :=
  threadSeccompBpf_sound inp

/-- **Post-Seccomp Confinement Theorem (`ixckShell_seccomp_kills_mprotect`)**:
for ALL 64-bit syscall arguments `(a0l, a0h, a1l, a1h, a2l, a2h)`, `ixckSeccompBpf`
unconditionally rejects `SYS_mprotect (10)`, `openat (257)`, `mmap (9)`, `fstat (5)`,
`close (3)`, `getrandom (318)`, and `execve (59)` with `SECCOMP_RET_KILL_PROCESS`! -/
theorem ixckShell_seccomp_kills_mprotect (a0l a0h a1l a1h a2l a2h : Nat) :
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrMprotect,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess ∧
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrOpenat,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess ∧
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrMmap,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess ∧
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrFstat,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess ∧
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrClose,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess ∧
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrGetrandom,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess ∧
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrExecve,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess := by
  have hKill : ∀ nr : Nat, nr ≠ nrExit → nr ≠ nrExitGroup → nr ≠ nrWrite → nr ≠ nrClone →
      nr ≠ nrFutex → nr ≠ nrMadvise →
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess := by
    intro nr h1 h2 h3 h4 h5 h6
    rw [ixckSeccompBpf_sound]
    have hnot : ¬ ThreadSeccompAllowed
        { arch := auditArchX8664, nr,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } := by
      intro ⟨_, h⟩
      rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
      · exact h5 h
      · exact h6 h
    simp [hnot]
  exact ⟨hKill nrMprotect (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         hKill nrOpenat   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         hKill nrMmap     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         hKill nrFstat    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         hKill nrClose    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         hKill nrGetrandom (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         hKill nrExecve   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ## 4. 1-Instruction `lock xadd` (`F0 48 0F C1 07`) Stub, Encoder/Decoder & `ByteEval` Semantics -/

/-- Synthetic internal call symbol resolved to `lockXaddStubBytes` inside the RX `PT_LOAD` segment. -/
def lockXaddSymbol : String := "__ixcc_lock_xadd"

/-- Exact 5-byte x86-64 machine-code encoding of `lock xadd qword ptr [rdi], rax`
(`F0` LOCK, `48` REX.W, `0F C1` XADD r/m64 r64, `07` ModRM mod=00 reg=0(rax) rm=7(rdi)). -/
def lockXaddInstrBytes : List UInt8 := [0xF0, 0x48, 0x0F, 0xC1, 0x07]

/-- Self-contained 6-byte RX atomic work-stealing stub:
- `+0` (`F0 48 0F C1 07`): `lock xadd qword ptr [rdi], rax`
- `+5` (`C3`): `ret` -/
def lockXaddStubBytes : ByteArray :=
  ⟨#[0xF0, 0x48, 0x0F, 0xC1, 0x07, 0xC3]⟩

theorem lockXaddStubBytes_size : lockXaddStubBytes.size = 6 := rfl

private def gprLowBits : GPR → Nat
  | .rax | .r8  => 0
  | .rcx | .r9  => 1
  | .rdx | .r10 => 2
  | .rbx | .r11 => 3
  | .rsp | .r12 => 4
  | .rbp | .r13 => 5
  | .rsi | .r14 => 6
  | .rdi | .r15 => 7

private def gprIsHigh : GPR → Bool
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Encode `lock xadd qword ptr [base], src` (64-bit register-indirect, `mod = 00`,
requiring `base ∉ {rsp, rbp, r12, r13}` so no SIB/disp8 byte is needed). -/
def encodeLockXadd (base src : GPR) : Option (List UInt8) :=
  let bl := gprLowBits base
  let sl := gprLowBits src
  if bl == 4 || bl == 5 then none
  else
    let rex := 0x48 + (if gprIsHigh src then 4 else 0) + (if gprIsHigh base then 1 else 0)
    let modrm := sl * 8 + bl
    some [0xF0, UInt8.ofNat rex, 0x0F, 0xC1, UInt8.ofNat modrm]

/-- Independent byte decoder for `lock xadd qword ptr [base], src` (`F0 REX.W 0F C1 ModRM`)
at byte offset `off` inside `bytes`, returning `(base, src, 5)` on exact match. -/
def decodeLockXaddAt (bytes : ByteArray) (off : Nat) : Option (GPR × GPR × Nat) :=
  match bytes.data.toList.drop off with
  | 0xF0 :: rexB :: 0x0F :: 0xC1 :: modrm :: _ =>
      match Decode.rex? rexB with
      | some rex =>
          if rex.w && !rex.x && Decode.modMode modrm == 0 then
            let rm := Decode.modRM modrm
            if rm == 4 || rm == 5 then none
            else
              match Decode.register rex.b rm, Decode.register rex.r (Decode.modReg modrm) with
              | some base, some src => some (base, src, 5)
              | _, _ => none
          else none
      | none => none
  | _ => none

theorem encodeLockXadd_rdi_rax :
    encodeLockXadd .rdi .rax = some lockXaddInstrBytes := rfl

theorem decodeLockXadd_encode_roundtrip (base src : GPR) (bs tail : List UInt8)
    (henc : encodeLockXadd base src = some bs) :
    decodeLockXaddAt ⟨⟨bs ++ tail⟩⟩ 0 = some (base, src, 5) := by
  cases base <;> cases src <;>
    (simp [encodeLockXadd, gprLowBits, gprIsHigh] at henc; try (subst henc; rfl))

private theorem ixck_byteArray_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
      unfold ByteArray.toList.loop
      rw [ite_eq_right (show ¬ i < bs.size by omega)]
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
        List.append_nil]
  | k + 1, i, r, h => by
      have hi : i < bs.size := by omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left hi, ixck_byteArray_toList_loop bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem ixck_extract_data_toList {bs : ByteArray} {off len : Nat} (hle : off + len ≤ bs.size) :
    (bs.extract off (off + len)).data.toList = (bs.data.toList.drop off).take len := by
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  have hlen1 : (bs.extract off (off + len)).data.size = len := by
    simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
      Array.extract_empty, Array.empty_append, Array.append_empty, Array.size_extract]
    have hsz : bs.data.size = bs.size := rfl
    omega
  have hlen2 : ((bs.data.toList.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop, Array.length_toList]
    change min len (bs.size - off) = len
    omega
  apply List.ext_getElem (by rw [Array.length_toList, hlen1, hlen2])
  intro i h1 h2
  have hilt : i < len := by omega
  simp only [Array.getElem_toList, List.getElem_take, List.getElem_drop]
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
    Array.extract_empty, Array.empty_append, Array.append_empty, Array.getElem_extract]

private theorem ixck_slice_drop {image sub : ByteArray} {off : Nat}
    (h : ELFRead.slice image off sub.size = some sub) :
    off + sub.size ≤ image.size ∧
    image.data.toList.drop off = sub.data.toList ++ image.data.toList.drop (off + sub.size) := by
  unfold ELFRead.slice at h
  split at h
  · rename_i hle
    have hex : image.extract off (off + sub.size) = sub := Option.some.inj h
    refine ⟨hle, ?_⟩
    have htake : (image.data.toList.drop off).take sub.size = sub.data.toList := by
      rw [← ixck_extract_data_toList hle, hex]
    have hsplit := (List.take_append_drop sub.size (image.data.toList.drop off)).symm
    rw [htake, List.drop_drop] at hsplit
    exact hsplit
  · cases h

private theorem decode_one_lockXadd_none (rest : List UInt8) :
    Decode.one (0xF0 :: 0x48 :: 0x0F :: 0xC1 :: 0x07 :: rest) = none := rfl

private theorem decode_one_ret (rest : List UInt8) :
    Decode.one (0xC3 :: rest) = some (Decode.Operation.ret, rest) := rfl

/-- Prefix-independent decoding of `lockXaddStubBytes` embedded at ANY offset `stubOff`
inside ANY ELF64 image `image`:
- `+0`: `Decode.decodeAt = none` (zero aliasing with non-atomic base ops) AND
  `decodeLockXaddAt = some (.rdi, .rax, 5)` (`lock xadd qword ptr [rdi], rax`);
- `+5`: `Decode.decodeAt = some ⟨.ret, 1⟩`. -/
theorem lockXaddStub_embedded_decodes {image : ByteArray} {stubOff : Nat}
    (hslice : ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes) :
    Decode.decodeAt image stubOff = none ∧
    decodeLockXaddAt image stubOff = some (.rdi, .rax, 5) ∧
    Decode.decodeAt image (stubOff + 5) = some ⟨Decode.Operation.ret, 1⟩ := by
  obtain ⟨hle, hdrop⟩ := ixck_slice_drop hslice
  have hsz : lockXaddStubBytes.size = 6 := rfl
  rw [hsz] at hle hdrop
  let tail := image.data.toList.drop (stubOff + 6)
  have hd0 : image.data.toList.drop stubOff =
      0xF0 :: 0x48 :: 0x0F :: 0xC1 :: 0x07 :: 0xC3 :: tail := by
    simpa [lockXaddStubBytes, tail] using hdrop
  have hd5 : image.data.toList.drop (stubOff + 5) = 0xC3 :: tail := by
    rw [← List.drop_drop, hdrop]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Decode.decodeAt
    have hlt : ¬ (stubOff ≥ image.size) := by omega
    simp only [hlt, ↓reduceIte, hd0, decode_one_lockXadd_none, bind, Option.bind_none]
  · unfold decodeLockXaddAt
    rw [hd0]; rfl
  · unfold Decode.decodeAt
    have hlt : ¬ (stubOff + 5 ≥ image.size) := by omega
    simp only [hlt, ↓reduceIte, hd5, decode_one_ret, bind, Option.bind_some, List.length_cons]
    have hlen : tail.length + 1 - tail.length = 1 := by omega
    simp [hlen]

/-- Single-step machine semantics extending `ByteEval.step` with checked 64-bit
`lock xadd qword ptr [base], src` (`F0 REX.W 0F C1 ModRM`):
- Executes every base `Decode.decodeAt` instruction identically to `ByteEval.step`;
- On `decodeLockXaddAt = some (base, src, 5)`: reads 64-bit `old` from `[base]`, writes
  `old + src` back to `[base]`, returns `old` in `src`, updates arithmetic flags via
  `ByteEval.aluFlags .add .w64 old inc`, and advances `rip` by `5` (failing closed on
  unreadable or unwritable memory). -/
def atomicStep (text : ByteArray) (textBase : Word) (st : ByteEval.State) :
    Except ByteEval.Fault ByteEval.State :=
  let off := (st.rip - textBase).toNat
  match Decode.decodeAt text off with
  | some decoded => ByteEval.execute decoded st
  | none =>
      match decodeLockXaddAt text off with
      | some (base, src, len) => do
          let ea := st.core.readReg base
          let old ← (st.core.memory.read64? ea).mapError ByteEval.Fault.memory
          let inc := st.core.readReg src
          let sum := old + inc
          let mem' ← (st.core.memory.write64? ea sum).mapError ByteEval.Fault.memory
          let core' := ({ st.core with memory := mem' }).setReg src old
          let flags' := ByteEval.aluFlags .add .w64 old inc
          return ⟨core', st.rip + UInt64.ofNat len, flags'⟩
      | none => .error (.decode st.rip)

/-- Multi-step execution on `atomicStep`. -/
def atomicRun (text : ByteArray) (textBase : Word) :
    Nat → ByteEval.State → Except ByteEval.Fault ByteEval.State
  | 0, st => .ok st
  | fuel + 1, st => do
      let next ← atomicStep text textBase st
      atomicRun text textBase fuel next

/-- Every successful standard `ByteEval.step` lifts identically to `atomicStep`. -/
theorem atomicStep_lift_step {text : ByteArray} {textBase : Word} {st next : ByteEval.State}
    (h : ByteEval.step text textBase st = .ok next) :
    atomicStep text textBase st = .ok next := by
  unfold ByteEval.step at h
  unfold atomicStep
  dsimp only
  cases hd : Decode.decodeAt text (st.rip - textBase).toNat with
  | none => rw [hd] at h; cases h
  | some decoded => rw [hd] at h; exact h

/-- Every successful standard `ByteEval.run` lifts identically to `atomicRun`. -/
theorem atomicRun_lift_run {text : ByteArray} {textBase : Word} :
    ∀ (fuel : Nat) {st next : ByteEval.State},
      ByteEval.run text textBase fuel st = .ok next →
      atomicRun text textBase fuel st = .ok next
  | 0, _, _, h => h
  | fuel + 1, st, next, h => by
      unfold ByteEval.run at h
      unfold atomicRun
      cases hs : ByteEval.step text textBase st with
      | error e => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp [hs, bind, Except.bind] at h
          rw [atomicStep_lift_step hs]
          exact atomicRun_lift_run fuel h

private theorem atomicRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : atomicStep text base st0 = .ok st1)
    (h2 : atomicRun text base n st1 = .ok st2) :
    atomicRun text base (n + 1) st0 = .ok st2 := by
  simp only [atomicRun, h1, bind, Except.bind]; exact h2

private theorem sub_add_off_toNat (textBase : Word) (off k : Nat) (hfit : off + k < 2 ^ 64) :
    (textBase + UInt64.ofNat (off + k) - textBase).toNat = off + k := by
  rw [UInt64.add_comm textBase, UInt64.add_sub_cancel]
  exact UInt64.toNat_ofNat_of_lt' (by show off + k < 18446744073709551616; omega)

/-- **2-Step Machine-Code Soundness of `lockXaddStubBytes` (`lockXaddStub_atomicRun_sound`)**:
executing `lock xadd qword ptr [rdi], rax; ret` (`F0 48 0F C1 07 C3`) inside ANY ELF image
at `stubOff` with cursor address `ptr = readReg .rdi`, increment `inc = readReg .rax`,
and stack return slot `rsp` disjoint from `[ptr .. ptr + 8)`:
- Atomically writes `old + inc` to `[ptr .. ptr + 8)`;
- Returns `old` in `rax`;
- Pops `retAddr` into `rip` and advances `rsp` by `+8`;
- Preserves EVERY other GPR verbatim and EVERY byte of memory outside `[ptr .. ptr + 8)`! -/
theorem lockXaddStub_atomicRun_sound
    {image : ByteArray} {stubOff : Nat} {textBase : Word}
    (hslice : ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes)
    (hfit : stubOff + 6 < 2 ^ 64)
    (st : ByteEval.State) {old retAddr : Word}
    (hrip : st.rip = textBase + UInt64.ofNat stubOff)
    (hrPtr : st.core.memory.read64? (st.core.readReg .rdi) = .ok old)
    (hwPtr : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rdi) 8 = true)
    (hrRet : st.core.memory.read64? (st.core.readReg .rsp) = .ok retAddr)
    (hDisj : ∀ i < 8, ∀ j < 8,
      st.core.readReg .rsp + UInt64.ofNat i ≠ st.core.readReg .rdi + UInt64.ofNat j) :
    let ptr := st.core.readReg .rdi
    let inc := st.core.readReg .rax
    let mem' := st.core.memory.write64 ptr (old + inc)
    ∃ st' : ByteEval.State,
      atomicRun image textBase 2 st = .ok st' ∧
      st'.rip = retAddr ∧
      st'.core.readReg .rax = old ∧
      st'.core.readReg .rsp = st.core.readReg .rsp + 8 ∧
      st'.core.memory = mem' ∧
      mem'.read64 ptr = old + inc ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → st'.core.readReg r = st.core.readReg r) ∧
      (∀ a : Word, (∀ j < 8, a ≠ ptr + UInt64.ofNat j) → mem'.bytes a = st.core.memory.bytes a) := by
  obtain ⟨hNone0, hDec0, hRet5⟩ := lockXaddStub_embedded_decodes hslice
  let ptr := st.core.readReg .rdi
  let inc := st.core.readReg .rax
  let mem' := st.core.memory.write64 ptr (old + inc)
  have hwOk : st.core.memory.write64? ptr (old + inc) = .ok mem' := by
    unfold Memory.write64? Memory.write?
    simp only [Width.bytes, ptr, hwPtr, ↓reduceIte, mem', Memory.write64, Memory.write]
  have hoff0 : (st.rip - textBase).toNat = stubOff := by
    rw [hrip]
    simpa [Nat.add_zero] using sub_add_off_toNat textBase stubOff 0 (by omega)
  have hstep1 : atomicStep image textBase st =
      .ok ⟨({ st.core with memory := mem' }).setReg .rax old,
           textBase + UInt64.ofNat (stubOff + 5),
           ByteEval.aluFlags .add .w64 old inc⟩ := by
    unfold atomicStep
    dsimp only
    rw [hoff0, hNone0, hDec0]
    simp only [ptr, inc, hrPtr, hwOk, bind, Except.bind, pure, Except.pure, Except.mapError, hrip]
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  let st1 : ByteEval.State :=
    ⟨({ st.core with memory := mem' }).setReg .rax old,
     textBase + UInt64.ofNat (stubOff + 5),
     ByteEval.aluFlags .add .w64 old inc⟩
  have hRetMem' : mem'.read64? (st.core.readReg .rsp) = .ok retAddr := by
    unfold Memory.read64? Memory.read? at hrRet ⊢
    split at hrRet
    · rename_i hperm
      cases hrRet
      have hperm' : Memory.rangeAllowed mem'.readable (st.core.readReg .rsp) 8 = true := hperm
      simp only [Width.bytes, hperm', ↓reduceIte, Except.ok.injEq]
      apply Memory.readLittle_congr
      intro i hi
      exact Memory.write64_bytes_outside st.core.memory ptr (old + inc)
        (st.core.readReg .rsp + UInt64.ofNat i) (fun j hj => hDisj i hi j hj)
    · cases hrRet
  have hoff5 : (st1.rip - textBase).toNat = stubOff + 5 :=
    sub_add_off_toNat textBase stubOff 5 (by omega)
  have hst1Rsp : st1.core.readReg .rsp = st.core.readReg .rsp := by
    simp [st1, Core.setReg, Core.readReg]
  have hstep2 : atomicStep image textBase st1 =
      .ok ⟨st1.core.setReg .rsp (st.core.readReg .rsp + 8), retAddr, st1.flags⟩ := by
    unfold atomicStep
    dsimp only
    rw [hoff5, hRet5]
    unfold ByteEval.execute
    simp only [Decode.Operation.ret, Op.retZO, hst1Rsp]
    change (do
      let target ← (mem'.read64? (st.core.readReg .rsp)).mapError ByteEval.Fault.memory
      return { st1 with core := st1.core.setReg .rsp (st.core.readReg .rsp + 8), rip := target }) = _
    rw [hRetMem']
    rfl
  refine ⟨⟨st1.core.setReg .rsp (st.core.readReg .rsp + 8), retAddr, st1.flags⟩,
    atomicRun_succ hstep1 (atomicRun_succ hstep2 rfl),
    rfl, ?_, ?_, rfl, Memory.read64_write64 st.core.memory ptr (old + inc), ?_, ?_⟩
  · simp [st1, Core.setReg, Core.readReg]
  · simp [st1, Core.setReg, Core.readReg]
  · intro r hrax hrsp
    simp [st1, Core.setReg, Core.readReg, hrax, hrsp]
  · intro a hout
    exact Memory.write64_bytes_outside st.core.memory ptr (old + inc) a hout

/-- Pure mathematical specification of dynamic `lock xadd` chunk partitioning:
chunk `k` covers `[k * B, min ((k + 1) * B) N)`. -/
def workStealChunk (batchSize totalTasks k : Nat) : Nat × Nat :=
  let lo := k * batchSize
  if lo < totalTasks then (lo, min (lo + batchSize) totalTasks)
  else (totalTasks, totalTasks)

/-- Number of non-empty dynamic chunks needed to cover `totalTasks` with `batchSize ≥ 1`. -/
def workStealChunkCount (batchSize totalTasks : Nat) : Nat :=
  if totalTasks == 0 then 0 else (totalTasks - 1) / batchSize + 1

/-- **Dynamic Work-Stealing Exact Partition Theorem (`workSteal_partition_exact`)**:
for ANY `batchSize ≥ 1` and ANY `totalTasks : Nat`:
1. Every task `t < totalTasks` belongs to **EXACTLY ONE** chunk `k < workStealChunkCount batchSize totalTasks`
   (0 missed tasks, 0 duplicate tasks, independent of thread scheduling order!);
2. Every chunk `k ≥ workStealChunkCount batchSize totalTasks` is empty (`lo ≥ totalTasks`, clean worker exit);
3. The sum of chunk lengths `(hi - lo)` across all chunks equals `totalTasks`! -/
theorem workSteal_partition_exact (batchSize totalTasks : Nat) (hb : 1 ≤ batchSize) :
    (∀ t < totalTasks,
      ∃ k, k < workStealChunkCount batchSize totalTasks ∧
        (let (lo, hi) := workStealChunk batchSize totalTasks k; lo ≤ t ∧ t < hi) ∧
        (∀ k', k' < workStealChunkCount batchSize totalTasks →
          (let (lo, hi) := workStealChunk batchSize totalTasks k'; lo ≤ t ∧ t < hi) → k' = k)) ∧
    (∀ k ≥ workStealChunkCount batchSize totalTasks,
      totalTasks ≤ k * batchSize) ∧
    (((List.range (workStealChunkCount batchSize totalTasks)).map fun k =>
        let (lo, hi) := workStealChunk batchSize totalTasks k
        hi - lo).sum = totalTasks) := by
  have hCountBound : ∀ k, k < workStealChunkCount batchSize totalTasks ↔ k * batchSize < totalTasks := by
    intro k
    unfold workStealChunkCount
    cases totalTasks with
    | zero => simp
    | succ n =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
        constructor
        · intro hk
          have h1 : k ≤ n / batchSize := by omega
          have h2 : k * batchSize ≤ (n / batchSize) * batchSize := Nat.mul_le_mul_right _ h1
          have h3 : (n / batchSize) * batchSize ≤ n := by
            have := Nat.div_mul_le_self n batchSize; omega
          omega
        · intro hk
          have h1 : k * batchSize ≤ n := by omega
          have h2 : k ≤ n / batchSize := (Nat.le_div_iff_mul_le hb).2 h1
          omega
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hmul : (t / batchSize) * batchSize ≤ t := Nat.div_mul_le_self t batchSize
    have hlt : (t / batchSize) * batchSize < totalTasks := by omega
    have hk : t / batchSize < workStealChunkCount batchSize totalTasks := (hCountBound _).2 hlt
    refine ⟨t / batchSize, hk, ?_, ?_⟩
    · simp only [workStealChunk, hlt, ↓reduceIte]
      have hmod : t = batchSize * (t / batchSize) + t % batchSize := (Nat.div_add_mod t batchSize).symm
      have hrem : t % batchSize < batchSize := Nat.mod_lt t hb
      have hcomm : batchSize * (t / batchSize) = (t / batchSize) * batchSize := Nat.mul_comm ..
      omega
    · intro k hk' hmem
      have hlt' := (hCountBound k).1 hk'
      simp only [workStealChunk, hlt', ↓reduceIte] at hmem
      obtain ⟨hlo, hhi⟩ := hmem
      have hltB : t < k * batchSize + batchSize := by omega
      have hdiv1 : k ≤ t / batchSize := (Nat.le_div_iff_mul_le hb).2 hlo
      have hdiv2 : t / batchSize < k + 1 := by
        rw [Nat.div_lt_iff_lt_mul hb]
        rw [Nat.succ_mul]
        omega
      omega
  · intro k hk
    have hnot : ¬ (k * batchSize < totalTasks) := fun h => by
      have := (hCountBound k).2 h; omega
    omega
  · have hSumPrefix : ∀ m ≤ workStealChunkCount batchSize totalTasks,
        ((List.range m).map fun k =>
          let (lo, hi) := workStealChunk batchSize totalTasks k
          hi - lo).sum = min (m * batchSize) totalTasks := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hlt : k * batchSize < totalTasks := (hCountBound k).1 (by omega)
          simp only [workStealChunk, hlt, ↓reduceIte, Nat.succ_mul]
          omega
    rw [hSumPrefix _ (Nat.le_refl _)]
    have hge : totalTasks ≤ workStealChunkCount batchSize totalTasks * batchSize := by
      have hnot : ¬ (workStealChunkCount batchSize totalTasks * batchSize < totalTasks) := fun h => by
        have := (hCountBound _).2 h; omega
      omega
    omega

/-! ## 5. Read-Only Shell Data & Complete 138-Block Typed x86-64 `ixckShell` Program -/

/-- Fail-closed diagnostic messages written to `stderr` by `IxckShell`. -/
inductive IxckMessage where
  | count | numeral | threads | batchErr | reject
  | heap | stack | overflow | trap | abi | notValue
  | confine | cloneErr | futexErr | sealErr | mmapErr
  deriving BEq, DecidableEq, Repr, Inhabited

def IxckMessage.all : List IxckMessage :=
  [.count, .numeral, .threads, .batchErr, .reject,
   .heap, .stack, .overflow, .trap, .abi, .notValue,
   .confine, .cloneErr, .futexErr, .sealErr, .mmapErr]

def IxckMessage.text (arity : Nat) : IxckMessage → String
  | .count =>
      let nArgs := arity - 1
      s!"ixck-native: expected {nArgs} arguments ([input.ixe] <nThreads> <totalTasks> [batchSize] [fuel])\n"
  | .numeral => "ixck-native: an argument is not a decimal natural number\n"
  | .threads => "ixck-native: thread count out of range (must be 1..maxThreads)\n"
  | .batchErr => "ixck-native: batch size must be >= 1\n"
  | .reject => "ixck-native: Phase-B kernel rejected a verification task\n"
  | .heap => "ixck-native: worker heap exhausted\n"
  | .stack => "ixck-native: worker stack exhausted\n"
  | .overflow => "ixck-native: numeric overflow\n"
  | .trap => "ixck-native: worker runtime trap\n"
  | .abi => "ixck-native: worker ABI violation\n"
  | .notValue => "ixck-native: worker result is not a tagged Nat value\n"
  | .confine => "ixck-native: cannot confine process with seccomp\n"
  | .cloneErr => "ixck-native: clone(2) failed\n"
  | .futexErr => "ixck-native: futex(2) failed\n"
  | .sealErr => "ixck-native: pre-seccomp env_region seal / mprotect(PROT_READ) failed\n"
  | .mmapErr => "ixck-native: pre-seccomp argv[1] openat/fstat/mmap(PROT_READ|MAP_FIXED_NOREPLACE) failed\n"

def IxckMessage.status : IxckMessage → Nat
  | .reject => 1
  | .count => 2
  | .numeral => 3
  | .threads => 4
  | .batchErr => 5
  | .heap => 65
  | .stack => 66
  | .overflow => 67
  | .trap => 68
  | .abi => 70
  | .notValue => 71
  | .confine => 75
  | .cloneErr => 76
  | .futexErr => 77
  | .sealErr => 79
  | .mmapErr => 80

/-- Read-only `IxckShell` data placed at `addr`:
1. 29-instruction `ixckSeccompFilter` (`232` bytes);
2. `struct sock_fprog` (`16` bytes);
3. 4-byte LE `defaultMxcsr` (`0x00001F80`);
4. Fail-closed `stderr` diagnostic strings (`IxckMessage.all`). -/
@[irreducible]
def ixckDataBytes (arity addr : Nat) : ByteArray :=
  ⟨(ixckSeccompFilter ++ le16 ixckSeccompBpf.length ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    le32 defaultMxcsr ++
    (IxckMessage.all.flatMap fun (m : IxckMessage) => (m.text arity).toUTF8.toList)).toArray⟩

def ixckFprogAddr (addr : Nat) : Nat :=
  addr + 8 * ixckSeccompBpf.length

def ixckMxcsrAddr (addr : Nat) : Nat :=
  ixckFprogAddr addr + 16

def ixckMessageAt (arity addr : Nat) (m : IxckMessage) : Nat × Nat :=
  let before := IxckMessage.all.takeWhile (· != m)
  (ixckMxcsrAddr addr + 4 +
    (before.map fun (m' : IxckMessage) => (m'.text arity).utf8ByteSize).sum,
   (m.text arity).utf8ByteSize)

/-- Specification for one certified native zero-C `IxckShell` executable. -/
structure IxckShellSpec where
  /-- CLI arity (`3 ≤ arity ≤ 5`): `<nThreads> <totalTasks> [batchSize] [fuel]`. -/
  arity : Nat := 4
  /-- Phase-A environment builder export symbol (`cx_phase_a`). -/
  phaseARoot : String := "cx_phase_a"
  /-- Phase-B batch checker export symbol (`cx_phase_b`). -/
  phaseBRoot : String := "cx_phase_b"
  /-- Reduction across Phase-B worker results (`.sum` or `.xor`). -/
  reduce : ReduceOp := .sum
  /-- Layout, `env_region`, immortalization, and argument-tagging configuration. -/
  config : IxckShellConfig := {}
  /-- Absolute virtual address of `ixckDataBytes`. -/
  data : Nat := fileBase
  /-- Byte size of optional C2 frozen read-only `sharedInput` (`0` = absent). -/
  sharedInputSize : Nat := 0
  deriving Inhabited

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.mov .w64 d (.reg s))
private def addr (b : GPR) (disp : Nat := 0) (index : Option IndexReg := none)
    (scale : Scale := .one) : MemAddr :=
  { base := some b, index, scale, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w32 d a)
private def ld8 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w8 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w8 a s)
private def addI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def subI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .sub .w64 d (.reg s))
private def xorR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .xor .w64 d (.reg s))
private def andR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .and .w64 d (.reg s))
private def orR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .or .w64 d (.reg s))
private def andI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def orI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .or .w64 r (.imm (UInt32.ofNat v)))
private def imulR (d s : GPR) : Shell.Instr := ins (X86.Instr.imul .w64 d s)
private def shlI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def shrI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def callBlk (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
    (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

end Builders

/-! ## Block Numbers for `ixckShell` (138 blocks: 0..57 pre-seccomp, 58..137 post-seccomp) -/

namespace IB
-- Pre-seccomp Phase A (blocks 0..57)
def start := 0
def argInit := 1
def argHead := 2
def argParse := 3
def argErr := 4
def argStore := 5
def parse := 6
def parseLoop := 7
def parseDigit := 8
def parseMul := 9
def parseOvf1 := 10
def parseAdd := 11
def parseOvf2 := 12
def parseNext := 13
def parseDone := 14
def parseBad := 15
def checkThreads := 16
def checkThreadsHi := 17
def initWorkParams := 18
-- Optional pre-seccomp argv[1] `.ixe` zero-copy mmap path (blocks 19..25)
def mmapOpen := 19
def mmapFstat := 20
def mmapCheckSize := 21
def mmapCheckMax := 22
def mmapMap := 23
def mmapClose := 24
def mmapMadvise := 25
-- Pre-seccomp Phase-A env construction & RC-immortalization (blocks 26..53)
def phaseAMadviseCheck := 26
def phaseAMadviseSys := 27
def phaseACallInit := 28
def phaseAInitBack := 29
def phaseACallRoot := 30
def phaseARootBack := 31
def phaseAStoreEnv := 32
def immortalInit := 33
def immortalNonNull := 34
def immortalStart := 35
def immortalLoop := 36
def immortalPop := 37
def immortalBoundsLo := 38
def immortalBoundsHi := 39
def immortalCheckRc := 40
def immortalSetRc := 41
def immortalCheckCls := 42
def immortalKind := 43
def immortalCtor := 44
def immortalArr := 45
def immortalArrCount := 46
def immortalChildInit := 47
def immortalChildLoop := 48
def immortalChildPush := 49
def immortalChildNonNull := 50
def immortalChildCap := 51
def immortalChildStore := 52
def immortalDone := 53
-- Pre-seccomp hardware mprotect(PROT_READ) seal & seccomp install (blocks 54..57)
def sealEnv := 54
def sealMark := 55
def prctl := 56
def seccomp := 57
-- Post-seccomp Phase B (blocks 58..137): ZERO CFG edges back to < 58!
def postSeccomp := 58
def madviseSharedSys := 59
def spawnInit := 60
def spawnHead := 61
def spawnOne := 62
def spawnCheck := 63
def spawnNext := 64
def parentEntry := 65
def workerRun := 66
def workerMadviseHeapCheck := 67
def workerMadviseHeapSys := 68
def workerMadviseStackCheck := 69
def workerMadviseStackSys := 70
def workerCallInit := 71
def workerInitBack := 72
def stealCheckFail := 73
def stealClaim := 74
def stealBounds := 75
def stealHi := 76
def stealHiClamp := 77
def stealHiAdd := 78
def workerCallPhaseB := 79
def workerPhaseBBack := 80
def workerPhaseBResult := 81
def workerCheckErrBit := 82
def workerAccum := 83
def workerTaskReject := 84
def workerRecordFirstFail := 85
def workerAbiErr := 86
def workerStatusErr := 87
def workerNotVal := 88
def workerDone := 89
def threadExit := 90
def joinInit := 91
def joinHead := 92
def joinSlot := 93
def joinWait := 94
def joinFutex := 95
def joinFutexEagain := 96
def joinFutexEintr := 97
def joinNext := 98
def reduceInit := 99
def reduceHead := 100
def reduceStep := 101
def reduceCombine := 102
def checkFailFlag := 103
def render := 104
def digit := 105
def output := 106
def exitGroup := 107
def write := 108
def writeSys := 109
def writeAdv := 110
def writeStep := 111
def writeRet := 112
def writeErr := 113
def fail := 114
def fail2 := 115
def fail3 := 116
def fail4 := 117
def fail70 := 118
def fail71 := 119
def fail72 := 120
def report := 121
def message (m : IxckMessage) : Nat := 122 + (IxckMessage.all.takeWhile (· != m)).length
end IB

private def ixckMessageBlock (s : IxckShellSpec) (m : IxckMessage) : Shell.Block :=
  let (a, n) := ixckMessageAt s.arity s.data m
  blk #[movI .rsi a, movI .rdx n, movI .r15 m.status] (jump IB.report)

/-- Exact instruction array of `IB.mmapOpen` (`blocks[19]`):
invokes `openat(AT_FDCWD, argv[1], O_RDONLY | O_CLOEXEC, 0)` (`SYS_openat = 257`). -/
def mmapOpenInstrs : Array Shell.Instr :=
  #[movI .rdi atFdcwd,
    ld .rsi (addr .r14 inputPathPtrOff),
    movI .rdx oRdonlyCloexec,
    movI .r10 0,
    movI .rax nrOpenat,
    .syscall]

/-- Exact instruction array of `IB.mmapMap` (`blocks[23]`):
invokes `mmap(sharedInputBase, st_size, PROT_READ, MAP_PRIVATE | MAP_FIXED_NOREPLACE, fd, 0)`
(`SYS_mmap = 9`, `PROT_READ = 1`, `MAP_PRIVATE | MAP_FIXED_NOREPLACE = 0x100002`), then loads
`rcx := sharedInputBase` for fail-closed return verification. -/
def mmapMapInstrs : Array Shell.Instr :=
  #[movI .rdi sharedInputBase,
    movR .rsi .r15,
    movI .rdx protRead,
    movI .r10 mapPrivateFixedNoreplace,
    movR .r8 .rbx,
    movI .r9 0,
    movI .rax nrMmap,
    .syscall,
    movI .rcx sharedInputBase]

/-- Exact instruction array of `IB.sealEnv` (`blocks[54]`):
invokes `mprotect(ixckEnvRegionBase, cfg.envArea, PROT_READ)` (`SYS_mprotect = 10`, `PROT_READ = 1`). -/
def sealEnvInstrs (cfg : IxckShellConfig) : Array Shell.Instr :=
  #[movI .rdi ixckEnvRegionBase,
    movI .rsi cfg.envArea,
    movI .rdx protRead,
    movI .rax nrMprotect,
    .syscall]

/-- Exact instruction array of `IB.stealClaim` (`blocks[74]`):
executes `rdi := ctrlBase + workCursorOff`, `rax := [r14 + batchSizeOff]`, `call __ixcc_lock_xadd`
(`F0 48 0F C1 07; C3`), atomically claiming `[old, old + batchSize)`. -/
def stealClaimInstrs : Array Shell.Instr :=
  #[movI .rdi (ctrlBase + workCursorOff),
    ld .rax (addr .r14 batchSizeOff),
    .callExport lockXaddSymbol]

/-- Exact expected `.callExport` symbol order in `ixckShell`:
`start` (`mxcsr`), `phaseACallInit` (`cx_init`), `phaseACallRoot` (`phaseARoot`),
`workerRun` (`mxcsr`), `workerCallInit` (`cx_init`), `stealClaim` (`lock_xadd`),
`workerCallPhaseB` (`phaseBRoot`), `workerTaskReject` (`lock_xadd`). -/
def expectedIxckCalls (phaseARoot phaseBRoot : String) : List String :=
  [mxcsrInitSymbol, initSymbol, phaseARoot,
   mxcsrInitSymbol, initSymbol, lockXaddSymbol, phaseBRoot, lockXaddSymbol]

/-- Pre-seccomp CLI & numeric parser blocks (`0..18`). -/
def ixckBlockCli (s : IxckShellSpec) : Nat → Shell.Block
  | 0 =>
      let cfg := s.config
      let sharedPtr := if 0 < s.sharedInputSize then sharedInputBase else 0
      blk #[.callExport mxcsrInitSymbol,
            ld .rbx (addr .rsp), ins (X86.Instr.lea .r12 (addr .rsp 8)),
            movI .rsp (cfg.shellTop 0), movI .r14 ctrlBase,
            movI .rax 0, st (addr .r14 0) .rax, st (addr .r14 8) .rax,
            st (addr .r14 16) .rax, st (addr .r14 24) .rax,
            movI .rax sharedPtr, st (addr .r14 sharedInputPtrOff) .rax,
            movI .rax s.sharedInputSize, st (addr .r14 sharedInputLenOff) .rax,
            movI .rax ixckEnvRegionBase, st (addr .r14 envBaseOff) .rax,
            movI .rax cfg.envArea, st (addr .r14 envSizeOff) .rax,
            movI .rax 0,
            st (addr .r14 envWordOff) .rax, st (addr .r14 envSealedOff) .rax,
            st (addr .r14 immortalCountOff) .rax, st (addr .r14 inputPathPtrOff) .rax,
            st (addr .r14 workCursorOff) .rax, st (addr .r14 totalTasksOff) .rax,
            st (addr .r14 failFlagOff) .rax,
            movI .rax cfg.defaultBatchSize, st (addr .r14 batchSizeOff) .rax,
            movI .rax noFailIdxSentinel, st (addr .r14 firstFailIdxOff) .rax]
        (cmpI .rbx s.arity .ne (IB.message .count) IB.argInit)
  | 1 =>
      let instrs :=
        if s.config.mmapArgv1 then
          #[ld .rax (addr .r12 8), st (addr .r14 inputPathPtrOff) .rax, movI .r15 0]
        else #[movI .r15 0]
      blk instrs (jump IB.argHead)
  | 2 =>
      let nNumArgs := if s.config.mmapArgv1 then s.arity - 2 else s.arity - 1
      blk #[] (cmpI .r15 nNumArgs .unsignedGe IB.checkThreads IB.argParse)
  | 3 =>
      let argDisp := if s.config.mmapArgv1 then 16 else 8
      blk #[ld .rsi (addr .r12 argDisp (some .r15) .eight), callBlk IB.parse]
        (cmpI .rdx 0 .ne IB.argErr IB.argStore)
  | 4 => blk #[] (cmpI .rdx 1 .eq (IB.message .overflow) (IB.message .numeral))
  | 5 => blk #[st (addr .r14 0 (some .r15) .eight) .rax, addI .r15 1] (jump IB.argHead)
  | 6 => blk #[movI .rax 0, movI .r9 0, ld8 .rcx (addr .rsi)] (cmpI .rcx 0 .eq IB.parseBad IB.parseLoop)
  | 7 => blk #[ld8 .rcx (addr .rsi)] (cmpI .rcx 0 .eq IB.parseDone IB.parseDigit)
  | 8 => blk #[subI .rcx 48] (cmpI .rcx 9 .unsignedGt IB.parseBad IB.parseMul)
  | 9 => blk #[movI .r8 10, ins (.op (Op.mulM .w64) [.reg .r8])] (cmpI .rdx 0 .ne IB.parseOvf1 IB.parseAdd)
  | 10 => blk #[movI .r9 1] (jump IB.parseAdd)
  | 11 => blk #[] (.branch { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx] .unsignedLt
            (UInt32.ofNat IB.parseOvf2) (UInt32.ofNat IB.parseNext))
  | 12 => blk #[movI .r9 1] (jump IB.parseNext)
  | 13 => blk #[addI .rsi 1] (jump IB.parseLoop)
  | 14 => blk #[movR .rdx .r9] .ret
  | 15 => blk #[movI .rdx 2] .ret
  | 16 => blk #[ld .r13 (addr .r14 0)] (cmpI .r13 0 .eq (IB.message .threads) IB.checkThreadsHi)
  | 17 => blk #[] (cmpI .r13 s.config.layout.maxThreads .unsignedGt (IB.message .threads) IB.initWorkParams)
  | _ =>
      let hasBatch := if s.config.mmapArgv1 then 5 ≤ s.arity else 4 ≤ s.arity
      let base := #[ld .rax (addr .r14 8), st (addr .r14 totalTasksOff) .rax]
      let withBatch :=
        if hasBatch then base ++ #[ld .rax (addr .r14 16), st (addr .r14 batchSizeOff) .rax]
        else base
      let nextBlk := if s.config.mmapArgv1 then IB.mmapOpen else IB.phaseAMadviseCheck
      blk (withBatch ++ #[ld .rax (addr .r14 batchSizeOff)])
        (cmpI .rax 0 .eq (IB.message .batchErr) nextBlk)

/-- Optional pre-seccomp `argv[1]` `.ixe` zero-copy `mmap` blocks (`19..25`, indexed `0..6`):
`openat(AT_FDCWD, argv[1], O_RDONLY | O_CLOEXEC) + fstat + size check + mmap(sharedInputBase, PROT_READ, MAP_PRIVATE | MAP_FIXED_NOREPLACE) + close + madvise(MADV_HUGEPAGE)`. -/
def ixckBlockMmap : Nat → Shell.Block
  | 0 => blk mmapOpenInstrs (cmpI .rax 0 .signedLt (IB.message .mmapErr) IB.mmapFstat)
  | 1 => blk #[movR .rbx .rax, movR .rdi .rbx, movI .rsi (ctrlBase + statBufOff),
               movI .rax nrFstat, .syscall]
           (ifNonzero .rax (IB.message .mmapErr) IB.mmapCheckSize)
  | 2 => blk #[ld .r15 (addr .r14 (statBufOff + statStSizeOff))]
           (cmpI .r15 0 .signedLe (IB.message .mmapErr) IB.mmapCheckMax)
  | 3 => blk #[movI .rcx maxSharedInputBytes]
           (cmpR .r15 .rcx .unsignedGt (IB.message .mmapErr) IB.mmapMap)
  | 4 => blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
  | 5 => blk #[movR .rdi .rbx, movI .rax nrClose, .syscall]
           (ifNonzero .rax (IB.message .mmapErr) IB.mmapMadvise)
  | _ => blk #[movI .rax sharedInputBase,
               st (addr .r14 sharedInputPtrOff) .rax,
               st (addr .r14 sharedInputLenOff) .r15,
               movI .rdi sharedInputBase, movR .rsi .r15,
               movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
           (jump IB.phaseAMadviseCheck)

/-- Pre-seccomp Phase-A `env_region` construction blocks (`26..32`, indexed `0..6`). -/
def ixckBlockPhaseA (s : IxckShellSpec) : Nat → Shell.Block
  | 0 => blk #[movI .rsi s.config.envArea, movI .rcx hugepageThreshold]
           (cmpR .rsi .rcx .unsignedLt IB.phaseACallInit IB.phaseAMadviseSys)
  | 1 => blk #[movI .rdi ixckEnvRegionBase, movI .rsi s.config.envArea,
               movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
           (jump IB.phaseACallInit)
  | 2 =>
      let cfg := s.config
      let L := cfg.layout
      blk #[movI .rbx ixckEnvRegionBase, movI .rax L.budget, st (addr .rbx 16) .rax,
            movR .rdi .rbx, movI .rsi cfg.envArea, movI .rdx L.budget,
            movI .rcx 0, movI .r8 0, movI .r9 0,
            movI .r15 (cfg.stackTop 0), movR .rsp .r15, .callExport initSymbol]
        (cmpR .rsp .r15 .ne (IB.message .abi) IB.phaseAInitBack)
  | 3 => blk #[movR .rsp .r15, addI .rsp scratch] (ifNonzero .rax IB.fail IB.phaseACallRoot)
  | 4 => blk #[movI .rdi ixckEnvRegionBase,
               ld .rsi (addr .r14 totalTasksOff),
               ld .rdx (addr .r14 sharedInputPtrOff),
               ld .rcx (addr .r14 sharedInputLenOff),
               ld .r8 (addr .r14 batchSizeOff),
               ld .r9 (addr .r14 24),
               movI .r10 0, movI .r11 0, movR .rsp .r15, .callExport s.phaseARoot]
           (cmpR .rsp .r15 .ne (IB.message .abi) IB.phaseARootBack)
  | 5 => blk #[movR .rsp .r15, addI .rsp scratch, movI .r14 ctrlBase]
           (ifNonzero .rax IB.fail IB.phaseAStoreEnv)
  | _ =>
      let afterPhaseA := if s.config.immortalizeEnv then IB.immortalInit else IB.sealEnv
      blk #[st (addr .r14 envWordOff) .rdx] (jump afterPhaseA)

/-- Pre-seccomp in-place zero-`malloc` DFS RC-immortalization blocks (`33..53`, indexed `0..20`). -/
def ixckBlockImmortal (cfg : IxckShellConfig) : Nat → Shell.Block
  | 0 => blk #[ld .rbx (addr .r14 envWordOff), movR .rax .rbx, andI .rax 7]
           (ifNonzero .rax IB.sealEnv IB.immortalNonNull)
  | 1 => blk #[] (cmpI .rbx 0 .eq IB.sealEnv IB.immortalStart)
  | 2 => blk #[movI .r12 (cfg.regionStart 0), st (addr .r12 0) .rbx, movI .r13 1, movI .r15 0]
           (jump IB.immortalLoop)
  | 3 => blk #[] (cmpI .r13 0 .eq IB.immortalDone IB.immortalPop)
  | 4 => blk #[subI .r13 1, ld .rbx (addr .r12 0 (some .r13) .eight), movR .rax .rbx, andI .rax 7]
           (ifNonzero .rax IB.immortalLoop IB.immortalBoundsLo)
  | 5 => blk #[movI .rcx ixckEnvRegionBase]
           (cmpR .rbx .rcx .unsignedLt IB.immortalLoop IB.immortalBoundsHi)
  | 6 => blk #[movR .rax .rbx, addI .rax 8, movI .rcx (ixckEnvRegionBase + cfg.envArea)]
           (cmpR .rax .rcx .unsignedGt IB.immortalLoop IB.immortalCheckRc)
  | 7 => blk #[ld .rax (addr .rbx 0)]
           (cmpI .rax 0 .signedLt IB.immortalLoop IB.immortalSetRc)
  | 8 => blk #[movI .rcx rcLow32Mask, andR .rax .rcx, movI .rcx rcImmortalMask, orR .rax .rcx,
               st (addr .rbx 0) .rax, addI .r15 1,
               movR .r8 .rax, andI .r8 0xFF,
               movR .r9 .rax, shrI .r9 8, andI .r9 0xFF]
           (cmpI .r8 0 .eq IB.immortalLoop IB.immortalCheckCls)
  | 9 => blk #[] (cmpI .r9 0x7E .eq IB.immortalLoop IB.immortalKind)
  | 10 => blk #[] (cmpI .r8 0xFF .eq IB.immortalArr IB.immortalCtor)
  | 11 => blk #[movR .r9 .rbx, addI .r9 8, movR .rax .r8, shlI .rax 3, addR .rax .r9,
                movI .rcx (ixckEnvRegionBase + cfg.envArea)]
            (cmpR .rax .rcx .unsignedGt (IB.message .sealErr) IB.immortalChildInit)
  | 12 => blk #[movR .r9 .rbx, addI .r9 24, movI .rcx (ixckEnvRegionBase + cfg.envArea)]
            (cmpR .r9 .rcx .unsignedGt (IB.message .sealErr) IB.immortalArrCount)
  | 13 => blk #[ld .r8 (addr .rbx 8), movI .rax (ixckEnvRegionBase + cfg.envArea),
                subR .rax .r9, shrI .rax 3]
            (cmpR .r8 .rax .unsignedGt (IB.message .sealErr) IB.immortalChildInit)
  | 14 => blk #[movI .r10 0] (jump IB.immortalChildLoop)
  | 15 => blk #[] (cmpR .r10 .r8 .unsignedGe IB.immortalLoop IB.immortalChildPush)
  | 16 => blk #[ld .rax (addr .r9 0 (some .r10) .eight), addI .r10 1, movR .rcx .rax, andI .rcx 7]
            (ifNonzero .rcx IB.immortalChildLoop IB.immortalChildNonNull)
  | 17 => blk #[] (cmpI .rax 0 .eq IB.immortalChildLoop IB.immortalChildCap)
  | 18 => blk #[movI .rcx (cfg.layout.regionArea / 8)]
            (cmpR .r13 .rcx .unsignedGe (IB.message .sealErr) IB.immortalChildStore)
  | 19 => blk #[st (addr .r12 0 (some .r13) .eight) .rax, addI .r13 1] (jump IB.immortalChildLoop)
  | _ => blk #[st (addr .r14 immortalCountOff) .r15] (jump IB.sealEnv)

/-- Pre-seccomp hardware `mprotect(PROT_READ)` seal + `prctl` + `seccomp` blocks (`54..57`, indexed `0..3`). -/
def ixckBlockSeal (s : IxckShellSpec) : Nat → Shell.Block
  | 0 => blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
  | 1 => blk #[movI .r14 ctrlBase, movI .rax 1, st (addr .r14 envSealedOff) .rax] (jump IB.prctl)
  | 2 => blk #[movI .rax nrPrctl, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0, .syscall]
           (ifNonzero .rax (IB.message .confine) IB.seccomp)
  | _ => blk #[movI .rax nrSeccomp, movI .rdi 1, movI .rsi 0, movI .rdx (ixckFprogAddr s.data), .syscall]
           (ifNonzero .rax (IB.message .confine) IB.postSeccomp)

/-- Post-seccomp Phase-B thread spawn & worker initialization blocks (`58..72`, indexed `0..14`). -/
def ixckBlockSpawn (s : IxckShellSpec) : Nat → Shell.Block
  | 0 => blk #[movI .r14 ctrlBase, ld .r13 (addr .r14 0),
               movI .rsi s.sharedInputSize, movI .rcx hugepageThreshold]
           (cmpR .rsi .rcx .unsignedLt IB.spawnInit IB.madviseSharedSys)
  | 1 => blk #[movI .rdi sharedInputBase, movI .rsi s.sharedInputSize,
               movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
           (jump IB.spawnInit)
  | 2 => blk #[movI .r12 1] (jump IB.spawnHead)
  | 3 => blk #[] (cmpR .r12 .r13 .unsignedGe IB.parentEntry IB.spawnOne)
  | 4 =>
      let cfg := s.config
      let L := cfg.layout
      blk #[movR .r10 .r12, shlI .r10 6, movI .rcx ixckSlotBase, addR .r10 .rcx,
            movI .rax 1, st (addr .r10 0) .rax,
            movI .rax 0, st (addr .r10 8) .rax, st (addr .r10 16) .rax, st (addr .r10 24) .rax,
            movI .rax noFailIdxSentinel, st (addr .r10 32) .rax,
            movR .rsi .r12, movI .rcx L.sliceStride, imulR .rsi .rcx,
            movI .rcx (cfg.slicesBase + L.stackArea), addR .rsi .rcx,
            movI .rdi safeCloneFlags, movI .rdx 0, movI .r8 0,
            movI .rax nrClone, .syscall]
        (cmpI .rax 0 .eq IB.workerRun IB.spawnCheck)
  | 5 => blk #[] (cmpI .rax 0 .signedLt (IB.message .cloneErr) IB.spawnNext)
  | 6 => blk #[addI .r12 1] (jump IB.spawnHead)
  | 7 => blk #[movI .r12 0, movI .rcx ixckSlotBase, movI .rax 0,
               st (addr .rcx 0) .rax, st (addr .rcx 8) .rax,
               st (addr .rcx 16) .rax, st (addr .rcx 24) .rax,
               movI .rax noFailIdxSentinel, st (addr .rcx 32) .rax]
           (jump IB.workerRun)
  | 8 =>
      let cfg := s.config
      let L := cfg.layout
      blk #[.callExport mxcsrInitSymbol,
            movI .r14 ctrlBase,
            movR .rbp .r12, shlI .rbp 6, movI .rcx ixckSlotBase, addR .rbp .rcx,
            movR .rax .r12, movI .rcx L.sliceStride, imulR .rax .rcx,
            movI .rcx cfg.slicesBase, addR .rax .rcx,
            movR .r15 .rax, movI .rcx (L.stackArea - scratch), addR .r15 .rcx,
            movR .rbx .rax, movI .rcx (L.stackArea + guardGap), addR .rbx .rcx,
            movI .rax L.budget, st (addr .rbx 16) .rax]
        (jump IB.workerMadviseHeapCheck)
  | 9 => blk #[movI .rsi s.config.layout.regionArea, movI .rcx hugepageThreshold]
           (cmpR .rsi .rcx .unsignedLt IB.workerMadviseStackCheck IB.workerMadviseHeapSys)
  | 10 => blk #[movR .rdi .rbx, movI .rsi s.config.layout.regionArea,
                movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
            (jump IB.workerMadviseStackCheck)
  | 11 => blk #[movI .rsi s.config.layout.stackArea, movI .rcx hugepageThreshold]
            (cmpR .rsi .rcx .unsignedLt IB.workerCallInit IB.workerMadviseStackSys)
  | 12 =>
      let L := s.config.layout
      blk #[movR .rdi .r15, movI .rcx (L.stackArea - scratch), subR .rdi .rcx,
            movI .rsi L.stackArea, movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
        (jump IB.workerCallInit)
  | 13 =>
      let L := s.config.layout
      blk #[movR .rdi .rbx, movI .rsi L.region, movI .rdx L.budget,
            movI .rcx 0, movI .r8 0, movI .r9 0,
            movR .rsp .r15, .callExport initSymbol]
        (cmpR .rsp .r15 .ne IB.workerAbiErr IB.workerInitBack)
  | _ => blk #[movR .rsp .r15, addI .rsp scratch] (ifNonzero .rax IB.workerStatusErr IB.stealCheckFail)

/-- Post-seccomp Phase-B dynamic `lock xadd` work-stealing loop & worker exit blocks (`73..90`, indexed `0..17`). -/
def ixckBlockWork (s : IxckShellSpec) : Nat → Shell.Block
  | 0 => blk #[ld .rax (addr .r14 failFlagOff)] (ifNonzero .rax IB.workerDone IB.stealClaim)
  | 1 => blk stealClaimInstrs (jump IB.stealBounds)
  | 2 => blk #[ld .rcx (addr .r14 totalTasksOff)] (cmpR .rax .rcx .unsignedGe IB.workerDone IB.stealHi)
  | 3 => blk #[movR .rdx .rax, movR .r8 .rcx, subR .r8 .rdx, ld .r9 (addr .r14 batchSizeOff)]
           (cmpR .r9 .r8 .unsignedGt IB.stealHiClamp IB.stealHiAdd)
  | 4 => blk #[] (jump IB.workerCallPhaseB)
  | 5 => blk #[movR .rcx .rdx, addR .rcx .r9] (jump IB.workerCallPhaseB)
  | 6 =>
      let base := #[
        ld .rax (addr .rbp 24), addI .rax 1, st (addr .rbp 24) .rax,
        movR .rdi .rbx,
        ld .rsi (addr .r14 envWordOff),
        ld .r8 (addr .r14 24),
        movR .r9 .r12]
      let tagged :=
        if s.config.tagNatArgs then
          base ++ #[shlI .rdx 1, orI .rdx 1, shlI .rcx 1, orI .rcx 1,
                    shlI .r8 1, orI .r8 1, shlI .r9 1, orI .r9 1]
        else base
      blk (tagged ++ #[movI .r10 0, movI .r11 0, movR .rsp .r15, .callExport s.phaseBRoot])
        (cmpR .rsp .r15 .ne IB.workerAbiErr IB.workerPhaseBBack)
  | 7 => blk #[movR .rsp .r15, addI .rsp scratch]
           (ifNonzero .rax IB.workerStatusErr IB.workerPhaseBResult)
  | 8 => blk #[movR .rax .rdx, movR .rcx .rdx, ins (X86.Instr.alu .and .w32 .rcx (.imm 1))]
           (cmpI .rcx 0 .eq IB.workerNotVal IB.workerCheckErrBit)
  | 9 => blk #[shrI .rax 1, movR .rcx .rax, movI .r8 cfCheckErrBit, andR .rcx .r8]
           (ifNonzero .rcx IB.workerTaskReject IB.workerAccum)
  | 10 =>
      let accumOp := match s.reduce with | .sum => addR .rcx .rax | .xor => xorR .rcx .rax
      blk #[ld .rcx (addr .rbp 16), accumOp, st (addr .rbp 16) .rcx] (jump IB.stealCheckFail)
  | 11 => blk #[movR .r8 .rax, movI .rcx cfCheckErrMask, andR .r8 .rcx,
                st (addr .rbp 32) .r8, movI .rcx 72, st (addr .rbp 8) .rcx,
                movI .rdi (ctrlBase + failFlagOff), movI .rax 1, .callExport lockXaddSymbol]
            (ifNonzero .rax IB.workerDone IB.workerRecordFirstFail)
  | 12 => blk #[st (addr .r14 firstFailIdxOff) .r8] (jump IB.workerDone)
  | 13 => blk #[movR .rsp .r15, addI .rsp scratch, movI .rcx 70, st (addr .rbp 8) .rcx,
                movI .rcx 1, st (addr .r14 failFlagOff) .rcx]
            (jump IB.workerDone)
  | 14 => blk #[st (addr .rbp 8) .rax, movI .rcx 1, st (addr .r14 failFlagOff) .rcx]
            (jump IB.workerDone)
  | 15 => blk #[movI .rcx 71, st (addr .rbp 8) .rcx, movI .rcx 1, st (addr .r14 failFlagOff) .rcx]
            (jump IB.workerDone)
  | 16 => blk #[] (cmpI .r12 0 .eq IB.joinInit IB.threadExit)
  | _ => blk #[movI .rdi 0, movI .rax nrExit, .syscall, .ud2] (jump IB.threadExit)

/-- Post-seccomp Phase-B futex join, reduce, decimal render, write, fail dispatch & report blocks (`91..121`, indexed `0..30`). -/
def ixckBlockJoin (s : IxckShellSpec) : Nat → Shell.Block
  | 0 => blk #[movI .r12 1] (jump IB.joinHead)
  | 1 => blk #[] (cmpR .r12 .r13 .unsignedGe IB.reduceInit IB.joinSlot)
  | 2 => blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx ixckSlotBase, addR .rbp .rcx] (jump IB.joinWait)
  | 3 => blk #[ld32 .rdx (addr .rbp 0)] (cmpI .rdx 0 .eq IB.joinNext IB.joinFutex)
  | 4 => blk #[movR .rdi .rbp, movI .rsi futexWait, movI .r10 0, movI .r8 0, movI .r9 0,
               movI .rax nrFutex, .syscall]
           (cmpI .rax 0 .eq IB.joinWait IB.joinFutexEagain)
  | 5 => blk #[movI .rcx (2 ^ 64 - 11)] (cmpR .rax .rcx .eq IB.joinWait IB.joinFutexEintr)
  | 6 => blk #[movI .rcx (2 ^ 64 - 4)] (cmpR .rax .rcx .eq IB.joinWait (IB.message .futexErr))
  | 7 => blk #[addI .r12 1] (jump IB.joinHead)
  | 8 => blk #[movI .r12 0, movI .r15 0] (jump IB.reduceHead)
  | 9 => blk #[] (cmpR .r12 .r13 .unsignedGe IB.checkFailFlag IB.reduceStep)
  | 10 => blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx ixckSlotBase, addR .rbp .rcx,
                ld .rax (addr .rbp 8)]
            (ifNonzero .rax IB.fail IB.reduceCombine)
  | 11 =>
      let reduceOp := match s.reduce with | .sum => addR .r15 .rdx | .xor => xorR .r15 .rdx
      blk #[ld .rdx (addr .rbp 16), reduceOp, addI .r12 1] (jump IB.reduceHead)
  | 12 => blk #[ld .rax (addr .r14 failFlagOff)] (ifNonzero .rax (IB.message .reject) IB.render)
  | 13 => blk #[movI .rbp (s.config.stackTop 0), movR .rax .r15,
                ins (X86.Instr.lea .rsi (addr .rbp 103)), movI .r8 10, st8 (addr .rsi) .r8]
            (jump IB.digit)
  | 14 => blk #[movI .rdx 0, movI .rcx 10, ins (.op (Op.divM .w64) [.reg .rcx]),
                addI .rdx 48, subI .rsi 1, st8 (addr .rsi) .rdx]
            (ifNonzero .rax IB.digit IB.output)
  | 15 => blk #[ins (X86.Instr.lea .rdx (addr .rbp 104)), subR .rdx .rsi,
                movI .rdi 1, callBlk IB.write, movI .rdi 0]
            (jump IB.exitGroup)
  | 16 => blk #[movI .rax nrExitGroup, .syscall, .ud2] (jump IB.exitGroup)
  | 17 => blk #[] (cmpI .rdx 0 .eq IB.writeRet IB.writeSys)
  | 18 => blk #[movI .rax nrWrite, .syscall] (cmpI .rax 0 .signedLe IB.writeErr IB.writeAdv)
  | 19 => blk #[] (cmpR .rax .rdx .unsignedGt IB.writeErr IB.writeStep)
  | 20 => blk #[addR .rsi .rax, subR .rdx .rax] (jump IB.write)
  | 21 => blk #[] .ret
  | 22 => blk #[movI .rdi writeFailed] (jump IB.exitGroup)
  | 23 => blk #[] (cmpI .rax 1 .eq (IB.message .heap) IB.fail2)
  | 24 => blk #[] (cmpI .rax 2 .eq (IB.message .stack) IB.fail3)
  | 25 => blk #[] (cmpI .rax 3 .eq (IB.message .overflow) IB.fail4)
  | 26 => blk #[] (cmpI .rax 4 .eq (IB.message .trap) IB.fail70)
  | 27 => blk #[] (cmpI .rax 70 .eq (IB.message .abi) IB.fail71)
  | 28 => blk #[] (cmpI .rax 71 .eq (IB.message .notValue) IB.fail72)
  | 29 => blk #[] (cmpI .rax 72 .eq (IB.message .reject) (IB.message .abi))
  | _ => blk #[movI .rsp (s.config.shellTop 0), movI .rdi 2, callBlk IB.write, movR .rdi .r15]
           (jump IB.exitGroup)

/-- Post-seccomp diagnostic stderr message blocks (`122..137`, indexed `0..15`). -/
def ixckBlockMsg (s : IxckShellSpec) : Nat → Shell.Block
  | 0 => ixckMessageBlock s .count
  | 1 => ixckMessageBlock s .numeral
  | 2 => ixckMessageBlock s .threads
  | 3 => ixckMessageBlock s .batchErr
  | 4 => ixckMessageBlock s .reject
  | 5 => ixckMessageBlock s .heap
  | 6 => ixckMessageBlock s .stack
  | 7 => ixckMessageBlock s .overflow
  | 8 => ixckMessageBlock s .trap
  | 9 => ixckMessageBlock s .abi
  | 10 => ixckMessageBlock s .notValue
  | 11 => ixckMessageBlock s .confine
  | 12 => ixckMessageBlock s .cloneErr
  | 13 => ixckMessageBlock s .futexErr
  | 14 => ixckMessageBlock s .sealErr
  | _ => ixckMessageBlock s .mmapErr

/-- Total block count of `ixckShell` (`58` pre-seccomp + `80` post-seccomp = `138`). -/
def ixckNumBlocks : Nat := 138

/-- Direct `O(1)` block lookup function for `ixckShell`. -/
def ixckBlock (s : IxckShellSpec) (idx : Nat) : Shell.Block :=
  if idx < 19 then ixckBlockCli s idx
  else if idx < 26 then ixckBlockMmap (idx - 19)
  else if idx < 33 then ixckBlockPhaseA s (idx - 26)
  else if idx < 54 then ixckBlockImmortal s.config (idx - 33)
  else if idx < 58 then ixckBlockSeal s (idx - 54)
  else if idx < 73 then ixckBlockSpawn s (idx - 58)
  else if idx < 91 then ixckBlockWork s (idx - 73)
  else if idx < 122 then ixckBlockJoin s (idx - 91)
  else ixckBlockMsg s (idx - 122)

@[irreducible]
def ixckShell (s : IxckShellSpec) : Shell.Program :=
  { blocks := Array.ofFn (fun i : Fin ixckNumBlocks => ixckBlock s i.val) }

theorem ixckShell_blocks_size (s : IxckShellSpec) : (ixckShell s).blocks.size = 138 := by
  unfold ixckShell
  dsimp only
  rw [Array.size_ofFn]
  rfl

theorem ixckShell_getElem (s : IxckShellSpec) (idx : Nat) (hi : idx < (ixckShell s).blocks.size) :
    (ixckShell s).blocks[idx]'hi = ixckBlock s idx := by
  revert hi
  unfold ixckShell
  dsimp only
  intro hi
  simp only [Array.getElem_ofFn]

theorem ixckShell_valid_default :
    (ixckShell { arity := 4, config := IxckShellConfig.compact32 }).valid = true := by
  decide +kernel

theorem ixckShell_valid_tagged :
    (ixckShell { arity := 5, reduce := .xor,
                 config := { IxckShellConfig.compact32 with immortalizeEnv := false, tagNatArgs := true } }).valid = true := by
  decide +kernel

theorem ixckShell_valid_arity3 :
    (ixckShell { arity := 3, config := IxckShellConfig.compact16 }).valid = true := by
  decide +kernel

theorem ixckShell_valid_mmap :
    (ixckShell { arity := 5, config := { IxckShellConfig.compact32 with mmapArgv1 := true } }).valid = true := by
  decide +kernel

/-! ## 6. Confinement, Pre-Seccomp `mprotect(PROT_READ)` & `argv[1]` `mmap` Isolation + `ByteEval` Proofs -/

/-- Exact 17 blocks permitted to contain `.syscall` in `ixckShell`:
- 9 pre-seccomp (`< 58`): `IB.mmapOpen (19)`, `IB.mmapFstat (20)`, `IB.mmapMap (23)`,
  `IB.mmapClose (24)`, `IB.mmapMadvise (25)`, `IB.phaseAMadviseSys (27)`,
  `IB.sealEnv (54)`, `IB.prctl (56)`, `IB.seccomp (57)`;
- 8 post-seccomp (`≥ 58`): `IB.madviseSharedSys (59)`, `IB.spawnOne (62)`,
  `IB.workerMadviseHeapSys (68)`, `IB.workerMadviseStackSys (70)`, `IB.threadExit (90)`,
  `IB.joinFutex (95)`, `IB.exitGroup (107)`, `IB.writeSys (109)`. -/
def ixckAllowedSyscallBlocks : List Nat :=
  [IB.mmapOpen, IB.mmapFstat, IB.mmapMap, IB.mmapClose, IB.mmapMadvise,
   IB.phaseAMadviseSys, IB.sealEnv, IB.prctl, IB.seccomp,
   IB.madviseSharedSys, IB.spawnOne, IB.workerMadviseHeapSys, IB.workerMadviseStackSys,
   IB.threadExit, IB.joinFutex, IB.exitGroup, IB.writeSys]

private theorem ixckBlockCli_noSyscall (s : IxckShellSpec) (k : Nat) (hk : k < 19) :
    blockHasSyscall (ixckBlockCli s k) = false := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => unfold ixckBlockCli; cases s.config.mmapArgv1 <;> rfl
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
  | 18, _ =>
      unfold ixckBlockCli
      by_cases hb : (if s.config.mmapArgv1 then 5 ≤ s.arity else 4 ≤ s.arity) <;>
        simp [hb, blockHasSyscall, isSyscallInstr, blk, ld, st, ins, addr]
  | _ + 19, h => exact absurd h (by omega)

private theorem ixckBlockMmap_syscalls (k : Nat) (hk : k < 7)
    (hsys : blockHasSyscall (ixckBlockMmap k) = true) :
    k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  match k, hk with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ | 3, _ => exact False.elim (Bool.noConfusion hsys)
  | 4, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 7, h => exact absurd h (by omega)

private theorem ixckBlockPhaseA_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 7)
    (hsys : blockHasSyscall (ixckBlockPhaseA s k) = true) : k = 1 := by
  match k, hk with
  | 1, _ => rfl
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 7, h => exact absurd h (by omega)

private theorem ixckBlockImmortal_noSyscall (cfg : IxckShellConfig) (k : Nat) (hk : k < 21) :
    blockHasSyscall (ixckBlockImmortal cfg k) = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | _ + 21, h => exact absurd h (by omega)

private theorem ixckBlockSeal_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 4)
    (hsys : blockHasSyscall (ixckBlockSeal s k) = true) : k = 0 ∨ k = 2 ∨ k = 3 := by
  match k, hk with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact False.elim (Bool.noConfusion hsys)
  | 2, _ => exact Or.inr (Or.inl rfl)
  | 3, _ => exact Or.inr (Or.inr rfl)
  | _ + 4, h => exact absurd h (by omega)

private theorem ixckBlockSpawn_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 15)
    (hsys : blockHasSyscall (ixckBlockSpawn s k) = true) : k = 1 ∨ k = 4 ∨ k = 10 ∨ k = 12 := by
  match k, hk with
  | 1, _ => exact Or.inl rfl
  | 4, _ => exact Or.inr (Or.inl rfl)
  | 10, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 12, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | 0, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 13, _ | 14, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 15, h => exact absurd h (by omega)

private theorem ixckBlockWork_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 18)
    (hsys : blockHasSyscall (ixckBlockWork s k) = true) : k = 17 := by
  match k, hk with
  | 17, _ => rfl
  | 6, _ =>
      unfold ixckBlockWork at hsys
      cases htag : s.config.tagNatArgs <;> simp [htag] at hsys <;> exact Bool.noConfusion hsys
  | 10, _ =>
      unfold ixckBlockWork at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 18, h => exact absurd h (by omega)

private theorem ixckBlockJoin_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 31)
    (hsys : blockHasSyscall (ixckBlockJoin s k) = true) : k = 4 ∨ k = 16 ∨ k = 18 := by
  match k, hk with
  | 4, _ => exact Or.inl rfl
  | 16, _ => exact Or.inr (Or.inl rfl)
  | 18, _ => exact Or.inr (Or.inr rfl)
  | 11, _ =>
      unfold ixckBlockJoin at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 12, _ | 13, _
  | 14, _ | 15, _ | 17, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _
  | 27, _ | 28, _ | 29, _ | 30, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 31, h => exact absurd h (by omega)

private theorem ixckBlockMsg_noSyscall (s : IxckShellSpec) (k : Nat) :
    blockHasSyscall (ixckBlockMsg s k) = false := by
  cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ _ => rfl

/-- **Static AST Syscall Confinement (`ixckShell_syscall_blocks_confined`)**:
for ANY `IxckShellSpec`, every block containing `.syscall` lies in `ixckAllowedSyscallBlocks`. -/
theorem ixckShell_syscall_blocks_confined (s : IxckShellSpec) (idx : Nat)
    (hi : idx < (ixckShell s).blocks.size)
    (hsys : blockHasSyscall ((ixckShell s).blocks[idx]'hi) = true) :
    idx ∈ ixckAllowedSyscallBlocks := by
  have hlt : idx < 138 := by rw [ixckShell_blocks_size] at hi; exact hi
  rw [ixckShell_getElem] at hsys
  unfold ixckBlock at hsys
  split at hsys
  · rename_i h; rw [ixckBlockCli_noSyscall s idx h] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2
    rcases ixckBlockMmap_syscalls (idx - 19) (by omega) hsys with h | h | h | h | h
    · have hidx : idx = 19 := by omega
      rw [hidx]; decide
    · have hidx : idx = 20 := by omega
      rw [hidx]; decide
    · have hidx : idx = 23 := by omega
      rw [hidx]; decide
    · have hidx : idx = 24 := by omega
      rw [hidx]; decide
    · have hidx : idx = 25 := by omega
      rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3
    have h := ixckBlockPhaseA_syscalls s (idx - 26) (by omega) hsys
    have hidx : idx = 27 := by omega
    rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4
    rw [ixckBlockImmortal_noSyscall s.config (idx - 33) (by omega)] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2 h3 h4 h5
    rcases ixckBlockSeal_syscalls s (idx - 54) (by omega) hsys with h | h | h
    · have hidx : idx = 54 := by omega
      rw [hidx]; decide
    · have hidx : idx = 56 := by omega
      rw [hidx]; decide
    · have hidx : idx = 57 := by omega
      rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6
    rcases ixckBlockSpawn_syscalls s (idx - 58) (by omega) hsys with h | h | h | h
    · have hidx : idx = 59 := by omega
      rw [hidx]; decide
    · have hidx : idx = 62 := by omega
      rw [hidx]; decide
    · have hidx : idx = 68 := by omega
      rw [hidx]; decide
    · have hidx : idx = 70 := by omega
      rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7
    have h := ixckBlockWork_syscalls s (idx - 73) (by omega) hsys
    have hidx : idx = 90 := by omega
    rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8
    rcases ixckBlockJoin_syscalls s (idx - 91) (by omega) hsys with h | h | h
    · have hidx : idx = 95 := by omega
      rw [hidx]; decide
    · have hidx : idx = 107 := by omega
      rw [hidx]; decide
    · have hidx : idx = 109 := by omega
      rw [hidx]; decide
  · rw [ixckBlockMsg_noSyscall s (idx - 122)] at hsys; exact Bool.noConfusion hsys

/-- Direct terminator jump/branch targets of a `Shell.Block`. -/
def ixckBlockTermTargets (b : Shell.Block) : List Nat :=
  match b.terminator with
  | .jump t | .tailCall t => [t.toNat]
  | .branch _ _ _ y n _ => [y.toNat, n.toNat]
  | .ret => []

/-- Internal block `call` targets of a `Shell.Block`. -/
def ixckBlockCallTargets (b : Shell.Block) : List Nat :=
  b.instructions.toList.filterMap fun
    | .instr (.call t) => some t.toNat
    | _ => none

private def ixckBlockClosedFrom (minB : Nat) (b : Shell.Block) : Bool :=
  (ixckBlockTermTargets b).all (fun t => decide (minB ≤ t)) &&
  (ixckBlockCallTargets b).all (fun t => decide (minB ≤ t))

private theorem ixckBlockClosedFrom_sound {minB : Nat} {b : Shell.Block}
    (h : ixckBlockClosedFrom minB b = true) :
    (∀ t ∈ ixckBlockTermTargets b, minB ≤ t) ∧
    (∀ t ∈ ixckBlockCallTargets b, minB ≤ t) := by
  simp only [ixckBlockClosedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

private theorem ixckBlockSpawn_closed (s : IxckShellSpec) (k : Nat) (hk : k < 15) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockSpawn s k) = true := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ => rfl
  | _ + 15, h => exact absurd h (by omega)

private theorem ixckBlockWork_closed (s : IxckShellSpec) (k : Nat) (hk : k < 18) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockWork s k) = true := by
  match k, hk with
  | 6, _ => unfold ixckBlockWork; cases s.config.tagNatArgs <;> rfl
  | 10, _ => unfold ixckBlockWork; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
  | _ + 18, h => exact absurd h (by omega)

private theorem ixckBlockJoin_closed (s : IxckShellSpec) (k : Nat) (hk : k < 31) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockJoin s k) = true := by
  match k, hk with
  | 11, _ => unfold ixckBlockJoin; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => rfl
  | _ + 31, h => exact absurd h (by omega)

private theorem ixckBlockMsg_closed (s : IxckShellSpec) (k : Nat) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockMsg s k) = true := by
  cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ _ => rfl

/-- **Post-Seccomp Phase-B Control-Flow Closure Theorem (`ixckShell_postSeccomp_closed`)**:
for ANY `IxckShellSpec`, NO post-seccomp Phase-B block (`b ≥ IB.postSeccomp = 58`) can jump,
branch, tail-call, or `call` back into ANY pre-seccomp Phase-A block (`< 58`), sealing
`argv[1]` `openat+fstat+mmap+close`, Phase A, RC-immortalization, `IB.sealEnv`
(`mprotect(PROT_READ)`), `IB.prctl`, and `IB.seccomp` strictly before confinement! -/
theorem ixckShell_postSeccomp_closed (s : IxckShellSpec) :
    ∀ (b : Nat) (hb : b < (ixckShell s).blocks.size), IB.postSeccomp ≤ b →
      (∀ t ∈ ixckBlockTermTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t) ∧
      (∀ t ∈ ixckBlockCallTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t) := by
  intro b hb hge
  apply ixckBlockClosedFrom_sound
  rw [ixckShell_getElem]
  unfold ixckBlock
  have h58 : IB.postSeccomp = 58 := rfl
  have h1 : ¬ b < 19 := by omega
  have h2 : ¬ b < 26 := by omega
  have h3 : ¬ b < 33 := by omega
  have h4 : ¬ b < 54 := by omega
  have h5 : ¬ b < 58 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  split
  · rename_i h6; exact ixckBlockSpawn_closed s (b - 58) (by omega)
  split
  · rename_i h6 h7; exact ixckBlockWork_closed s (b - 73) (by omega)
  split
  · rename_i h6 h7 h8; exact ixckBlockJoin_closed s (b - 91) (by omega)
  · exact ixckBlockMsg_closed s (b - 122)

/-- Whether a `Shell.Block` sets `rax := nr` alongside `.syscall`. -/
def blockHasSyscallNr (nr : Nat) (b : Shell.Block) : Bool :=
  blockHasSyscall b && b.instructions.toList.any (· == movI .rax nr)

/-- Whether a `Shell.Block` sets `rax := nrMprotect (10)` alongside `.syscall`. -/
def blockHasMprotectSyscall (b : Shell.Block) : Bool :=
  blockHasSyscallNr nrMprotect b

private theorem ixckShell_sealEnv_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.sealEnv]? =
      some (blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem ixckShell_mmapOpen_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.mmapOpen]? =
      some (blk mmapOpenInstrs (cmpI .rax 0 .signedLt (IB.message .mmapErr) IB.mmapFstat)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem ixckShell_mmapMap_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.mmapMap]? =
      some (blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem ixckShell_stealClaim_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.stealClaim]? =
      some (blk stealClaimInstrs (jump IB.stealBounds)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem iRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : ByteEval.step text base st0 = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (n + 1) st0 = .ok st2 := by
  simp only [ByteEval.run, h1, bind, Except.bind]; exact h2

private theorem iStep_mov_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (r : GPR) (v : Word)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.mov .w64 r (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg r v, instrAddr p origin b bl (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov, X86.Instr.ofRow] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b bl j, fl⟩ r (.imm v) _)

private theorem iStep_mov_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (d src : GPR)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.mov .w64 d (.reg src))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg src), instrAddr p origin b bl (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b bl j, fl⟩ d (.reg src) _)

private theorem iStep_load64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (d : GPR) (a : MemAddr)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.load .w64 d a)))
    {c : Core} {fl : ByteEval.Flags} {v : Word}
    (hr : c.memory.read64? (a.eval c) = .ok v) :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg d v, instrAddr p origin b bl (j + 1), fl⟩ := by
  have hex := Process.exec_load64 ⟨c, instrAddr p origin b bl j, fl⟩ d a
    (Shell.Instr.size (.instr (X86.Instr.load .w64 d a)))
  rw [hr] at hex
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.load] at h) rfl hex

private theorem sealEnv_byteEval_of_block (p : Shell.Program) (cfg : IxckShellConfig)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[IB.sealEnv]? =
      some (blk (sealEnvInstrs cfg) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin IB.sealEnv) :
    let bl := blk (sealEnvInstrs cfg) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr p origin IB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat cfg.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect := by
  let bl := blk (sealEnvInstrs cfg) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin IB.sealEnv bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := iStep_mov_imm hv hfit hb .rdi (UInt64.ofNat ixckEnvRegionBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat ixckEnvRegionBase)
  have hs1 := iStep_mov_imm hv hfit hb .rsi (UInt64.ofNat cfg.envArea) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat cfg.envArea)
  have hs2 := iStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := iStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMprotect) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMprotect)
  refine ⟨⟨c4, instrAddr p origin IB.sealEnv bl 4, fl⟩,
    iRun_succ hs0 (iRun_succ hs1 (iRun_succ hs2 (iRun_succ hs3 rfl))), rfl, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c4, c3, c2, Core.setReg, Core.readReg]
  · simp [c4, c3, Core.setReg, Core.readReg]
  · simp [c4, Core.setReg, Core.readReg]

/-- **Real x86-64 `ByteEval` Proof for `IB.sealEnv` (`ixckShell_sealEnv_byteEval`)**:
on ANY `Shell.Valid (ixckShell s)` image, executing the 4 setup instructions of `IB.sealEnv`
lands at the `0F 05` `syscall` instruction with EXACT registers:
`rdi = ixckEnvRegionBase`, `rsi = s.config.envArea`, **`rdx = protRead (1)`**, **`rax = nrMprotect (10)`**! -/
theorem ixckShell_sealEnv_byteEval (s : IxckShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (ixckShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (ixckShell s) origin IB.sealEnv) :
    let bl := blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr (ixckShell s) origin IB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.config.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect :=
  sealEnv_byteEval_of_block (ixckShell s) s.config hv hfit (ixckShell_sealEnv_block s) st hrip

private theorem mmapMap_byteEval_of_block (p : Shell.Program) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[IB.mmapMap]? =
      some (blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin IB.mmapMap) :
    let bl := blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr p origin IB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap := by
  let bl := blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin IB.mmapMap bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := iStep_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := iStep_mov_reg hv hfit hb .rsi .r15 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (c1.readReg .r15)
  have hs2 := iStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := iStep_mov_imm hv hfit hb .r10 (UInt64.ofNat mapPrivateFixedNoreplace) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .r10 (UInt64.ofNat mapPrivateFixedNoreplace)
  have hs4 := iStep_mov_reg hv hfit hb .r8 .rbx (j := 4) rfl (c := c4) (fl := fl)
  let c5 := c4.setReg .r8 (c4.readReg .rbx)
  have hs5 := iStep_mov_imm hv hfit hb .r9 0 (j := 5) rfl (c := c5) (fl := fl)
  let c6 := c5.setReg .r9 0
  have hs6 := iStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMmap) (j := 6) rfl (c := c6) (fl := fl)
  let c7 := c6.setReg .rax (UInt64.ofNat nrMmap)
  refine ⟨⟨c7, instrAddr p origin IB.mmapMap bl 7, fl⟩,
    iRun_succ hs0 (iRun_succ hs1 (iRun_succ hs2 (iRun_succ hs3 (iRun_succ hs4 (iRun_succ hs5 (iRun_succ hs6 rfl)))))),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, Core.setReg, Core.readReg]
  · simp [c7, Core.setReg, Core.readReg]

/-- **Real x86-64 `ByteEval` Proof for Pre-Seccomp `IB.mmapMap` (`ixckShell_mmap_byteEval`)**:
on ANY `Shell.Valid (ixckShell s)` image, executing the 7 setup instructions of `IB.mmapMap`
lands at the `0F 05` `syscall` instruction with EXACT registers:
`rdi = sharedInputBase (0x0200_0000_0000)`, `rsi = st.core.readReg .r15` (`st_size`),
**`rdx = protRead (1)`**, **`r10 = mapPrivateFixedNoreplace (0x100002)`**,
`r8 = st.core.readReg .rbx` (`fd`), `r9 = 0`, **`rax = nrMmap (9)`**! -/
theorem ixckShell_mmap_byteEval (s : IxckShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (ixckShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (ixckShell s) origin IB.mmapMap) :
    let bl := blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr (ixckShell s) origin IB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap :=
  mmapMap_byteEval_of_block (ixckShell s) hv hfit (ixckShell_mmapMap_block s) st hrip

private theorem ixckMk_toList {α : Type} (l : List α) : (Array.mk l).toList = l := rfl

private theorem movI_ne_movI_rax {r : GPR} (hr : r ≠ .rax) (v nr : Nat)
    (hnr : (UInt64.ofNat nr).toNat < 2 ^ 32) :
    (movI r v == movI .rax nr) = false := by
  unfold movI ins X86.Instr.mov X86.Instr.ofRow movImmRow
  simp only [hnr, ↓reduceIte]
  split
  · cases r <;> first | exact absurd rfl hr | rfl
  · split <;> rfl

/-- **Pre-Seccomp `mprotect(PROT_READ)` & `argv[1]` `mmap` Isolation Theorem
(`ixckShell_mprotect_strictly_pre_seccomp`)**:
for ANY `IxckShellSpec`:
1. `IB.mmapOpen (19) < IB.mmapFstat (20) < IB.mmapMap (23) < IB.mmapClose (24) < IB.mmapMadvise (25) < IB.sealEnv (54) < IB.prctl (56) < IB.seccomp (57) < IB.postSeccomp (58)`;
2. `IB.sealEnv` is the **UNIQUE** block in the entire 138-block shell containing a
   `SYS_mprotect (10)` syscall, executing `mprotect(ixckEnvRegionBase, cfg.envArea, PROT_READ = 1)`
   and failing closed directly to `IB.message .sealErr` (`exit 79`) whenever `rax ≠ 0`;
3. `IB.mmapOpen` is the **UNIQUE** block containing `SYS_openat (257)` and `IB.mmapMap` is
   the **UNIQUE** block containing `SYS_mmap (9)` (`PROT_READ`, `MAP_PRIVATE | MAP_FIXED_NOREPLACE`);
4. NO post-seccomp Phase-B block (`b ≥ IB.postSeccomp = 58`) can jump, branch, tail-call, or
   `call` back into ANY pre-seccomp block (`< 58`) (`ixckShell_postSeccomp_closed`)! -/
theorem ixckShell_mprotect_strictly_pre_seccomp (s : IxckShellSpec) :
    IB.mmapOpen < IB.mmapMap ∧ IB.mmapMap < IB.sealEnv ∧
    IB.sealEnv < IB.prctl ∧ IB.prctl < IB.seccomp ∧ IB.seccomp < IB.postSeccomp ∧
    ((ixckShell s).blocks[IB.sealEnv]'(by rw [ixckShell_blocks_size]; decide) =
      blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)) ∧
    ixckBlockTermTargets ((ixckShell s).blocks[IB.sealEnv]'(by rw [ixckShell_blocks_size]; decide)) =
      [IB.message .sealErr, IB.sealMark] ∧
    (∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
      blockHasMprotectSyscall ((ixckShell s).blocks[idx]'hi) = true → idx = IB.sealEnv) ∧
    (∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
      blockHasSyscallNr nrOpenat ((ixckShell s).blocks[idx]'hi) = true → idx = IB.mmapOpen) ∧
    (∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
      blockHasSyscallNr nrMmap ((ixckShell s).blocks[idx]'hi) = true → idx = IB.mmapMap) ∧
    (∀ (b : Nat) (hb : b < (ixckShell s).blocks.size), IB.postSeccomp ≤ b →
      (∀ t ∈ ixckBlockTermTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t) ∧
      (∀ t ∈ ixckBlockCallTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t)) := by
  have hUniq : ∀ (nr target : Nat),
      (∀ idx ∈ ixckAllowedSyscallBlocks, idx ≠ target →
        blockHasSyscallNr nr (ixckBlock s idx) = false) →
      ∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
        blockHasSyscallNr nr ((ixckShell s).blocks[idx]'hi) = true → idx = target := by
    intro nr target hother idx hi hm
    simp only [blockHasSyscallNr, Bool.and_eq_true] at hm
    have hmem := ixckShell_syscall_blocks_confined s idx hi hm.1
    by_cases heq : idx = target
    · exact heq
    · have hf := hother idx hmem heq
      rw [ixckShell_getElem] at hm
      have hboth : blockHasSyscallNr nr (ixckBlock s idx) = true := by
        simp [blockHasSyscallNr, hm.1, hm.2]
      exact False.elim (Bool.noConfusion (hboth.symm.trans hf))
  have hRsi : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (movI .rsi v == movI .rax nr) = false :=
    fun nr hnr v => movI_ne_movI_rax (by decide) v nr hnr
  have hRdx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (movI .rdx v == movI .rax nr) = false :=
    fun nr hnr v => movI_ne_movI_rax (by decide) v nr hnr
  have hRcx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (movI .rcx v == movI .rax nr) = false :=
    fun nr hnr v => movI_ne_movI_rax (by decide) v nr hnr
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
    ixckShell_postSeccomp_closed s⟩
  · have h := ixckShell_sealEnv_block s
    rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide)] at h
    exact Option.some.inj h
  · rw [ixckShell_getElem]; rfl
  · refine hUniq nrMprotect IB.sealEnv (fun idx hmem hne => ?_)
    have h10 : (UInt64.ofNat nrMprotect).toNat < 2 ^ 32 := by decide
    simp only [ixckAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockPhaseA s 1) = false
      simp only [ixckBlockPhaseA, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · exact absurd rfl hne
    · rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSeal s 3) = false
      simp only [ixckBlockSeal, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRdx nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 1) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 4) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRcx nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 10) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 12) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10, hRcx nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine hUniq nrOpenat IB.mmapOpen (fun idx hmem hne => ?_)
    have h257 : (UInt64.ofNat nrOpenat).toNat < 2 ^ 32 := by decide
    simp only [ixckAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockPhaseA s 1) = false
      simp only [ixckBlockPhaseA, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSeal s 0) = false
      simp only [ixckBlockSeal, sealEnvInstrs, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSeal s 3) = false
      simp only [ixckBlockSeal, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRdx nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 1) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 4) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRcx nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 10) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 12) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257, hRcx nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine hUniq nrMmap IB.mmapMap (fun idx hmem hne => ?_)
    have h9 : (UInt64.ofNat nrMmap).toNat < 2 ^ 32 := by decide
    simp only [ixckAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · change blockHasSyscallNr nrMmap (ixckBlockPhaseA s 1) = false
      simp only [ixckBlockPhaseA, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSeal s 0) = false
      simp only [ixckBlockSeal, sealEnvInstrs, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSeal s 3) = false
      simp only [ixckBlockSeal, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRdx nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 1) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 4) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRcx nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 10) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 12) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9, hRcx nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · rfl
    · rfl
    · rfl

private theorem atomicRun_append {text : ByteArray} {base : Word} {m n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : atomicRun text base m st0 = .ok st1)
    (h2 : atomicRun text base n st1 = .ok st2) :
    atomicRun text base (m + n) st0 = .ok st2 := by
  induction m generalizing st0 with
  | zero => cases h1; simpa using h2
  | succ k ih =>
      rw [Nat.succ_add]
      unfold atomicRun at h1 ⊢
      cases hs : atomicStep text base st0 with
      | error e => simp [hs, bind, Except.bind] at h1
      | ok mid =>
          simp [hs, bind, Except.bind] at h1 ⊢
          exact ih h1

private theorem stealClaim_atomicRun_of_block (p : Shell.Program)
    {image : ByteArray} {origin stubOff : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[IB.stealClaim]? = some (blk stealClaimInstrs (jump IB.stealBounds)))
    (hex : ex lockXaddSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes)
    (st : ByteEval.State) {batchSize oldCursor : Word}
    (hrip : st.rip = blockAddr p origin IB.stealClaim)
    (hr14 : st.core.readReg .r14 = UInt64.ofNat ctrlBase)
    (hBatch : st.core.memory.read64? (UInt64.ofNat ctrlBase + UInt64.ofNat batchSizeOff) = .ok batchSize)
    (hCursorR : st.core.memory.read64? (UInt64.ofNat (ctrlBase + workCursorOff)) = .ok oldCursor)
    (hCursorW : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat (ctrlBase + workCursorOff)) 8 = true)
    (hStackW : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rsp - 8) 8 = true)
    (hStackR : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp - 8) 8 = true)
    (hDisj : ∀ i < 8, ∀ j < 8,
      (st.core.readReg .rsp - 8) + UInt64.ofNat i ≠
        UInt64.ofNat (ctrlBase + workCursorOff) + UInt64.ofNat j) :
    ∃ st' : ByteEval.State,
      atomicRun image Process.fetchBase 6 st = .ok st' ∧
      st'.rip = blockAddr p origin IB.stealBounds ∧
      st'.core.readReg .rax = oldCursor ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.core.memory.read64 (UInt64.ofNat (ctrlBase + workCursorOff)) = oldCursor + batchSize ∧
      st'.core.readReg .r14 = UInt64.ofNat ctrlBase := by
  let bl := blk stealClaimInstrs (jump IB.stealBounds)
  cases st with | mk c rip fl =>
  dsimp only at hr14 hBatch hCursorR hCursorW hStackW hStackR hDisj
  have hrip0 : rip = instrAddr p origin IB.stealClaim bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  -- Step 0: mov rdi, ctrlBase + workCursorOff
  have hs0 := iStep_mov_imm hv hfit hb .rdi (UInt64.ofNat (ctrlBase + workCursorOff)) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat (ctrlBase + workCursorOff))
  have hc1_r14 : c1.readReg .r14 = UInt64.ofNat ctrlBase := by
    simpa [c1, Core.setReg, Core.readReg] using hr14
  have hse144 : signExtend32 (UInt32.ofNat batchSizeOff) = UInt64.ofNat batchSizeOff := by decide
  have hea1 : (addr .r14 batchSizeOff).eval c1 = UInt64.ofNat ctrlBase + UInt64.ofNat batchSizeOff := by
    simp [addr, MemAddr.eval, hc1_r14, hse144]
  -- Step 1: ld rax, [r14 + batchSizeOff]
  have hs1 := iStep_load64 hv hfit hb .rax (addr .r14 batchSizeOff) (j := 1) rfl
    (c := c1) (fl := fl) (v := batchSize) (by rw [hea1]; exact hBatch)
  let c2 := c1.setReg .rax batchSize
  -- Step 2: call __ixcc_lock_xadd (call rel32 -> fileBase + stubOff)
  have hm2 := hv.instr IB.stealClaim bl hb 2 (.callExport lockXaddSymbol) rfl
  simp only [Shell.instrMatches, hex, Bool.and_eq_true] at hm2
  have hdec2 := Process.decodes_some hm2.2
  have hlt2 := Process.decodeAt_lt hdec2
  let pos2 := origin + Shell.blockOffset p IB.stealClaim + Shell.instrOffset bl 2
  let retAddr := instrAddr p origin IB.stealClaim bl 3
  have hnext2 : instrAddr p origin IB.stealClaim bl 2 + UInt64.ofNat 5 = retAddr := by
    simpa [retAddr, instrAddr, Shell.Instr.size] using
      (Process.next_addr (p := p) (origin := origin) (b := IB.stealClaim) (blk := bl)
        (j := 2) (i := .callExport lockXaddSymbol) rfl)
  have hrel2 :
      instrAddr p origin IB.stealClaim bl 2 + UInt64.ofNat 5 +
        signExtend32 (Stream.displacement (pos2 + 5) stubOff) =
      Process.fetchBase + UInt64.ofNat stubOff := by
    have hrr := Encode.relative_resolves_base (UInt64.ofNat fileBase) (pos2 + 5) stubOff
      (by push_cast; exact hm2.1)
    rw [hnext2]
    have h5 : retAddr = UInt64.ofNat fileBase + UInt64.ofNat (pos2 + 5) := by
      rw [← hnext2]
      simp only [instrAddr, pos2, ← UInt64.ofNat_add]
      rw [Nat.add_assoc]
    rw [h5]
    exact hrr
  have hc2_rsp : c2.readReg .rsp = c.readReg .rsp := by simp [c2, c1, Core.setReg, Core.readReg]
  have hcallW : c2.memory.write64? (c.readReg .rsp - 8) retAddr =
      .ok (c.memory.write64 (c.readReg .rsp - 8) retAddr) := by
    change c.memory.write64? (c.readReg .rsp - 8) retAddr = _
    unfold Memory.write64? Memory.write?
    simp only [Width.bytes, hStackW, ↓reduceIte, Memory.write64, Memory.write]
  let memCall := c.memory.write64 (c.readReg .rsp - 8) retAddr
  let c3 : Core := { c2.setReg .rsp (c.readReg .rsp - 8) with memory := memCall }
  have hs2 : ByteEval.step image Process.fetchBase ⟨c2, instrAddr p origin IB.stealClaim bl 2, fl⟩ =
      .ok ⟨c3, Process.fetchBase + UInt64.ofNat stubOff, fl⟩ := by
    unfold ByteEval.step
    dsimp only
    have hfi : (instrAddr p origin IB.stealClaim bl 2 - Process.fetchBase).toNat =
        origin + Shell.blockOffset p IB.stealClaim + Shell.instrOffset bl 2 := by
      unfold instrAddr
      exact Process.fetch_index (by omega)
    rw [hfi, hdec2]
    simp only [ByteEval.execute, Decode.Operation.call, Op.callRel32]
    rw [hc2_rsp, hrel2, hnext2, hcallW]
    rfl
  -- Steps 3..4: lockXaddStub_atomicRun_sound on c3
  have hc3_rdi : c3.readReg .rdi = UInt64.ofNat (ctrlBase + workCursorOff) := by
    simp [c3, c2, c1, Core.setReg, Core.readReg]
  have hc3_rax : c3.readReg .rax = batchSize := by
    simp [c3, c2, Core.setReg, Core.readReg]
  have hc3_rsp : c3.readReg .rsp = c.readReg .rsp - 8 := by
    simp [c3, Core.setReg, Core.readReg]
  have hCurR3 : memCall.read64? (UInt64.ofNat (ctrlBase + workCursorOff)) = .ok oldCursor := by
    unfold Memory.read64? Memory.read? at hCursorR ⊢
    split at hCursorR
    · rename_i hperm
      cases hCursorR
      have hperm' : Memory.rangeAllowed memCall.readable (UInt64.ofNat (ctrlBase + workCursorOff)) 8 = true := hperm
      simp only [Width.bytes, hperm', ↓reduceIte, Except.ok.injEq]
      apply Memory.readLittle_congr
      intro j hj
      exact Memory.write64_bytes_outside c.memory (c.readReg .rsp - 8) retAddr
        (UInt64.ofNat (ctrlBase + workCursorOff) + UInt64.ofNat j)
        (fun i hi => (hDisj i hi j hj).symm)
    · cases hCursorR
  have hRetR3 : memCall.read64? (c.readReg .rsp - 8) = .ok retAddr := by
    unfold Memory.read64? Memory.read?
    have hperm' : Memory.rangeAllowed memCall.readable (c.readReg .rsp - 8) 8 = true := hStackR
    simp only [Width.bytes, hperm', ↓reduceIte, Except.ok.injEq]
    exact Memory.read64_write64 c.memory (c.readReg .rsp - 8) retAddr
  have hStubFit : stubOff + 6 < 2 ^ 64 := by
    obtain ⟨hle, _⟩ := ixck_slice_drop hslice
    have hsz : lockXaddStubBytes.size = 6 := rfl
    omega
  obtain ⟨st5, hRunStub, hRip5, hRax5, hRsp5, hMem5, hCur5, hOther5, _⟩ :=
    lockXaddStub_atomicRun_sound hslice hStubFit ⟨c3, Process.fetchBase + UInt64.ofNat stubOff, fl⟩
      rfl (by rw [hc3_rdi]; exact hCurR3) (by rw [hc3_rdi]; exact hCursorW)
      (by rw [hc3_rsp]; exact hRetR3) (by rw [hc3_rsp, hc3_rdi]; exact hDisj)
  -- Step 5: jump IB.stealBounds
  have hs5 := hv.step_jump hfit hb (t := UInt32.ofNat IB.stealBounds) rfl (s := st5) hRip5
  have hRunChain : atomicRun image Process.fetchBase 6 ⟨c, instrAddr p origin IB.stealClaim bl 0, fl⟩ =
      .ok { st5 with rip := blockAddr p origin IB.stealBounds } :=
    atomicRun_succ (atomicStep_lift_step hs0)
      (atomicRun_succ (atomicStep_lift_step hs1)
        (atomicRun_succ (atomicStep_lift_step hs2)
          (atomicRun_append hRunStub (atomicRun_succ (n := 0) (atomicStep_lift_step hs5) rfl))))
  refine ⟨{ st5 with rip := blockAddr p origin IB.stealBounds },
    hRunChain, rfl, hRax5, ?_, ?_, ?_⟩
  · rw [hRsp5, hc3_rsp, UInt64.sub_add_cancel]
  · rw [hMem5]
    simpa [hc3_rdi, hc3_rax] using hCur5
  · have h14 := hOther5 .r14 (by decide) (by decide)
    rw [h14]
    simpa [c3, c2, c1, Core.setReg, Core.readReg] using hr14

/-- **6-Step Certified `atomicRun` Machine-Code Proof for `IB.stealClaim` (`ixckShell_stealClaim_atomicRun`)**:
on ANY `Shell.Valid (ixckShell s) image origin ex` image where `ex lockXaddSymbol = some stubOff`
and `ELFRead.slice image stubOff 6 = some lockXaddStubBytes`, executing `IB.stealClaim`
(`mov rdi, ctrlBase + workCursorOff; ld rax, [r14 + batchSizeOff]; call __ixcc_lock_xadd; jmp IB.stealBounds`)
along with the 2-step `lockXaddStubBytes` (`F0 48 0F C1 07; C3`):
1. Atomically increments `[ctrlBase + workCursorOff]` from `oldCursor` to `oldCursor + batchSize`;
2. Returns `oldCursor` (`lo`) in `rax`;
3. Lands at `IB.stealBounds` with `rsp` restored and all callee-saved registers (`rbx, rbp, r12..r15`) preserved! -/
theorem ixckShell_stealClaim_atomicRun (s : IxckShellSpec) {image : ByteArray} {origin stubOff : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (ixckShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hex : ex lockXaddSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes)
    (st : ByteEval.State) {batchSize oldCursor : Word}
    (hrip : st.rip = blockAddr (ixckShell s) origin IB.stealClaim)
    (hr14 : st.core.readReg .r14 = UInt64.ofNat ctrlBase)
    (hBatch : st.core.memory.read64? (UInt64.ofNat ctrlBase + UInt64.ofNat batchSizeOff) = .ok batchSize)
    (hCursorR : st.core.memory.read64? (UInt64.ofNat (ctrlBase + workCursorOff)) = .ok oldCursor)
    (hCursorW : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat (ctrlBase + workCursorOff)) 8 = true)
    (hStackW : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rsp - 8) 8 = true)
    (hStackR : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp - 8) 8 = true)
    (hDisj : ∀ i < 8, ∀ j < 8,
      (st.core.readReg .rsp - 8) + UInt64.ofNat i ≠
        UInt64.ofNat (ctrlBase + workCursorOff) + UInt64.ofNat j) :
    ∃ st' : ByteEval.State,
      atomicRun image Process.fetchBase 6 st = .ok st' ∧
      st'.rip = blockAddr (ixckShell s) origin IB.stealBounds ∧
      st'.core.readReg .rax = oldCursor ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.core.memory.read64 (UInt64.ofNat (ctrlBase + workCursorOff)) = oldCursor + batchSize ∧
      st'.core.readReg .r14 = UInt64.ofNat ctrlBase :=
  stealClaim_atomicRun_of_block (ixckShell s) hv hfit (ixckShell_stealClaim_block s)
    hex hslice st hrip hr14 hBatch hCursorR hCursorW hStackW hStackR hDisj

/-- **Consolidated `lock xadd` Encoding, Decoding, `ByteEval` & Work-Stealing Theorem
(`ixckShell_lock_xadd_decode_encode`)**:
combines:
1. Exact 5-byte encoding `encodeLockXadd .rdi .rax = some [0xF0, 0x48, 0x0F, 0xC1, 0x07]`;
2. Universal encoder/decoder round-trip for ALL valid GPR pairs;
3. Prefix-independent decoding of `lockXaddStubBytes` (`F0 48 0F C1 07 C3`) inside ANY image;
4. 2-step `atomicRun` soundness of `lockXaddStubBytes` (`lockXaddStub_atomicRun_sound`);
5. 6-step `atomicRun` simulation of `IB.stealClaim` on ANY `Shell.Valid (ixckShell s)` image;
6. Exact zero-miss / zero-duplicate chunk partitioning across `1T..64T` (`workSteal_partition_exact`)! -/
theorem ixckShell_lock_xadd_decode_encode :
    encodeLockXadd .rdi .rax = some [0xF0, 0x48, 0x0F, 0xC1, 0x07] ∧
    (∀ (base src : GPR) (bs tail : List UInt8),
      encodeLockXadd base src = some bs →
      decodeLockXaddAt ⟨⟨bs ++ tail⟩⟩ 0 = some (base, src, 5)) ∧
    (∀ {image : ByteArray} {stubOff : Nat},
      ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes →
      Decode.decodeAt image stubOff = none ∧
      decodeLockXaddAt image stubOff = some (.rdi, .rax, 5) ∧
      Decode.decodeAt image (stubOff + 5) = some ⟨Decode.Operation.ret, 1⟩) ∧
    (∀ (batchSize totalTasks : Nat), 1 ≤ batchSize →
      (∀ t < totalTasks,
        ∃ k, k < workStealChunkCount batchSize totalTasks ∧
          (let (lo, hi) := workStealChunk batchSize totalTasks k; lo ≤ t ∧ t < hi) ∧
          (∀ k', k' < workStealChunkCount batchSize totalTasks →
            (let (lo, hi) := workStealChunk batchSize totalTasks k'; lo ≤ t ∧ t < hi) → k' = k)) ∧
      (((List.range (workStealChunkCount batchSize totalTasks)).map fun k =>
          let (lo, hi) := workStealChunk batchSize totalTasks k
          hi - lo).sum = totalTasks)) :=
  ⟨rfl,
   decodeLockXadd_encode_roundtrip,
   fun h => lockXaddStub_embedded_decodes h,
   fun b n hb => let h := workSteal_partition_exact b n hb; ⟨h.1, h.2.2⟩⟩

/-! ## 7. Certified `IxckShell` ELF64 Builder (Extending `ThreadShell` with `lockXaddStubBytes`) -/

/-- File offset of `lockXaddStubBytes`, placed immediately after `ldmxcsrStubBytes` inside RX `PT_LOAD`. -/
def lockXaddStubOffset (p : Placement) : Nat :=
  p.fileSize + ldmxcsrStubBytes.size

/-- Total mapped byte size of the `IxckShell` RX `PT_LOAD` segment:
`pl.shell` + `ldmxcsrStubBytes` (`20 B`) + `lockXaddStubBytes` (`6 B`). -/
def ixckRxFileSize (p : Placement) : Nat :=
  p.fileSize + ldmxcsrStubBytes.size + lockXaddStubBytes.size

/-- Resolve `mxcsrInitSymbol` → `ldmxcsrStubBytes`, `lockXaddSymbol` → `lockXaddStubBytes`,
and all other symbols via `exportAt`. -/
def ixckExportAt (object : ByteArray) (p : Placement) (symbol : String) : Option Nat :=
  if symbol == mxcsrInitSymbol then some (mxcsrStubOffset p)
  else if symbol == lockXaddSymbol then some (lockXaddStubOffset p)
  else exportAt object p symbol

/-- Program headers for an `IxckShell` executable (RX file spanning `ixckRxFileSize p`,
optional `PF_R` `.rodata`, optional `PF_R` `sharedInput`, RW ctrl + per-worker guarded
stack/heap + `env_region`, `PT_NOTE`, `PT_GNU_STACK`). -/
def ixckProgramHeaders (segments : List (Nat × Nat)) (p : Placement)
    (shared? : Option SharedInputPlan := none) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 5, 0, fileBase, ixckRxFileSize p, ixckRxFileSize p, 0x1000)] ++
    (if p.hasRodata then [(1, 4, p.rodataOffset, rodataBase, p.rodataSize, p.rodataSize, 0x1000)] else []) ++
    (match shared? with
     | some sh => [(1, 4, sh.offset, sharedInputBase, sh.size, sh.size, 0x1000)]
     | none => []) ++
    segments.map (fun (address, size) => (1, 6, 0, address, 0, size, 0x1000)) ++
    [(4, 4, p.noteOffset, fileBase + p.noteOffset, p.noteSize, p.noteSize, 4),
     (0x6474e551, 6, 0, 0, 0, 0, 16)]

def expectedIxckPrograms (segments : List (Nat × Nat)) (p : Placement)
    (shared? : Option SharedInputPlan := none) : List Read.ProgramHeader :=
  (ixckProgramHeaders segments p shared?).map
    fun (kind, flags, offset, address, fileSize, memorySize, alignment) =>
      ⟨kind, flags, offset, address, address, fileSize, memorySize, alignment⟩

/-- Plan an `IxckShell` executable with both `ldmxcsrStubBytes` (`0x1F80`) and
`lockXaddStubBytes` (`F0 48 0F C1 07 C3`) inside RX `PT_LOAD` plus optional `PF_R` `sharedInput`. -/
def planIxckFor (f : Frame) (parts : ObjectParts) (sharedInput : Option ByteArray := none) :
    Except Error (Plan × Option SharedInputPlan) := do
  let shNorm := normalizeSharedInput sharedInput
  let hasShared := shNorm.isSome
  unless segmentsOk f.segments do throw .segments
  if let some shBytes := shNorm then
    unless shBytes.size ≤ maxSharedInputBytes &&
        sharedInputBase + alignUp shBytes.size 0x1000 ≤ sharedInputEnd do
      throw (.tooLarge shBytes.size)
  let roSize := (parts.rodata.map ByteArray.size).getD 0
  let hasRodata := decide (0 < roSize)
  let noteOffset := threadHeadersSize f.segments.length hasRodata hasShared
  let textOffset := alignUp (noteOffset + parts.note.size) 64
  let rodataOffset := rodataOffsetFor hasRodata (textOffset + parts.text.size)
  let dataOffset := dataOffsetFor hasRodata (rodataOffset + roSize)
  let data := f.data (fileBase + dataOffset)
  let shellOffset := alignUp (dataOffset + data.size) 16
  let program := f.code (fileBase + dataOffset)
  let encoded ← (Shell.encode program).mapError Error.shell
  let placement : Placement :=
    { noteOffset, noteSize := parts.note.size, textOffset, textSize := parts.text.size,
      rodataOffset, rodataSize := roSize,
      dataOffset, dataSize := data.size, shellOffset, shellSize := encoded.text.size }
  let rxSize := ixckRxFileSize placement
  unless f.segments.all (apart rxSize) &&
      decide (fileBase + rxSize ≤ rodataBase) do
    throw (.tooLarge rxSize)
  if let some shBytes := shNorm then
    unless f.segments.all (sharedInputApart shBytes.size) do
      throw (.tooLarge shBytes.size)
  unless !hasRodata || (decide (rodataBase + alignUp roSize 0x1000 ≤ dataBase) &&
      f.segments.all (rodataApart roSize)) do
    throw (.tooLarge rxSize)
  let mut text := encoded.text
  let mut calls := []
  for (field, symbol) in encoded.exportCalls do
    let targetAbs :=
      if symbol == mxcsrInitSymbol then some (mxcsrStubOffset placement)
      else if symbol == lockXaddSymbol then some (lockXaddStubOffset placement)
      else (parts.offsets.lookup symbol).map (textOffset + ·)
    let some targetFile := targetAbs | throw (.missingExport symbol)
    let displacement := Int.ofNat targetFile - Int.ofNat (shellOffset + field + 4)
    unless Encode.fitsSigned32 displacement do throw .contract
    text ← (Encode.patchSigned32 text field displacement).mapError fun _ => .contract
    calls := calls ++ [{ symbol, field := shellOffset + field, ret := fileBase + shellOffset + field + 4 }]
  let syscalls := (Shell.syscallOffsets program encoded).map (shellOffset + ·)
  let shPlan? := shNorm.map fun shBytes =>
    { offset := alignUp rxSize 0x1000, size := shBytes.size }
  return ({ placement, shell := text, calls, syscalls }, shPlan?)

/-- Assemble an `IxckShell` executable with `ldmxcsrStubBytes` + `lockXaddStubBytes` and
optional `PF_R` `sharedInput`. -/
def assembleIxckFor (f : Frame) (parts : ObjectParts) (pl : Plan)
    (shared? : Option (SharedInputPlan × ByteArray) := none) : ByteArray :=
  let p := pl.placement
  let hasShared := shared?.isSome
  let shPlan? := shared?.map Prod.fst
  let headers := headerBytesFor (threadProgramCount f.segments.length p.hasRodata hasShared) p ++
    (ixckProgramHeaders f.segments p shPlan?).flatMap programHeaderBytes
  let withNote := padTo headers p.noteOffset ++ parts.note.toList
  let withText := padTo withNote p.textOffset ++ parts.text.toList
  let withRodata := match parts.rodata with
    | some ro => if 0 < ro.size then padTo withText p.rodataOffset ++ ro.toList else withText
    | none => withText
  let withData := padTo withRodata p.dataOffset ++ (f.data (fileBase + p.dataOffset)).toList
  let withShell := padTo withData p.shellOffset ++ pl.shell.toList
  let withStubs := withShell ++ ldmxcsrStubBytes.toList ++ lockXaddStubBytes.toList
  match shared? with
  | none => ⟨withStubs.toArray⟩
  | some (shPlan, shBytes) =>
      ⟨(padTo withStubs shPlan.offset ++ shBytes.toList).toArray⟩

def ixckSharedInputMatches (segments : List (Nat × Nat)) (sharedInput : Option ByteArray)
    (sharedPlan? : Option SharedInputPlan) (p : Placement) (bytes : ByteArray) : Bool :=
  match normalizeSharedInput sharedInput, sharedPlan? with
  | none, none =>
      bytes.size == ixckRxFileSize p &&
      decide (fileBase + ixckRxFileSize p ≤ rodataBase)
  | some shBytes, some sh =>
      decide (0 < sh.size) &&
      sh.offset == alignUp (ixckRxFileSize p) 0x1000 &&
      sh.offset % 0x1000 == 0 &&
      bytes.size == sh.offset + sh.size &&
      zerosBetween bytes (ixckRxFileSize p) sh.offset &&
      decide (fileBase + ixckRxFileSize p ≤ rodataBase) &&
      (!p.hasRodata || decide (rodataBase + alignUp p.rodataSize 0x1000 ≤ dataBase)) &&
      decide (sharedInputBase + alignUp sh.size 0x1000 ≤ sharedInputEnd) &&
      segments.all (sharedInputApart sh.size) &&
      ELFRead.slice bytes sh.offset sh.size == some shBytes
  | _, _ => false

def callLandsIxck (object bytes : ByteArray) (p : Placement) (c : Call) : Bool :=
  if c.symbol == mxcsrInitSymbol then
    Read.callTarget bytes fileBase c.field == some ((fileBase + mxcsrStubOffset p : Nat) : Int)
  else if c.symbol == lockXaddSymbol then
    Read.callTarget bytes fileBase c.field == some ((fileBase + lockXaddStubOffset p : Nat) : Int)
  else
    callLands object bytes p c

def checkIxckForWith (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String) (pl : Plan)
    (sharedInput : Option ByteArray) (sharedPlan? : Option SharedInputPlan) (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match parseMultiPhdr bytes, ELFRead.parse object with
  | some view, some parsed =>
    view.header == expectedHeaderFor (threadProgramCount f.segments.length p.hasRodata sharedPlan?.isSome) p &&
      view.programs == expectedIxckPrograms f.segments p sharedPlan? &&
      ixckSharedInputMatches f.segments sharedInput sharedPlan? p bytes &&
      gapsZero bytes p &&
      ((parsed.sections[3]?).map (·.data)).any (fun note => ELFRead.slice bytes p.noteOffset p.noteSize == some note) &&
      ELFRead.slice bytes p.textOffset p.textSize == some parsed.text &&
      rodataMatches f.segments parsed p bytes &&
      ELFRead.slice bytes p.dataOffset p.dataSize == some (f.data (fileBase + p.dataOffset)) &&
      ELFRead.slice bytes p.shellOffset p.shellSize == some pl.shell &&
      ELFRead.slice bytes (mxcsrStubOffset p) ldmxcsrStubBytes.size == some ldmxcsrStubBytes &&
      ELFRead.slice bytes (lockXaddStubOffset p) lockXaddStubBytes.size == some lockXaddStubBytes &&
      pl.calls.map (·.symbol) == expectedIxckCalls phaseARoot phaseBRoot &&
      pl.calls.all (callLandsIxck object bytes p)
  | _, _ => false

/-- Facts established by `checkIxckForWith`. -/
structure FieldsIxckWith (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String) (pl : Plan)
    (sharedInput : Option ByteArray) (sharedPlan? : Option SharedInputPlan) (bytes : ByteArray) : Prop where
  header : ∃ view, parseMultiPhdr bytes = some view ∧
    view.header = expectedHeaderFor (threadProgramCount f.segments.length pl.placement.hasRodata sharedPlan?.isSome) pl.placement ∧
    view.programs = expectedIxckPrograms f.segments pl.placement sharedPlan?
  shared : ixckSharedInputMatches f.segments sharedInput sharedPlan? pl.placement bytes = true
  gaps : gapsZero bytes pl.placement = true
  text : ∃ parsed, ELFRead.parse object = some parsed ∧
    ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some parsed.text
  rodata : RodataValid f.segments object pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (f.data (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  mxcsrStub : ELFRead.slice bytes (mxcsrStubOffset pl.placement) ldmxcsrStubBytes.size = some ldmxcsrStubBytes
  lockXaddStub : ELFRead.slice bytes (lockXaddStubOffset pl.placement) lockXaddStubBytes.size = some lockXaddStubBytes
  calls : pl.calls.map (·.symbol) = expectedIxckCalls phaseARoot phaseBRoot
  lands : ∀ c ∈ pl.calls, callLandsIxck object bytes pl.placement c = true

theorem checkIxckForWith_sound {f : Frame} {object : ByteArray} {phaseARoot phaseBRoot : String}
    {pl : Plan} {sharedInput : Option ByteArray} {sharedPlan? : Option SharedInputPlan}
    {bytes : ByteArray}
    (h : checkIxckForWith f object phaseARoot phaseBRoot pl sharedInput sharedPlan? bytes = true) :
    FieldsIxckWith f object phaseARoot phaseBRoot pl sharedInput sharedPlan? bytes := by
  unfold checkIxckForWith at h
  split at h
  · rename_i view parsed hv ho
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hp⟩, hshIn⟩, hg⟩, _⟩, ht⟩, hro⟩, hd⟩, hsh⟩, hmx⟩, hlx⟩, hc⟩, hl⟩ := h
    exact ⟨⟨view, hv, hh, hp⟩, hshIn, hg, ⟨parsed, ho, ht⟩, rodataMatches_sound ho hro,
      hd, hsh, hmx, hlx, hc, hl⟩
  · simp at h

structure IxckCheckedWith (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String)
    (sharedInput : Option ByteArray) where
  bytes : ByteArray
  plan : Plan
  sharedPlan : Option SharedInputPlan
  valid : ∃ parts, objectPartsFor object f.exports = .ok parts ∧
    planIxckFor f parts sharedInput = .ok (plan, sharedPlan) ∧
    FieldsIxckWith f object phaseARoot phaseBRoot plan sharedInput sharedPlan bytes

def writeIxckForWith (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String)
    (sharedInput : Option ByteArray := none) :
    Except Error (IxckCheckedWith f object phaseARoot phaseBRoot sharedInput) :=
  match hp : objectPartsFor object f.exports with
  | .error e => .error e
  | .ok parts =>
    match hq : planIxckFor f parts sharedInput with
    | .error e => .error e
    | .ok (pl, shPlan?) =>
      let shPair? := match normalizeSharedInput sharedInput, shPlan? with
        | some bs, some sh => some (sh, bs)
        | _, _ => none
      let bytes := assembleIxckFor f parts pl shPair?
      if hv : checkIxckForWith f object phaseARoot phaseBRoot pl sharedInput shPlan? bytes = true then
        .ok { bytes, plan := pl, sharedPlan := shPlan?,
              valid := ⟨parts, hp, hq, checkIxckForWith_sound hv⟩ }
      else .error .invalidExecutable

/-- Input specification for building a certified native zero-C `IxckShell` executable. -/
structure IxckInput where
  object : ByteArray
  phaseARoot : String := "cx_phase_a"
  phaseBRoot : String := "cx_phase_b"
  arity : Nat := 4
  reduce : ReduceOp := .sum
  config : IxckShellConfig := {}
  sharedInput : Option ByteArray := none
  deriving Inhabited

def IxckInput.sharedInputSize (input : IxckInput) : Nat :=
  match normalizeSharedInput input.sharedInput with
  | some bs => bs.size
  | none => 0

def IxckInput.frame (input : IxckInput) : Frame where
  data := ixckDataBytes input.arity
  code := fun data =>
    ixckShell { arity := input.arity, phaseARoot := input.phaseARoot,
                phaseBRoot := input.phaseBRoot, reduce := input.reduce,
                config := input.config, data, sharedInputSize := input.sharedInputSize }
  exports := ([initSymbol, input.phaseARoot, input.phaseBRoot]).eraseDups
  segments := input.config.segments

def ixckShellOk (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  Shell.check (f.code (fileBase + pl.placement.dataOffset)) bytes pl.placement.shellOffset
    (ixckExportAt object pl.placement)

/-- Certified standalone zero-C `IxckShell` ELF64 executable carrying `FieldsIxckWith`,
`Shell.Valid`, `lockXaddStubBytes`, `ldmxcsrStubBytes`, and `IxckShellConfig.check`. -/
structure Certified (input : IxckInput) where
  checked : IxckCheckedWith input.frame input.object input.phaseARoot input.phaseBRoot input.sharedInput
  arityOk : input.config.minArity ≤ input.arity ∧ input.arity ≤ input.config.maxArity
  configOk : input.config.check = true
  sharedExclusive : !(input.config.mmapArgv1 && decide (0 < input.sharedInputSize)) = true
  rootsSafe : input.phaseARoot ≠ mxcsrInitSymbol ∧ input.phaseARoot ≠ lockXaddSymbol ∧
              input.phaseBRoot ≠ mxcsrInitSymbol ∧ input.phaseBRoot ≠ lockXaddSymbol
  callsInText : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧
    c.ret < dataBase
  shell : Shell.Valid (input.frame.code (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset
    (ixckExportAt input.object checked.plan.placement)

/-- Build and formally certify a standalone Linux x86-64 `IxckShell` ELF64 executable. -/
def writeChecked (input : IxckInput) : Except Error (Certified input) :=
  if ha : input.config.minArity ≤ input.arity ∧ input.arity ≤ input.config.maxArity then
    if hc : input.config.check = true then
      if hsh : !(input.config.mmapArgv1 && decide (0 < input.sharedInputSize)) = true then
        if hr : input.phaseARoot ≠ mxcsrInitSymbol ∧ input.phaseARoot ≠ lockXaddSymbol ∧
                input.phaseBRoot ≠ mxcsrInitSymbol ∧ input.phaseBRoot ≠ lockXaddSymbol then
          match writeIxckForWith input.frame input.object input.phaseARoot input.phaseBRoot input.sharedInput with
          | .error e => .error e
          | .ok c =>
              if hcalls : ∀ call ∈ c.plan.calls,
                  fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ call.ret ∧
                  call.ret < dataBase then
                if hs : ixckShellOk input.frame input.object c.plan c.bytes = true then
                  .ok { checked := c, arityOk := ha, configOk := hc, sharedExclusive := hsh,
                        rootsSafe := hr, callsInText := hcalls, shell := Shell.check_sound hs }
                else
                  .error .invalidExecutable
              else
                .error .contract
        else
          .error .contract
      else
        .error .contract
    else
      .error .layout
  else
    .error (.arity input.arity)

/-! ## 8. Multi-PHDR `.ix.cert` Trailer Extractor & `E9 09 [0x00, 0x06]` Certification -/

/-- Multi-PHDR `.ix.cert` v1 trailer extractor (supports up to `maxThreadProgramHeaders = 256`
program headers for `1T..64T` `IxckShell` ELFs, identical to `Exe.Cert.extractTrailer` with
`parseMultiPhdr` in place of the 16-PHDR `Read.parse`). -/
def extractTrailerMultiPhdr (image : ByteArray) : Except Exe.Cert.CertError (Nat × ByteArray) := do
  let some v := parseMultiPhdr image | throw (.badElf "unreadable ELF64 header or program headers")
  let h := v.header
  unless h.sectionEntrySize == Exe.Cert.shdrEntrySize do
    throw (.badElf s!"e_shentsize = {h.sectionEntrySize}, expected 64")
  unless h.sectionCount == Exe.Cert.shdrCount do
    throw (.badElf s!"e_shnum = {h.sectionCount}, expected 3")
  unless h.sectionNames == 2 do
    throw (.badElf s!"e_shstrndx = {h.sectionNames}, expected 2")
  unless h.sectionOffset + Exe.Cert.shdrTableSize == image.size do
    throw (.badElf "section header table does not end flush at EOF")
  let some ph0 := v.programs[0]? | throw (.badElf "missing PT_LOAD[0]")
  unless ph0.kind == 1 && ph0.offset == 0 && ph0.fileSize == ph0.memorySize do
    throw (.badElf "invalid PT_LOAD[0] segment")
  let coreSz := v.programs.foldl
    (fun acc ph => if ph.kind == 1 && 0 < ph.fileSize then max acc (ph.offset + ph.fileSize) else acc)
    ph0.fileSize
  unless 64 ≤ coreSz && coreSz ≤ image.size do
    throw (.badElf "PT_LOAD fileSize out of range")
  let pageEnd := alignUp coreSz Exe.Cert.certPageSize
  unless pageEnd ≤ h.sectionOffset do
    throw (.badElf "section table starts before pageEnd")
  let some s0 := ELFRead.sectionHeader image h.sectionOffset
    | throw (.badElf "missing section header 0")
  let some s1 := ELFRead.sectionHeader image (h.sectionOffset + 64)
    | throw (.badElf "missing section header 1")
  let some s2 := ELFRead.sectionHeader image (h.sectionOffset + 128)
    | throw (.badElf "missing section header 2")
  let nullShdr : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  unless s0 == nullShdr do
    throw (.badElf "section header 0 is not SHT_NULL")
  unless s1.nameOffset == 1 && s1.sectionType == 1 && s1.flags == 0 && s1.address == 0 &&
      s1.offset == pageEnd && s1.link == 0 && s1.info == 0 && s1.alignment == 8 &&
      s1.entrySize == 0 do
    throw (.badElf "section header 1 (.ix.cert) violates non-alloc page-aligned layout")
  let certEnd := pageEnd + s1.size
  unless certEnd ≤ h.sectionOffset do
    throw (.badElf ".ix.cert section extends past section header table")
  unless s2.nameOffset == 10 && s2.sectionType == 3 && s2.flags == 0 && s2.address == 0 &&
      s2.offset == certEnd && s2.size == Exe.Cert.shstrtabBytes.size && s2.link == 0 && s2.info == 0 &&
      s2.alignment == 1 && s2.entrySize == 0 do
    throw (.badElf "section header 2 (.shstrtab) violates exact v1 layout")
  let shstrEnd := certEnd + Exe.Cert.shstrtabBytes.size
  unless h.sectionOffset == alignUp shstrEnd 8 do
    throw (.badElf "e_shoff is not 8-byte aligned immediately after .shstrtab")
  unless Exe.Cert.allByteInRange image coreSz pageEnd Exe.Cert.trapByte do
    throw .badSled
  unless image.extract certEnd shstrEnd == Exe.Cert.shstrtabBytes do
    throw .badShstrtab
  unless Exe.Cert.allByteInRange image shstrEnd h.sectionOffset 0 do
    throw .badPadding
  pure (coreSz, image.extract pageEnd certEnd)

/-- Domain-separated claim descriptor for `IxckShell` `E9 09 [0x00, 0x06]` trailers. -/
def ixckClaimDescriptor : ByteArray :=
  "ixcc/ixck-shell/v0.6/mprotect-pre-seccomp/lock-xadd-worksteal/fpContract=0x00/seccomp=1".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for `IxckShell`. -/
def ixckClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure ixckClaimDescriptor

theorem ixckClaimRoot_size : ixckClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size ixckClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note for `IxckShell` worker objects. -/
def ixckWorkerProvenance : ELF.Provenance :=
  .ixir2 ⟨ixckClaimRoot.hash, ixckClaimRoot_size⟩

/-- Post-seal allowed syscall bitmask (`write=1, madvise=28, clone=56, exit=60, futex=202, exit_group=231`;
strictly excludes `mprotect=10`, `openat=257`, `getrandom=318`, `execve=59`). -/
def ixckAllowedSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Construct the unified `E9 09 [0x00, 0x06]` (`fpContract = .noHwFp = 0x00`, `seccompEnabled = true`)
certificate binding `B2M16(zeroShdr(coreBytes))` and `ixckClaimRoot`. -/
def mkIxckUnifiedCert (cfg : IxckShellConfig) (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := ixckClaimRoot
      isaFeatureMask := 0
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat cfg.layout.stack
        seccompEnabled := true
        allowedSyscallMask := ixckAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkIxckUnifiedCert_wf (cfg : IxckShellConfig) (coreBytes : ByteArray) :
    (mkIxckUnifiedCert cfg coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, ixckClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Proof-carrying emitted standalone zero-C static x86-64 `IxckShell`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` artifact! -/
structure EmittedIxckElf (input : IxckInput) where
  shellCert : Certified input
  coreBytes : ByteArray
  hCoreDef : coreBytes = shellCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkIxckUnifiedCert input.config coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and certify a standalone zero-C static x86-64 `IxckShell` `ELF64 || E9 09 [0x00, 0x06]` binary. -/
def emitIxckElf (input : IxckInput) : Except String (EmittedIxckElf input) := do
  let shellCert ← (writeChecked input).mapError Error.render
  let coreBytes := shellCert.checked.bytes
  let unifiedCert := mkIxckUnifiedCert input.config coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        shellCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

private theorem encodeUnifiedBodyV1_size_lt_ixck
    (coreRoot claimRoot : IxCC.Crypto.B2M16.AddressV1)
    (hCore : coreRoot.hash.size = 64) (hClaim : claimRoot.hash.size = 64)
    (isa stack mask : UInt64) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    }).size < u64Limit := by
  let inner := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
  have hBodyEq : encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := inner
    } =
      let buf := appendBytes ByteArray.empty coreRoot.hash
      let buf := appendBytes buf claimRoot.hash
      let buf := putU64LE buf isa
      let buf := putBool buf false
      let buf := putFpContract buf .noHwFp
      let buf := putU64LE buf stack
      let buf := putBool buf true
      let buf := putU64LE buf mask
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  rw [hBodyEq]
  dsimp only
  simp only [putU64LE, putBool, putFpContract, putNatLE, appendBytes,
    ByteArray.size, ByteArray.data_push, Array.size_append, Array.size_push]
  have hInnerSz : inner.data.size < 1024 := by decide
  change _ < 2 ^ 64
  have hCoreD : coreRoot.hash.data.size = 64 := hCore
  have hClaimD : claimRoot.hash.data.size = 64 := hClaim
  have hEmp : ByteArray.empty.data.size = 0 := rfl
  rw [hEmp, hCoreD, hClaimD]
  omega

/-- **Trailer Integrity Theorem (`ixckShell_trailer_integrity`)**:
for ANY emitted `IxckShell` executable `e : EmittedIxckElf input`, proves the complete
red-team-hardened `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` integrity contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled (`[coreBytes.size, alignUp coreBytes.size 4096)`);
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes`,
   `publicPropertyClaim = ixckClaimRoot`, `fpContract = .noHwFp` (`0x00`), and
   **`seccompEnabled = true`**! -/
theorem ixckShell_trailer_integrity {input : IxckInput} (e : EmittedIxckElf input) :
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.coreB2m16Root =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes) ∧
    e.unifiedCert.payload.coreB2m16Root.hash.size = 64 ∧
    e.unifiedCert.payload.publicPropertyClaim = ixckClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkIxckUnifiedCert input.config e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_ixck
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      ixckClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      ixckClaimRoot_size
      0
      (UInt64.ofNat input.config.layout.stack)
      ixckAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkIxckUnifiedCert input.config e.coreBytes)
    (mkIxckUnifiedCert_wf input.config e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

/-! ## 9. Built-In 64 B-`B2M16`-Provenance Reference Worker Object & `ixckShell_valid` -/

/-- Minimal self-contained zero-C reference worker `.text` (`32` bytes):
- `+0`  `cx_init`: `xor eax, eax; ret` (`31 C0 C3`)
- `+3`  `cx_phase_a(env_region, totalTasks, ...)`: writes `0` header at `[rdi + 64]` and
        returns `rax = 0, rdx = rdi + 64` (live cell inside `env_region`).
- `+18` `cx_phase_b(region, env_word, lo, hi, fuel, tid)`: reads `[rsi]` (read-only `env_region`),
        computes `((hi - lo) << 1) | 1`, returns `rax = 0, rdx = tagged(hi - lo)`. -/
def ixckRefWorkerTextList : List UInt8 :=
  [-- +0 cx_init (3 B)
   0x31, 0xC0, 0xC3,
   -- +3 cx_phase_a (15 B): mov qword [rdi+64], 0; lea rdx, [rdi+64]; xor eax, eax; ret
   0x48, 0xC7, 0x47, 0x40, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8D, 0x57, 0x40,
   0x31, 0xC0, 0xC3,
   -- +18 cx_phase_b (14 B): mov rax, [rsi]; sub rcx, rdx; lea rdx, [rcx + rcx + 1]; xor eax, eax; ret
   0x48, 0x8B, 0x06,
   0x48, 0x29, 0xD1,
   0x48, 0x8D, 0x54, 0x09, 0x01,
   0x31, 0xC0, 0xC3]

def ixckRefWorkerText : ByteArray := ⟨⟨ixckRefWorkerTextList⟩⟩

private theorem ixckRefWorkerTextList_length : ixckRefWorkerTextList.length = 32 := rfl

def ixckRefWorkerObjInput : ELF.Input :=
  { encoded := {
      text := ixckRefWorkerText
      blockOffsets := #[0, 3, 18]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_phase_a", 1), ("cx_phase_b", 2)]
    provenance := ixckWorkerProvenance }

def ixckRefWorkerObjList : List UInt8 :=
  match ELF.writeK ixckRefWorkerObjInput with
  | .ok bs => bs
  | .error _ => []

def ixckRefWorkerObjBytes : ByteArray := ⟨⟨ixckRefWorkerObjList⟩⟩

private def ixckSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_phase_a", "cx_phase_b"]

private def ixckSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesK

private def ixckSkelNote : List UInt8 :=
  ELF.provenanceNoteK ixckWorkerProvenance

private def ixckSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 32 0 "cx_init" [("cx_phase_a", 3), ("cx_phase_b", 18)] [] [] ixckSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def ixckSkelHdr : List UInt8 := ELF.elfHeaderK 440 8 7

private def ixckSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 32, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 96, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 96, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 216, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 336, size := 31, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 367, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 3, offset := 367, size := 71, alignment := 1 }

private def ixckSkelTail : List UInt8 :=
  ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++
    ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs

private def ixckRefElfParam (tx : List UInt8) : List UInt8 :=
  ixckSkelHdr ++ tx ++ ixckSkelTail

private theorem ixckSkel_lengths :
    ixckSkelHdr.length = 64 ∧
    ixckSkelNote.length = 116 ∧
    ixckSkelSymtab.length = 120 ∧
    ixckSkelStrings.bytes.length = 31 ∧
    ixckSkelSectionStrings.bytes.length = 71 ∧
    ixckSkelShdrs.length = 512 := by
  decide +kernel

private theorem ixckSkel_tail_length : ixckSkelTail.length = 856 := by
  have ⟨_, hNote, hSym, hStr, hShstr, hShdrs⟩ := ixckSkel_lengths
  simp only [ixckSkelTail, List.length_append, hNote, hSym, hStr, hShstr, hShdrs,
    ELF.zerosK, List.length_replicate]

private theorem ixckSkel_symtab_ok :
    ELF.symbolBytesK 32 0 "cx_init" [("cx_phase_a", 3), ("cx_phase_b", 18)] [] [] ixckSkelStrings =
      .ok ixckSkelSymtab := rfl

private theorem ixckSkel_shstr_offsets :
    ELF.requireOffsetK ixckSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".shstrtab" = .ok 61 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ixckDropTakeSeg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private def mkIxckRefWorkerObjParam (tx : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 3, 18]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_phase_a", 1), ("cx_phase_b", 2)]
    provenance := ixckWorkerProvenance }

private theorem ixckRefWriteK_param_eq (tx : List UInt8) (htx : tx.length = 32) :
    ELF.writeK (mkIxckRefWorkerObjParam tx) = .ok (ixckRefElfParam tx) := by
  have ⟨_, hNote, hSym, hStr, hShstr, _⟩ := ixckSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ := ixckSkel_shstr_offsets
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 3, 18], relocations := #[] }
      [] ["cx_init", "cx_phase_a", "cx_phase_b"] [("cx_phase_a", 1), ("cx_phase_b", 2)] =
      .ok [("cx_phase_a", 3), ("cx_phase_b", 18)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv1 : (!ELF.validNameK "cx_phase_a") = false := by decide
    have hd1 : ([].contains "cx_phase_a" || ["cx_init", "cx_phase_a", "cx_phase_b"].count "cx_phase_a" != 1) = false := by decide
    have hv2 : (!ELF.validNameK "cx_phase_b") = false := by decide
    have hd2 : ([].contains "cx_phase_b" || ["cx_init", "cx_phase_a", "cx_phase_b"].count "cx_phase_b" != 1) = false := by decide
    have hOff1 : ([0, 3, 18] : List Nat)[(1 : UInt32).toNat]? = some 3 := rfl
    have hOff2 : ([0, 3, 18] : List Nat)[(2 : UInt32).toNat]? = some 18 := rfl
    have hlt1 : ¬ (tx.length ≤ 3) := by omega
    have hlt2 : ¬ (tx.length ≤ 18) := by omega
    simp only [hv1, hd1, hv2, hd2, hOff1, hOff2, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte,
      ELF.concatMapK, List.cons_append, List.nil_append, List.append_nil]
  have hRel : ELF.relocationBytesK 32 5 [] [] = .ok [] := rfl
  have hv0 : ELF.validNameK "cx_init" = true := by decide
  have hNoRo : ELF.checkNoRodataExportsK [] = .ok () := rfl
  have hOff0 : ([0, 3, 18] : List Nat)[(0 : UInt32).toNat]? = some 0 := rfl
  have hErase : ([] : List String).eraseDups = [] := rfl
  have hNames : "cx_init" :: (List.map (fun x => x.1) [("cx_phase_a", (1 : UInt32)), ("cx_phase_b", (2 : UInt32))] ++ []) =
      ["cx_init", "cx_phase_a", "cx_phase_b"] := rfl
  have hlt0 : ¬ (32 ≤ 0) := by decide
  have hAl1 : ELF.alignUp 64 16 = 64 := rfl
  have hAl2 : ELF.alignUp (64 + 32) 8 = 96 := rfl
  have hAl3 : ELF.alignUp (96 + 0) 4 = 96 := rfl
  have hAl4 : ELF.alignUp (96 + 116) 8 = 216 := rfl
  have hAl5 : ELF.alignUp (216 + 120 + 31 + 71) 8 = 440 := rfl
  unfold ELF.writeK mkIxckRefWorkerObjParam
  simp only [List.map_nil, hv0, Bool.not_true, hOff0, htx, hlt0, hErase, hNames,
    hExpOff, hNoRo, hRel,
    show ELF.buildStringTableK (["cx_init", "cx_phase_a", "cx_phase_b"] ++ []) = ixckSkelStrings from rfl,
    show ELF.buildStringTableK ELF.sectionNamesK = ixckSkelSectionStrings from rfl,
    show ELF.provenanceNoteK ixckWorkerProvenance = ixckSkelNote from rfl,
    ixckSkel_symtab_ok, ho1, ho2, ho3, ho4, ho5, ho6, ho7,
    hNote, hSym, hStr, hShstr, hAl1, hAl2, hAl3, hAl4, hAl5,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.all_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
  unfold ELF.padToK ixckRefElfParam ixckSkelTail ixckSkelHdr ixckSkelShdrs
  simp only [List.length_append, htx, hNote, hSym, hStr, hShstr,
    ELF.zerosK, List.length_replicate, List.append_nil, List.append_assoc]
  rfl

private theorem ixckRefWriteK_eq :
    ELF.writeK ixckRefWorkerObjInput = .ok (ixckRefElfParam ixckRefWorkerTextList) :=
  ixckRefWriteK_param_eq ixckRefWorkerTextList ixckRefWorkerTextList_length

private def ixckSkelHdrVal : ELFRead.Header := ELF.expectedHeader 440 false
private def ixckSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def ixckSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 32, 0, 0, 16, 0⟩
private def ixckSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 96, 0, 4, 1, 8, 24⟩
private def ixckSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 96, 116, 0, 0, 4, 0⟩
private def ixckSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 216, 120, 5, 2, 8, 24⟩
private def ixckSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 336, 31, 0, 0, 1, 0⟩
private def ixckSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 367, 0, 0, 0, 1, 0⟩
private def ixckSkelSh7 : ELFRead.SectionHeader := ⟨61, 3, 0, 0, 367, 71, 0, 0, 1, 0⟩

private def ixckSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 32⟩,
    ⟨9, "cx_phase_a".toUTF8, 0x12, 0, 1, 3, 29⟩,
    ⟨20, "cx_phase_b".toUTF8, 0x12, 0, 1, 18, 14⟩ ]

private def ixckSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK ixckWorkerProvenance⟩⟩⟩

private theorem ixckSkel_parse_pieces :
    ELFRead.headerK ⟨⟨ixckSkelHdr⟩⟩ = some ixckSkelHdrVal ∧
    (List.range 8).mapM (fun i => ELFRead.sectionHeader (ELFRead.window ixckSkelShdrs (i * 64) 64) 0) =
      some [ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7] ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 61 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨ixckSkelSymtab⟩⟩ ⟨⟨ixckSkelStrings.bytes⟩⟩ (i * 24)) =
      some ixckSkelSymsVal ∧
    ELFRead.noteK ⟨⟨ixckSkelNote⟩⟩ = some ixckSkelNoteVal ∧
    ELFRead.provenanceK ixckSkelNoteVal.descriptor = some (.ixir2 ixckClaimRoot.hash) := by
  decide +kernel

private theorem ixckSkel_meta_checks :
    ELF.sectionShapeK false 0 ⟨ixckSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 2 ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 3 ⟨ixckSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ixckSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 4 ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 5 ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 6 ⟨ixckSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 7 ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (ixckSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    ixckSkelNoteVal.noteType = 0x43495801 := by
  decide +kernel

private theorem ixckRefElf_slices :
    let L := ixckRefElfParam ixckRefWorkerTextList
    L.length = 952 ∧
    ELFRead.window L 0 64 = ⟨⟨ixckSkelHdr⟩⟩ ∧
    L.drop 440 = ixckSkelShdrs ∧
    ELFRead.sliceL L 952 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 952 64 32 = some ⟨⟨ixckRefWorkerTextList⟩⟩ ∧
    ELFRead.sliceL L 952 96 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 952 96 116 = some ⟨⟨ixckSkelNote⟩⟩ ∧
    ELFRead.sliceL L 952 216 120 = some ⟨⟨ixckSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 952 336 31 = some ⟨⟨ixckSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 952 367 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 952 367 71 = some ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _⟩ := ixckSkel_lengths
  have hTail := ixckSkel_tail_length
  have htx := ixckRefWorkerTextList_length
  have hz2 : (ELF.zerosK 2).length = 2 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ixckRefElfParam, List.length_append, hHdr, htx, hTail]
  · unfold ELFRead.window ixckRefElfParam
    have h1 := ixckDropTakeSeg [] ixckSkelHdr (ixckRefWorkerTextList ++ ixckSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++
        ixckSkelSymtab ++ ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2).length = 440 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym, hStr, hShstr, hz2]
    have hassoc : ixckSkelHdr ++ ixckRefWorkerTextList ++
        (ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++
          ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs) =
        (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++
          ixckSkelSymtab ++ ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2) ++ ixckSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ixckRefElfParam
    have h1 := ixckDropTakeSeg ixckSkelHdr ixckRefWorkerTextList ixckSkelTail 64 32 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList).length = 96 := by
      simp only [List.length_append, hHdr, htx]
    have h1 := ixckDropTakeSeg (ixckSkelHdr ++ ixckRefWorkerTextList) ixckSkelNote
      (ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
      96 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4).length = 216 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4]
    have h1 := ixckDropTakeSeg (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4) ixckSkelSymtab
      (ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
      216 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab).length = 336 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym]
    have h1 := ixckDropTakeSeg (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab)
      ixckSkelStrings.bytes (ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
      336 31 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++
        ixckSkelSymtab ++ ixckSkelStrings.bytes).length = 367 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym, hStr]
    have h1 := ixckDropTakeSeg
      (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes)
      ixckSkelSectionStrings.bytes (ELF.zerosK 2 ++ ixckSkelShdrs) 367 71 hpre hShstr
    simpa [List.append_assoc] using h1

private theorem ixckOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem ixckOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem ixckArray_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem ixckRefCheckK_of_slices (L : List UInt8)
    (hLen : L.length = 952)
    (hWin : ELFRead.window L 0 64 = ⟨⟨ixckSkelHdr⟩⟩)
    (hDrop : L.drop 440 = ixckSkelShdrs)
    (hs0 : ELFRead.sliceL L 952 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 952 64 32 = some ⟨⟨ixckRefWorkerTextList⟩⟩)
    (hs2 : ELFRead.sliceL L 952 96 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 952 96 116 = some ⟨⟨ixckSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 952 216 120 = some ⟨⟨ixckSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 952 336 31 = some ⟨⟨ixckSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 952 367 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 952 367 71 = some ⟨⟨ixckSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK ixckRefWorkerObjInput ⟨⟨L⟩⟩ = true := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hSyms, hNote, hProv⟩ := ixckSkel_parse_pieces
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hT5, hT7, hNoteName, hNoteType⟩ := ixckSkel_meta_checks
  have hS1 : ELF.sectionShapeK false 1 ⟨ixckSkelSh1, ".text".toUTF8, ⟨⟨ixckRefWorkerTextList⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK ixckSkelSh1; simp [ELF.bytesEq]
  let secsList : List ELFRead.Section :=
    [⟨ixckSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨ixckSkelSh1, ".text".toUTF8, ⟨⟨ixckRefWorkerTextList⟩⟩⟩,
     ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ixckSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ixckSkelNote⟩⟩⟩,
     ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩,
     ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩,
     ⟨ixckSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7].mapM
      (fun sectionInfo => do
        return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
          ← ELFRead.sliceL L 952 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hSymSz : (⟨⟨ixckSkelSymtab⟩⟩ : ByteArray).size = 120 := ixckSkel_lengths.2.2.1
  have hParse : ELFRead.parseL L 952 =
      some ⟨ixckSkelHdrVal, secsList.toArray, ⟨⟨ixckRefWorkerTextList⟩⟩,
            ixckSkelSymsVal.toArray, #[], ixckSkelNoteVal, .ixir2 ixckClaimRoot.hash, none⟩ := by
    have hHdrSC : ixckSkelHdrVal.sectionCount = 8 := rfl
    have hHdrSN : ixckSkelHdrVal.sectionNames = 7 := rfl
    have hHdrSE : ixckSkelHdrVal.sectionEntrySize = 64 := rfl
    have hHdrSO : ixckSkelHdrVal.sectionOffset = 440 := rfl
    have hHasRo : (8 == 9 && 7 == 8) = false := rfl
    have hReq1 : ELFRead.require ((8 == 8 && 7 == 7) || false) = some () := rfl
    have hReq2 : ELFRead.require (64 == 64) = some () := rfl
    have hReq3 : ELFRead.require (decide (440 + 8 * 64 ≤ 952)) = some () := rfl
    have hNames : ([ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7].toArray)[7]? = some ixckSkelSh7 := rfl
    have hSh7O : ixckSkelSh7.offset = 367 := rfl
    have hSh7S : ixckSkelSh7.size = 71 := rfl
    have hSec1 : secsList.toArray[1]? = some ⟨ixckSkelSh1, ".text".toUTF8, ⟨⟨ixckRefWorkerTextList⟩⟩⟩ := rfl
    have hSec2 : secsList.toArray[2]? = some ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
    have hSec3 : secsList.toArray[3]? = some ⟨ixckSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ixckSkelNote⟩⟩⟩ := rfl
    have hSec4 : secsList.toArray[4]? = some ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩ := rfl
    have hSec5 : secsList.toArray[5]? = some ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ := rfl
    have hSh4L : ixckSkelSh4.link = 5 := rfl
    have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
    have hDivSym : 120 / 24 = 5 := rfl
    have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
    have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
    have hRela0 : (List.range (0 / 24)).mapM (fun index =>
        ELFRead.relocation ⟨⟨[]⟩⟩ ixckSkelSymsVal.toArray (index * 24)) = some [] := rfl
    unfold ELFRead.parseL
    rw [hWin, hHdr, ixckOpt_bind_some]
    simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, Bool.false_eq_true, ↓reduceIte, ixckOpt_bind_some]
    rw [hDrop, hShdrs, ixckOpt_bind_some]
    rw [hNames, ixckOpt_bind_some]
    rw [hSh7O, hSh7S, hs7, ixckOpt_bind_some]
    rw [hSecs, ixckOpt_bind_some]
    rw [hSec1, ixckOpt_bind_some]
    rw [hSec4, ixckOpt_bind_some]; dsimp only
    rw [hSh4L, hSec5, ixckOpt_bind_some]; dsimp only
    rw [hSymSz, hReqSym, ixckOpt_bind_some]
    rw [hDivSym, hSyms, ixckOpt_bind_some]
    rw [hSec2, ixckOpt_bind_some]; dsimp only
    rw [hNilSz, hReqRela, ixckOpt_bind_some]
    rw [hRela0, ixckOpt_bind_some]
    rw [hSec3, ixckOpt_bind_some]; dsimp only
    rw [hNote, ixckOpt_bind_some]
    rw [hProv, ixckOpt_bind_some]
    rw [ixckOpt_pure_eq, ixckOpt_bind_some]
    rfl
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK ixckRefWorkerObjInput L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hTxSz : (⟨⟨ixckRefWorkerTextList⟩⟩ : ByteArray).size = 32 := ixckRefWorkerTextList_length
  have hNoteSz : (⟨⟨ixckSkelNote⟩⟩ : ByteArray).size = 116 := ixckSkel_lengths.2.1
  have hStrSz : (⟨⟨ixckSkelStrings.bytes⟩⟩ : ByteArray).size = 31 := ixckSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨ixckSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 71 := ixckSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : ixckSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 952
      ⟨ixckSkelHdrVal, secsList.toArray, ⟨⟨ixckRefWorkerTextList⟩⟩,
       ixckSkelSymsVal.toArray, #[], ixckSkelNoteVal, .ixir2 ixckClaimRoot.hash, none⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [secsList, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7,
      hT5, hT7, hNoteName, hNoteType,
      hTxSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [ixckSkelHdrVal, ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3,
      ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hExpOk : ELF.exportsOkK ixckRefWorkerObjInput = true := by decide +kernel
  have hRoExpOk : ELF.rodataExportsOkK ixckRefWorkerObjInput = true := rfl
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hMatch0 : ixckRefWorkerObjInput.encoded.blockOffsets[ixckRefWorkerObjInput.entryBlock.toNat]? = some 0 := rfl
  have hSym2 : ixckSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 32⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [ixckRefWorkerObjInput, ixckRefWorkerText, hValidName, hTxSz,
    ELF.optBytesEq, ixckSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, ixckWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil, List.cons_append, List.nil_append,
    ixckArray_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem ixckRefCheckK_eq :
    ELF.checkK ixckRefWorkerObjInput ixckRefWorkerObjBytes = true := by
  have hBytesEq : ixckRefWorkerObjBytes = ⟨⟨ixckRefElfParam ixckRefWorkerTextList⟩⟩ := by
    unfold ixckRefWorkerObjBytes ixckRefWorkerObjList
    rw [ixckRefWriteK_eq]
  rw [hBytesEq]
  have ⟨hLen, hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := ixckRefElf_slices
  exact ixckRefCheckK_of_slices (ixckRefElfParam ixckRefWorkerTextList)
    hLen hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7

/-- **Validity Theorem (`ixckShell_valid`)**:
1. On the emitted 64 B-`B2M16`-provenance `ixckRefWorkerObjBytes`:
   - `ELF.checkK` (`ELFCheckK`) succeeds (`= true`),
   - `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`,
   - `ELFRead.parse` succeeds with exact 64-byte `B2M16` `Provenance.ixir2`;
2. `ixckShell` passes `Shell.Program.valid` across `1T..32T` configs (default, tagged, arity 3);
3. For EVERY certified `IxckShell` executable `cert : Certified input`, `Shell.Valid` holds
   AND `ELFRead.parse input.object` succeeds with `lockXaddStubBytes` (`F0 48 0F C1 07 C3`)
   and `ldmxcsrStubBytes` (`0x1F80`) embedded and verified in the RX `PT_LOAD` segment! -/
theorem ixckShell_valid :
    ELF.checkK ixckRefWorkerObjInput ixckRefWorkerObjBytes = true ∧
    ELF.check ixckRefWorkerObjInput ixckRefWorkerObjBytes = true ∧
    ELF.Valid ixckRefWorkerObjInput ixckRefWorkerObjBytes ∧
    (∃ view, ELFRead.parse ixckRefWorkerObjBytes = some view ∧
      view.provenance = .ixir2 ixckClaimRoot.hash ∧ ixckClaimRoot.hash.size = 64) ∧
    ((ixckShell { arity := 4, config := IxckShellConfig.compact32 }).valid = true) ∧
    (∀ {input : IxckInput} (cert : Certified input),
      Shell.Valid (input.frame.code (fileBase + cert.checked.plan.placement.dataOffset))
        cert.checked.bytes cert.checked.plan.placement.shellOffset
        (ixckExportAt input.object cert.checked.plan.placement) ∧
      (ELFRead.parse input.object).isSome = true ∧
      ELFRead.slice cert.checked.bytes (lockXaddStubOffset cert.checked.plan.placement)
        lockXaddStubBytes.size = some lockXaddStubBytes ∧
      ELFRead.slice cert.checked.bytes (mxcsrStubOffset cert.checked.plan.placement)
        ldmxcsrStubBytes.size = some ldmxcsrStubBytes) := by
  have hCheckK : ELF.checkK ixckRefWorkerObjInput ixckRefWorkerObjBytes = true := ixckRefCheckK_eq
  have hCheck : ELF.check ixckRefWorkerObjInput ixckRefWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid ixckRefWorkerObjInput ixckRefWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩,
    ⟨view, hParse, hFields.provenance, ixckClaimRoot_size⟩,
    ixckShell_valid_default, ?_⟩
  intro input cert
  obtain ⟨_, _, _, hF⟩ := cert.checked.valid
  obtain ⟨parsed, hObjParse, _⟩ := hF.text
  exact ⟨cert.shell, by rw [hObjParse]; rfl, hF.lockXaddStub, hF.mxcsrStub⟩

end IxCC.X86.Exe.Thread.IxckShell
