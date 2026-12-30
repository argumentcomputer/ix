import IxCC.X86.Exe.Thread.Defs
import IxCC.X86.Exe.Machine.Proof.Steps
import IxCC.Crypto.B2M16

/-!
# Persistent Multi-Phase `ProverShell` with Binary `stdout` & Pre-Seccomp `AT_RANDOM` Seed (`IxCC.X86.Exe.Thread.ProverShell`)

Closes Wave 5D Gaps **G2** and **G3** (Carbon Blueprint §B.2) as a clean, zero-churn
extension over `ThreadShell` (zero modifications to `ThreadShell.lean` or `Thread/Proof.lean`):

1. **Gap G2 — Shared RW Prover Arena (`proverSharedArenaBase = 0x0180_0000_0000`),
   Binary `stdout` (`OutputMode.rawBytesSlice`), & Persistent Sense-Reversing `futex` Barrier**:
   - Maps a dedicated 2 MiB-aligned RW `PT_LOAD` arena at `proverSharedArenaBase = 0x0180_0000_0000`
     (up to `32 GiB`, `madvise(MADV_HUGEPAGE)`), proved strictly disjoint from `.text`, `.rodata`,
     `ctrl`, ALL worker slices, ALL 4 KiB unmapped MMU guard pages, and `PF_R`
     `sharedInputBase = 0x0200_0000_0000` (`proverSharedArena_disjoint`).
   - `PhasePartition` assigns strictly pairwise-disjoint write chunks inside `proverSharedArena`
     between consecutive barriers (`phasePartition_disjoint`), preserving C1/C2 determinism.
   - `OutputMode`: `.decimalNat` (legacy scalar output) OR `.rawBytesSlice` (reads `(ptr, len)`
     from `[ctrlBase + proverOutPtrOff .. +152)` and streams raw binary proof bytes directly to
     `stdout` via `write(1, ptr, len)`!).
   - `PhaseBarrierSpec` & `BarrierState` (cache-line-isolated sense-reversing `futex` barrier
     at `ctrlBase + 4096`): machine-checked proofs of invariant preservation
     (`barrierArrive_preserves_inv`), strict monotone generation (`barrierArrive_generation_monotone`),
     sense reversal (`barrier_sense_reversing`), deadlock-freedom (`barrier_no_deadlock_progress`),
     and multi-phase completion (`barrier_multiPhase_completes`).
   - `proverSeccompBpf` (31-instruction cBPF): strictly extends `threadSeccompBpf` with ONLY
     `FUTEX_WAKE (1)` and `FUTEX_WAKE_PRIVATE (129)` while continuing to kill `getrandom (318)`,
     `openat (257)`, unsafe `clone`, and unsafe `madvise` (`proverSeccompBpf_sound`,
     `proverSeccompBpf_kills_getrandom`, `proverSeccompBpf_kills_openat`).
2. **Gap G3 — Pre-Seccomp `AT_RANDOM` (`25`) + `getrandom(318)` Seed Harvesting,
   `BLAKE2b-512("ix/v7zk/seedmix\0")` Mixing & Zeroize-on-Exit Proof**:
   - Before `prctl` + `seccomp` install, walks the Linux ELF `auxv` above `envp` to harvest
     kernel `AT_RANDOM` (`25`, 16 B) into `[ctrlBase + 48 .. +64)` and calls pre-seccomp
     `getrandom(ctrlBase + 64, 32, 0)` (or copies a deterministic 64-byte KAT seed when
     `deterministicSeed? = some s`, executing zero entropy syscalls).
   - Proves `proverShell_getrandom_strictly_pre_seccomp`: zero post-confinement entropy syscalls.
   - Proves `proverShell_seed_zeroized_on_exit` at real x86-64 `ByteEval` machine-code level:
     `PB.zeroizeExit` zeroes ALL 64 bytes `[ctrlBase + 48 .. ctrlBase + 112)` before `exit_group`.

Zero `sorry`, zero `native_decide`, zero custom axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.ProverShell

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.Crypto.B2M16

/-! ## 1. Virtual Address Map, Shared Prover Arena & Control Layout Constants -/

/-- Dedicated 2 MiB-aligned virtual base address (`1.5 TiB = 0x0180_0000_0000`) for the
persistent multi-phase RW shared prover arena (LDE / `CutTree` / proof staging buffer).
Strictly above `dataBase + maxDataBytes` (`0x0100_1000_0000`) and strictly below
`sharedInputBase` (`0x0200_0000_0000`). -/
def proverSharedArenaBase : Nat := 0x018000000000

/-- Maximum virtual byte size of `proverSharedArena` (`32 GiB`). -/
def maxProverSharedArenaBytes : Nat := 32 * 2 ^ 30

/-- Exclusive upper bound of the `proverSharedArena` window (`0x0188_0000_0000`). -/
def proverSharedArenaEnd : Nat := proverSharedArenaBase + maxProverSharedArenaBytes

/-- Linux x86-64 `getrandom(2)` syscall number (allowed ONLY pre-seccomp!). -/
def nrGetrandom : Nat := 318
/-- Linux x86-64 `openat(2)` syscall number (strictly denied by `proverSeccompBpf`). -/
def nrOpenat : Nat := 257
/-- `<linux/futex.h>` `FUTEX_WAKE`. -/
def futexWake : Nat := 1
/-- `<linux/futex.h>` `FUTEX_WAKE_PRIVATE`. -/
def futexWakePrivate : Nat := 129
/-- `INT32_MAX` waiter wake count for `FUTEX_WAKE_PRIVATE`. -/
def futexWakeAll : Nat := 0x7FFFFFFF
/-- Linux ELF auxiliary vector `AT_NULL`. -/
def atNull : Nat := 0
/-- Linux ELF auxiliary vector `AT_RANDOM` (pointer to 16 kernel random bytes). -/
def atRandom : Nat := 25

/-- Byte offset inside `ctrlBase` page 0 for the 64-byte CSPRNG seed slot `[ctrlBase + 48 .. +112)`. -/
def proverSeedOff : Nat := 48
/-- Byte size of the CSPRNG seed slot (`64 B` = full `BLAKE2b-512` digest; first `32 B` = `salt_seed`). -/
def proverSeedSize : Nat := 64
/-- Byte offset storing seed mode flag (`0` = OS `AT_RANDOM`/`getrandom`, `1` = deterministic KAT). -/
def proverSeedModeOff : Nat := 112
/-- Byte offset storing `proverSharedArenaBase` (`0` when arena disabled). -/
def proverArenaBaseOff : Nat := 120
/-- Byte offset storing `proverSharedArenaSize` (`0` when arena disabled). -/
def proverArenaSizeOff : Nat := 128
/-- Byte offset storing raw binary `stdout` buffer pointer for `OutputMode.rawBytesSlice`. -/
def proverOutPtrOff : Nat := 136
/-- Byte offset storing raw binary `stdout` byte length for `OutputMode.rawBytesSlice`. -/
def proverOutLenOff : Nat := 144
/-- Byte offset inside `ctrlBase` page 0 for the 256-byte pre-seccomp `BLAKE2b-512` seed-mix
working scratch (`m[0..15]` at `+256..+384`, `v[0..15]` at `+384..+512`), zeroized before `prctl`. -/
def proverSeedScratchOff : Nat := 256

/-- Dedicated cache-line-isolated page (`ctrlBase + 4096`) for the sense-reversing `futex` barrier. -/
def proverBarrierBase : Nat := ctrlBase + 4096
/-- `phaseSeq` (monotone 32-bit `futex` generation word at `ctrlBase + 4096 + 0`). -/
def barrierPhaseSeqAddr : Nat := proverBarrierBase
/-- `arrivedCount` (separate 64-byte cache line at `ctrlBase + 4096 + 64`). -/
def barrierArrivedAddr : Nat := proverBarrierBase + 64
/-- `sense` (separate 64-byte cache line at `ctrlBase + 4096 + 128`). -/
def barrierSenseAddr : Nat := proverBarrierBase + 128
/-- `targetPhases` (separate 64-byte cache line at `ctrlBase + 4096 + 192`). -/
def barrierTargetPhasesAddr : Nat := proverBarrierBase + 192

/-- Base address of per-thread 64-byte slots in `ProverShell` (`ctrlBase + 8192`, strictly
after page 0 [header/seed/output] and page 1 [sense-reversing barrier]). -/
def proverSlotBase : Nat := ctrlBase + 8192

/-- Address of worker `i`'s 64-byte control slot in `ProverShell`. -/
def proverSlotAddr (i : Nat) : Nat := proverSlotBase + i * slotStride

theorem proverSharedArenaBase_aligned_page : proverSharedArenaBase % 0x1000 = 0 := by decide
theorem proverSharedArenaBase_aligned_hugepage : proverSharedArenaBase % hugepageThreshold = 0 := by decide
theorem dataEnd_lt_proverSharedArenaBase : dataBase + maxDataBytes < proverSharedArenaBase := by decide
theorem proverSharedArenaEnd_lt_sharedInputBase : proverSharedArenaEnd < sharedInputBase := by decide
theorem proverSharedArenaEnd_lt_userTop : proverSharedArenaEnd < 2 ^ 47 := by decide

/-- Control-page sub-regions (`header`, `seed`, `metadata`, `barrier`, `slots`) are strictly
pairwise disjoint inside `ctrlBase`. -/
theorem proverCtrlSubregions_disjoint :
    sharedInputLenOff + 8 ≤ proverSeedOff ∧
    proverSeedOff + proverSeedSize ≤ proverSeedModeOff ∧
    proverOutLenOff + 8 ≤ proverSeedScratchOff ∧
    proverSeedScratchOff + 256 ≤ 4096 ∧
    proverBarrierBase + 256 ≤ proverSlotBase := by
  decide

/-! ## 2. Output Mode, Seed Mixing (`BLAKE2b-512("ix/v7zk/seedmix\0")`) & Configuration -/

/-- Output formatting mode for `ProverShell` `stdout` (`fd = 1`). -/
inductive OutputMode where
  /-- Format the reduced `Nat` in ASCII decimal followed by `\n` (matches `ThreadShell`). -/
  | decimalNat
  /-- Emit raw binary proof bytes `[ptr .. ptr + len)` directly to `stdout` via `write(1, ptr, len)`,
  reading `ptr := [ctrlBase + proverOutPtrOff]` and `len := [ctrlBase + proverOutLenOff]`. -/
  | rawBytesSlice
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact 16-byte RFC 7693 `personal` domain tag `"ix/v7zk/seedmix\0"` for G3 seed mixing. -/
def seedMixPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                 0x73, 0x65, 0x65, 0x64, 0x6d, 0x69, 0x78, 0x00]

theorem seedMixPersonal_size : seedMixPersonal.size = 16 := rfl

/-- `"ix/v7zk/seedmix\0"` is pairwise distinct from all `IxCC.Crypto.B2M16` domain tags. -/
theorem seedMixPersonal_disjoint_b2m16 :
    seedMixPersonal ≠ ixB2mLeafPersonal ∧
    seedMixPersonal ≠ ixB2mNodePersonal ∧
    seedMixPersonal ≠ ixCommPersonal ∧
    seedMixPersonal ≠ ixMrkLeafPersonal ∧
    seedMixPersonal ≠ ixMrkNodePersonal := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Pure G3 seed derivation specification using `BLAKE2b-512("ix/v7zk/seedmix\0")`:
- When `deterministicSeed? = some s`, derives the reproducible 64-byte KAT seed strictly from `s`
  (100% independent of OS entropy);
- When `deterministicSeed? = none`, mixes `atRandom16 || getrandom32 || callerSeed`. -/
def deriveProverSeed (deterministicSeed? : Option ByteArray)
    (atRandom16 getrandom32 : ByteArray) (callerSeed : ByteArray := ByteArray.empty) : Digest64 :=
  match deterministicSeed? with
  | some s => hashWithSaltPersonal ByteArray.empty seedMixPersonal s
  | none => hashWithSaltPersonal ByteArray.empty seedMixPersonal (atRandom16 ++ getrandom32 ++ callerSeed)

/-- Exact 64-byte serialized prover seed (`Digest64.toBytes`). -/
def deriveProverSeedBytes (deterministicSeed? : Option ByteArray)
    (atRandom16 getrandom32 : ByteArray) (callerSeed : ByteArray := ByteArray.empty) : ByteArray :=
  (deriveProverSeed deterministicSeed? atRandom16 getrandom32 callerSeed).toBytes

theorem deriveProverSeedBytes_size (det? : Option ByteArray) (r16 r32 caller : ByteArray) :
    (deriveProverSeedBytes det? r16 r32 caller).size = proverSeedSize :=
  Digest64.toBytes_size _

/-- Deterministic KAT mode is 100% independent of `AT_RANDOM` and `getrandom` OS entropy. -/
theorem deriveProverSeed_kat_independent (s a1 a2 g1 g2 c1 c2 : ByteArray) :
    deriveProverSeed (some s) a1 g1 c1 = deriveProverSeed (some s) a2 g2 c2 := rfl

/-- Configuration for a persistent multi-phase `ProverShell` executable (extending `ThreadLayout`). -/
structure ProverShellConfig where
  /-- Base per-thread stack/heap layout parameters. -/
  layout : ThreadLayout := {}
  /-- Byte size of the RW shared prover arena at `proverSharedArenaBase` (`0` disables arena;
  otherwise `≤ maxProverSharedArenaBytes = 32 GiB`, page-aligned). -/
  sharedArenaBytes : Nat := 16 * 2 ^ 20
  /-- Number of sequential Fiat-Shamir barrier phases (`≥ 1`). -/
  numPhases : Nat := 1
  /-- `stdout` emission mode (`.decimalNat` or `.rawBytesSlice`). -/
  outputMode : OutputMode := .rawBytesSlice
  /-- Optional deterministic KAT seed (`some s` bypasses OS entropy and installs
  `BLAKE2b-512("ix/v7zk/seedmix\0", s)` into `ctrlBase + 48`). -/
  deterministicSeed? : Option ByteArray := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ProverShellConfig

/-- Page-aligned size of the `ProverShell` control segment (`page 0` header/seed/output +
`page 1` barrier + per-thread 64-byte slots). -/
def ctrlArea (cfg : ProverShellConfig) : Nat :=
  pageAlign (8192 + cfg.layout.maxThreads * slotStride)

/-- Base address of worker slice `0` (separated from the control segment by a 4 KiB guard page). -/
def slicesBase (cfg : ProverShellConfig) : Nat :=
  ctrlBase + cfg.ctrlArea + guardGap

def stackStart (cfg : ProverShellConfig) (i : Nat) : Nat :=
  cfg.slicesBase + i * cfg.layout.sliceStride

def stackTop (cfg : ProverShellConfig) (i : Nat) : Nat :=
  cfg.stackStart i + cfg.layout.stackArea - scratch

def shellTop (cfg : ProverShellConfig) (i : Nat) : Nat :=
  cfg.stackStart i + cfg.layout.stackArea

def regionStart (cfg : ProverShellConfig) (i : Nat) : Nat :=
  cfg.stackStart i + cfg.layout.stackArea + guardGap

/-- Page-aligned byte size of the RW shared prover arena (`0` when `sharedArenaBytes = 0`). -/
def arenaArea (cfg : ProverShellConfig) : Nat :=
  if cfg.sharedArenaBytes == 0 then 0 else pageAlign cfg.sharedArenaBytes

/-- Per-worker stack and heap RW `PT_LOAD` segments (`2 * n` segments with unmapped 4 KiB gaps). -/
def sliceSegments (cfg : ProverShellConfig) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 =>
      cfg.sliceSegments n ++ [(cfg.stackStart n, cfg.layout.stackArea), (cfg.regionStart n, cfg.layout.regionArea)]

/-- Complete RW `PT_LOAD` segment list: control segment + per-worker stack/heap segments +
optional RW `proverSharedArena` at `proverSharedArenaBase = 0x0180_0000_0000`. -/
def segments (cfg : ProverShellConfig) : List (Nat × Nat) :=
  (ctrlBase, cfg.ctrlArea) :: cfg.sliceSegments cfg.layout.maxThreads ++
    (if 0 < cfg.arenaArea then [(proverSharedArenaBase, cfg.arenaArea)] else [])

/-- Minimum deterministic KAT seed length (`32` bytes = 256 bits) enforced fail-closed (`P1-2`). -/
def minDeterministicSeedBytes : Nat := 32

/-- Whether the first 32 bytes of `s` contain at least one non-zero byte (`P1-2`, kernel-reducible). -/
def seedPrefixNonZero (s : ByteArray) : Bool :=
  (s.data.toList.take minDeterministicSeedBytes).any (· != 0)

/-- Admissibility check for `ProverShellConfig`.
Enforces `P1-2`: any deterministic KAT seed must have `size ≥ 32` and a non-zero 32-byte prefix. -/
def check (cfg : ProverShellConfig) : Bool :=
  cfg.layout.check &&
  decide (1 ≤ cfg.numPhases) &&
  decide (cfg.ctrlArea + guardGap + cfg.layout.maxThreads * cfg.layout.sliceStride ≤ maxDataBytes) &&
  decide (cfg.arenaArea ≤ maxProverSharedArenaBytes) &&
  match cfg.deterministicSeed? with
  | none => true
  | some s => decide (minDeterministicSeedBytes ≤ s.size) && seedPrefixNonZero s

/-- **`P1-2` Fail-Closed Deterministic Seed Theorem (`check_seed_fail_closed`):**
Any `ProverShellConfig` carrying a deterministic seed shorter than 32 bytes or with an all-zero
32-byte prefix fails `ProverShellConfig.check` (`= false`). -/
theorem check_seed_fail_closed (cfg : ProverShellConfig) (s : ByteArray)
    (hSeed : cfg.deterministicSeed? = some s)
    (hBad : s.size < minDeterministicSeedBytes ∨ seedPrefixNonZero s = false) :
    cfg.check = false := by
  unfold check
  rw [hSeed]
  rcases hBad with hlt | hz
  · have hdec : decide (minDeterministicSeedBytes ≤ s.size) = false :=
      decide_eq_false (by omega)
    simp [hdec]
  · simp [hz]

theorem default_check : ({} : ProverShellConfig).check = true := by decide

/-- Compact test configuration (`8` threads, `64 KiB` stack/heap, `64 KiB` shared arena). -/
def compact : ProverShellConfig :=
  { layout := { maxThreads := 8, stack := 65536, region := 65536 }
    sharedArenaBytes := 65536
    numPhases := 4
    outputMode := .rawBytesSlice }

theorem compact_check : compact.check = true := by decide

end ProverShellConfig

/-! ## 3. Shared Prover Arena Disjointness & Multi-Phase Partition Proofs -/

/-- Segment representation of the RW shared prover arena. -/
def proverSharedArenaSegment (cfg : ProverShellConfig) : Segment :=
  ⟨proverSharedArenaBase, cfg.arenaArea⟩

/-- Complete writable footprint owned exclusively by worker `i` in `ProverShell`. -/
def proverWorkerRegion (cfg : ProverShellConfig) (i : Nat) : Region :=
  (Region.ofSegment ⟨cfg.stackStart i, cfg.layout.stackArea⟩).union
    ((Region.ofSegment ⟨cfg.regionStart i, cfg.layout.regionArea⟩).union
      (Region.ofSegment ⟨proverSlotAddr i, slotStride⟩))

/-- **Shared Prover Arena Disjointness Theorem (`proverSharedArena_disjoint`)**:
for ANY admissible `cfg : ProverShellConfig`, the shared RW arena
`[proverSharedArenaBase, proverSharedArenaBase + cfg.arenaArea)` is strictly disjoint from:
1. All addresses `< dataBase` (`.text`, `.rodata`, shell rodata);
2. The entire control + worker-slice address range `[ctrlBase, dataBase + maxDataBytes)`;
3. Every worker `i < cfg.layout.maxThreads`'s private `proverWorkerRegion cfg i` AND
   `Thread.Proof.workerRegion cfg.layout i`;
4. Every 4 KiB unmapped MMU guard page (`InGuardGap cfg.layout`);
5. The C2 frozen read-only `sharedInput` window `[sharedInputBase, sharedInputEnd)`;
6. And lies strictly below `2^47` with `sharedInputApart` satisfied. -/
theorem proverSharedArena_disjoint (cfg : ProverShellConfig) (hcfg : cfg.check = true) :
    (∀ a, (proverSharedArenaSegment cfg).contains a →
      dataBase + maxDataBytes ≤ a ∧ a < sharedInputBase ∧ a < 2 ^ 47) ∧
    (∀ i < cfg.layout.maxThreads,
      (Region.ofSegment (proverSharedArenaSegment cfg)).disjoint (proverWorkerRegion cfg i)) ∧
    (∀ i < cfg.layout.maxThreads,
      (Region.ofSegment (proverSharedArenaSegment cfg)).disjoint (workerRegion cfg.layout i)) ∧
    (∀ a, (proverSharedArenaSegment cfg).contains a → ¬ InGuardGap cfg.layout a) ∧
    (∀ a, (proverSharedArenaSegment cfg).contains a → ¬ (sharedInputBase ≤ a ∧ a < sharedInputEnd)) ∧
    (∀ shSize, sharedInputApart shSize (proverSharedArenaBase, cfg.arenaArea) = true) := by
  simp only [ProverShellConfig.check, Bool.and_eq_true, decide_eq_true_eq] at hcfg
  obtain ⟨⟨⟨⟨hL, _⟩, htot⟩, harena⟩, _⟩ := hcfg
  have hL' := hL
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  have hLtot := hL'.2
  have hdb : ctrlBase = dataBase := rfl
  have hlt1 : dataBase + maxDataBytes < proverSharedArenaBase := dataEnd_lt_proverSharedArenaBase
  have hlt2 : proverSharedArenaEnd < sharedInputBase := proverSharedArenaEnd_lt_sharedInputBase
  have hlt3 : proverSharedArenaEnd < 2 ^ 47 := proverSharedArenaEnd_lt_userTop
  have hstr : cfg.layout.sliceStride =
      cfg.layout.stackArea + guardGap + cfg.layout.regionArea + guardGap := rfl
  have hca_ge : 8192 + cfg.layout.maxThreads * slotStride ≤ cfg.ctrlArea := by
    unfold ProverShellConfig.ctrlArea pageAlign; omega
  have hLca_ge : 64 + cfg.layout.maxThreads * slotStride ≤ cfg.layout.ctrlArea := by
    unfold ThreadLayout.ctrlArea pageAlign; omega
  have hbounds : ∀ a, (proverSharedArenaSegment cfg).contains a →
      dataBase + maxDataBytes ≤ a ∧ a < sharedInputBase ∧ a < 2 ^ 47 := by
    intro a ha
    simp only [proverSharedArenaSegment, Segment.contains] at ha
    have hend : proverSharedArenaBase + cfg.arenaArea ≤ proverSharedArenaEnd := by
      unfold proverSharedArenaEnd; omega
    omega
  refine ⟨hbounds, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi a ⟨ha, hw⟩
    have ha := (Region.ofSegment_contains _ a).1 ha
    have hb := (hbounds a ha).1
    have hmul : (i + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hmul
    have hsl : (i + 1) * slotStride ≤ cfg.layout.maxThreads * slotStride :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hsl
    unfold proverWorkerRegion at hw
    rcases (Region.union_contains _ _ a).1 hw with hs | hrest
    · have hc := (Region.ofSegment_contains _ a).1 hs
      simp only [Segment.contains, ProverShellConfig.stackStart, ProverShellConfig.slicesBase] at hc
      omega
    · rcases (Region.union_contains _ _ a).1 hrest with hr | hslc
      · have hc := (Region.ofSegment_contains _ a).1 hr
        simp only [Segment.contains, ProverShellConfig.regionStart, ProverShellConfig.stackStart,
          ProverShellConfig.slicesBase] at hc
        omega
      · have hc := (Region.ofSegment_contains _ a).1 hslc
        simp only [Segment.contains, proverSlotAddr] at hc
        have hpsb : proverSlotBase = ctrlBase + 8192 := rfl
        have hltA : a < dataBase + maxDataBytes := by omega
        omega
  · intro i hi a ⟨ha, hw⟩
    have ha := (Region.ofSegment_contains _ a).1 ha
    have hb := (hbounds a ha).1
    have hmul : (i + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hmul
    have hsl : (i + 1) * slotStride ≤ cfg.layout.maxThreads * slotStride :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hsl
    unfold workerRegion at hw
    rcases (Region.union_contains _ _ a).1 hw with hs | hrest
    · have hc := (Region.ofSegment_contains _ a).1 hs
      simp only [Segment.contains, stackSegment, ThreadLayout.stackStart, ThreadLayout.slicesBase] at hc
      omega
    · rcases (Region.union_contains _ _ a).1 hrest with hr | hslc
      · have hc := (Region.ofSegment_contains _ a).1 hr
        simp only [Segment.contains, regionSegment, ThreadLayout.regionStart,
          ThreadLayout.stackStart, ThreadLayout.slicesBase] at hc
        omega
      · have hc := (Region.ofSegment_contains _ a).1 hslc
        simp only [Segment.contains, slotSegment, ThreadLayout.slotAddr] at hc
        have hsb : slotBase = ctrlBase + 64 := rfl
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
    have hend : proverSharedArenaBase + cfg.arenaArea ≤ sharedInputBase := by
      unfold proverSharedArenaEnd at hlt2; omega
    simp [hend]

/-- Contiguous non-overlapping per-worker chunk partition of `proverSharedArena` within a single
prover phase (`chunkStride` bytes per worker `tid < nThreads`). -/
structure PhasePartition where
  base : Nat := proverSharedArenaBase
  chunkStride : Nat
  nThreads : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def PhasePartition.workerSlice (pp : PhasePartition) (tid : Nat) : Segment :=
  ⟨pp.base + tid * pp.chunkStride, pp.chunkStride⟩

/-- **Multi-Phase Shared Arena Disjoint-Write Theorem (`phasePartition_disjoint`)**:
within any phase between two consecutive barriers, distinct workers `i ≠ j` own strictly
disjoint write slices of `proverSharedArena`, preserving the C1/C2 race-freedom invariant! -/
theorem phasePartition_disjoint (pp : PhasePartition) {i j : Nat} (hne : i ≠ j) :
    (pp.workerSlice i).disjoint (pp.workerSlice j) := by
  by_cases hlt : i < j
  · apply Segment.disjoint_of_le
    simp only [PhasePartition.workerSlice]
    have hle : (i + 1) * pp.chunkStride ≤ j * pp.chunkStride := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at hle
    omega
  · apply Segment.disjoint_of_ge
    simp only [PhasePartition.workerSlice]
    have hgt : j < i := by omega
    have hle : (j + 1) * pp.chunkStride ≤ i * pp.chunkStride := Nat.mul_le_mul_right _ hgt
    rw [Nat.succ_mul] at hle
    omega

/-- Every worker `i < pp.nThreads` stays strictly within `[pp.base, pp.base + pp.nThreads * pp.chunkStride)`. -/
theorem phasePartition_within_arena (pp : PhasePartition) {i : Nat} (hi : i < pp.nThreads) :
    ∀ a, (pp.workerSlice i).contains a → pp.base ≤ a ∧ a < pp.base + pp.nThreads * pp.chunkStride := by
  intro a ha
  simp only [PhasePartition.workerSlice, Segment.contains] at ha
  have hle : (i + 1) * pp.chunkStride ≤ pp.nThreads * pp.chunkStride := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hle
  omega

private theorem segmentsOk_append_one {l : List (Nat × Nat)} {a n : Nat}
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

private theorem proverSliceSegments_bound (cfg : ProverShellConfig) :
    ∀ (k : Nat) (p : Nat × Nat),
      p ∈ cfg.sliceSegments k → p.1 + p.2 ≤ cfg.slicesBase + k * cfg.layout.sliceStride
  | 0, _, h => by cases h
  | k + 1, p, h => by
      simp only [ProverShellConfig.sliceSegments, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with hp | rfl | rfl
      · have ih := proverSliceSegments_bound cfg k p hp
        have hstep : k * cfg.layout.sliceStride ≤ (k + 1) * cfg.layout.sliceStride := by
          rw [Nat.succ_mul]; omega
        omega
      · simp only [ProverShellConfig.stackStart, ThreadLayout.sliceStride]
        rw [Nat.succ_mul]; omega
      · simp only [ProverShellConfig.regionStart, ProverShellConfig.stackStart, ThreadLayout.sliceStride]
        rw [Nat.succ_mul]; omega

/-- Every admissible `ProverShellConfig` produces valid, 4 KiB-aligned, strictly increasing,
non-overlapping RW `PT_LOAD` segments below `2^47` (`segmentsOk cfg.segments = true`). -/
theorem proverSegmentsOk_of_check (cfg : ProverShellConfig) (hcfg : cfg.check = true) :
    segmentsOk cfg.segments = true := by
  simp only [ProverShellConfig.check, Bool.and_eq_true, decide_eq_true_eq] at hcfg
  obtain ⟨⟨⟨⟨hL, _⟩, htot⟩, harena⟩, _⟩ := hcfg
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨hminT, _⟩, _⟩, hs⟩, hr⟩, _⟩ := hL
  have hd : ctrlBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hca_mod : cfg.ctrlArea % 0x1000 = 0 := by unfold ProverShellConfig.ctrlArea pageAlign; omega
  have hca_pos : 0 < cfg.ctrlArea := by unfold ProverShellConfig.ctrlArea pageAlign; omega
  have hsa_mod : cfg.layout.stackArea % 0x1000 = 0 := by unfold ThreadLayout.stackArea pageAlign; omega
  have hsa_pos : 0 < cfg.layout.stackArea := by unfold ThreadLayout.stackArea pageAlign; omega
  have hra_mod : cfg.layout.regionArea % 0x1000 = 0 := by unfold ThreadLayout.regionArea pageAlign; omega
  have hra_pos : 0 < cfg.layout.regionArea := by unfold ThreadLayout.regionArea pageAlign; omega
  have hstr_mod : cfg.layout.sliceStride % 0x1000 = 0 := by
    simp only [ThreadLayout.sliceStride]; omega
  have hsb_mod : cfg.slicesBase % 0x1000 = 0 := by
    simp only [ProverShellConfig.slicesBase]; omega
  have hpair : ∀ (l : List (Nat × Nat)) (a n b m : Nat),
      segmentsOk l = true → (∀ p ∈ l, p.1 + p.2 ≤ a) →
      a % 0x1000 = 0 → 0 < n → a + n ≤ b → b % 0x1000 = 0 → 0 < m → b + m ≤ 2 ^ 47 →
      segmentsOk (l ++ [(a, n), (b, m)]) = true := by
    intro l a n b m hl hlast ha hn hab hb hm hlim
    have h1 := segmentsOk_append_one hl hlast ha hn (by omega)
    have h2 : l ++ [(a, n), (b, m)] = (l ++ [(a, n)]) ++ [(b, m)] := by simp
    rw [h2]
    apply segmentsOk_append_one h1 _ hb hm hlim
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
        simp only [ProverShellConfig.sliceSegments, segmentsOk, Bool.and_eq_true, beq_iff_eq,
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
          · simp only [ProverShellConfig.stackStart, ProverShellConfig.slicesBase]; omega
          · simpa [ProverShellConfig.stackStart] using proverSliceSegments_bound cfg m p hmem
        · simp only [ProverShellConfig.stackStart]
          have hm : (m * cfg.layout.sliceStride) % 0x1000 = 0 := by
            rw [Nat.mul_mod, hstr_mod, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact hsa_pos
        · simp only [ProverShellConfig.regionStart]; omega
        · simp only [ProverShellConfig.regionStart, ProverShellConfig.stackStart]
          have hm : (m * cfg.layout.sliceStride) % 0x1000 = 0 := by
            rw [Nat.mul_mod, hstr_mod, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact hra_pos
        · have hmul : (m + 1) * cfg.layout.sliceStride ≤ cfg.layout.maxThreads * cfg.layout.sliceStride :=
            Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul
          have hstr_eq : cfg.layout.sliceStride =
              cfg.layout.stackArea + guardGap + cfg.layout.regionArea + guardGap := rfl
          simp only [ProverShellConfig.regionStart, ProverShellConfig.stackStart, ProverShellConfig.slicesBase]
          omega
  have hcore := hbase cfg.layout.maxThreads (Nat.le_refl _)
  unfold ProverShellConfig.segments
  by_cases ha : 0 < cfg.arenaArea
  · simp only [ha, ↓reduceIte]
    apply segmentsOk_append_one hcore
    · intro p hp
      have hlt : dataBase + maxDataBytes < proverSharedArenaBase := dataEnd_lt_proverSharedArenaBase
      have hdb : ctrlBase = dataBase := rfl
      rcases List.mem_cons.1 hp with rfl | hmem
      · omega
      · have hb := proverSliceSegments_bound cfg cfg.layout.maxThreads p hmem
        simp only [ProverShellConfig.slicesBase] at hb
        omega
    · exact proverSharedArenaBase_aligned_page
    · exact ha
    · have htop := proverSharedArenaEnd_lt_userTop
      unfold proverSharedArenaEnd at htop
      omega
  · simp only [ha, ↓reduceIte, List.append_nil]
    exact hcore

/-! ## 4. Persistent Multi-Phase Sense-Reversing `futex` Barrier Specification & Deadlock-Freedom Proof -/

/-- Architectural layout and syscall specification for the persistent sense-reversing `futex` barrier. -/
structure PhaseBarrierSpec where
  maxThreads : Nat := 24
  numPhases : Nat := 8
  barrierBase : Nat := proverBarrierBase
  phaseSeqOff : Nat := 0
  arrivedOff : Nat := 64
  senseOff : Nat := 128
  targetPhasesOff : Nat := 192
  waitOp : Nat := futexWaitPrivate
  wakeOp : Nat := futexWakePrivate
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Abstract operational state of the sense-reversing `futex` barrier across `nThreads` workers. -/
structure BarrierState (nThreads : Nat) where
  /-- Monotone phase generation (`ctrlBase + 4096`, `futex` word). -/
  generation : Nat
  /-- Count of threads arrived in the current generation (`0 ≤ arrived < nThreads`). -/
  arrived : Nat
  /-- Global sense bit (`generation % 2 == 1`). -/
  sense : Bool
  /-- Each thread's current phase index. -/
  threadPhase : Fin nThreads → Nat
  /-- Each thread's local sense bit. -/
  threadSense : Fin nThreads → Bool
  /-- Whether thread `i` has arrived at the current barrier (`generation`). -/
  hasArrived : Fin nThreads → Bool

/-- Initial barrier state before phase `0` begins. -/
def BarrierState.init (nThreads : Nat) : BarrierState nThreads where
  generation := 0
  arrived := 0
  sense := false
  threadPhase := fun _ => 0
  threadSense := fun _ => false
  hasArrived := fun _ => false

/-- Core invariant of the sense-reversing `futex` barrier. -/
structure BarrierInv (nThreads : Nat) (st : BarrierState nThreads) : Prop where
  pos : 0 < nThreads
  arrivedLt : st.arrived < nThreads
  senseEq : st.sense = (st.generation % 2 == 1)
  countEq : st.arrived = (List.finRange nThreads).countP (fun i => st.hasArrived i)
  threadSync : ∀ i : Fin nThreads,
    if st.hasArrived i then
      st.threadPhase i = st.generation + 1 ∧ st.threadSense i = !st.sense
    else
      st.threadPhase i = st.generation ∧ st.threadSense i = st.sense

/-- Atomic barrier arrival transition for thread `tid`:
- Non-final arrivals (`arrived + 1 < nThreads`) increment `arrived`, flip local sense, and park
  on `futex(&phaseSeq, FUTEX_WAIT_PRIVATE, generation, NULL, NULL, 0)`.
- Final arrival (`arrived + 1 = nThreads`) advances `generation := generation + 1`, flips global
  `sense := !sense`, resets `arrived := 0`, and issues `futex(&phaseSeq, FUTEX_WAKE_PRIVATE, INT32_MAX)`. -/
def barrierArrive {nThreads : Nat} (st : BarrierState nThreads) (tid : Fin nThreads) :
    BarrierState nThreads :=
  if st.arrived + 1 < nThreads then
    { generation := st.generation
      arrived := st.arrived + 1
      sense := st.sense
      threadPhase := fun i => if i == tid then st.generation + 1 else st.threadPhase i
      threadSense := fun i => if i == tid then !st.sense else st.threadSense i
      hasArrived := fun i => if i == tid then true else st.hasArrived i }
  else
    { generation := st.generation + 1
      arrived := 0
      sense := !st.sense
      threadPhase := fun _ => st.generation + 1
      threadSense := fun _ => !st.sense
      hasArrived := fun _ => false }

private theorem countP_false_eq_zero {α : Type} (l : List α) :
    l.countP (fun _ => false) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private theorem countP_set_true {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) {x : α} (hmem : x ∈ l) (hpx : p x = false) :
    l.countP (fun y => if y == x then true else p y) = l.countP p + 1 := by
  induction l with
  | nil => cases hmem
  | cons a xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.1 hmem with rfl | htail
      · have hcongr : xs.countP (fun y => if y == x then true else p y) = xs.countP p := by
          apply List.countP_congr
          intro y hy
          have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
          simp [hne]
        rw [List.countP_cons, List.countP_cons, beq_self_eq_true]
        simp only [↓reduceIte, hpx, Bool.false_eq_true, hcongr]
      · have hne : a ≠ x := fun he => hnd.1 (he ▸ htail)
        have hih := ih hnd.2 htail
        simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hih]
        cases p a <;> omega

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup :=
  List.nodup_finRange n

private theorem exists_unarrived_of_countP_lt {n : Nat} {p : Fin n → Bool}
    (hlt : (List.finRange n).countP p < n) :
    ∃ i : Fin n, p i = false := by
  apply Classical.byContradiction
  intro hall
  have hall' : ∀ i ∈ List.finRange n, p i = true := by
    intro i _
    cases hpi : p i
    · exact False.elim (hall ⟨i, hpi⟩)
    · rfl
  have hfull : (List.finRange n).countP p = (List.finRange n).length :=
    List.countP_eq_length.mpr hall'
  rw [List.length_finRange] at hfull
  omega

/-- The initial state satisfies `BarrierInv` for every `0 < nThreads`. -/
theorem barrierInit_inv {nThreads : Nat} (hpos : 0 < nThreads) :
    BarrierInv nThreads (BarrierState.init nThreads) := by
  refine ⟨hpos, hpos, rfl, (countP_false_eq_zero _).symm, fun i => ?_⟩
  simp [BarrierState.init]

/-- **Barrier Invariant Preservation (`barrierArrive_preserves_inv`)**:
any unarrived thread arriving at the barrier preserves `BarrierInv`. -/
theorem barrierArrive_preserves_inv {nThreads : Nat} {st : BarrierState nThreads}
    (hinv : BarrierInv nThreads st) {tid : Fin nThreads} (hun : st.hasArrived tid = false) :
    BarrierInv nThreads (barrierArrive st tid) := by
  unfold barrierArrive
  split
  · rename_i hlt
    refine ⟨hinv.pos, hlt, hinv.senseEq, ?_, ?_⟩
    · rw [hinv.countEq]
      exact (countP_set_true (List.finRange nThreads) (finRange_nodup nThreads)
        st.hasArrived (List.mem_finRange tid) hun).symm
    · intro i
      by_cases hi : i = tid
      · subst hi; simp
      · have hne : (i == tid) = false := beq_false_of_ne hi
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hinv.threadSync i
  · rename_i hge
    have hns : (!st.sense) = ((st.generation + 1) % 2 == 1) := by
      rw [hinv.senseEq]
      cases hmod : st.generation % 2 with
      | zero =>
          have h1 : (st.generation + 1) % 2 = 1 := by omega
          simp [h1]
      | succ k =>
          have hk : k = 0 := by omega
          subst hk
          have h0 : (st.generation + 1) % 2 = 0 := by omega
          simp [h0]
    refine ⟨hinv.pos, hinv.pos, hns, (countP_false_eq_zero _).symm, fun i => ?_⟩
    simp

/-- **Strict Generation Monotonicity (`barrierArrive_generation_monotone`)**:
`generation` NEVER decreases and advances by exact `+1` iff the last thread arrives! -/
theorem barrierArrive_generation_monotone {nThreads : Nat} {st : BarrierState nThreads}
    (hinv : BarrierInv nThreads st) (tid : Fin nThreads) :
    st.generation ≤ (barrierArrive st tid).generation ∧
    ((barrierArrive st tid).generation = st.generation + 1 ↔ st.arrived + 1 = nThreads) := by
  have hlt := hinv.arrivedLt
  unfold barrierArrive
  split
  · rename_i h
    dsimp only
    exact ⟨Nat.le_refl _, ⟨fun heq => by omega, fun heq => by omega⟩⟩
  · rename_i h
    dsimp only
    exact ⟨Nat.le_succ _, ⟨fun _ => by omega, fun _ => rfl⟩⟩

/-- **Sense-Reversal Separation (`barrier_sense_reversing`)**:
upon release (`st.arrived + 1 = nThreads`), the global sense flips (`st'.sense = !st.sense`),
`arrived` resets to `0`, and EVERY thread `i` wakes synchronized at `(st.generation + 1, !st.sense)`. -/
theorem barrier_sense_reversing {nThreads : Nat} {st : BarrierState nThreads}
    (hrel : st.arrived + 1 = nThreads) (tid : Fin nThreads) :
    let st' := barrierArrive st tid
    st'.generation = st.generation + 1 ∧
    st'.arrived = 0 ∧
    st'.sense = !st.sense ∧
    (∀ i : Fin nThreads, st'.hasArrived i = false ∧
      st'.threadPhase i = st.generation + 1 ∧ st'.threadSense i = !st.sense) := by
  have hnot : ¬ (st.arrived + 1 < nThreads) := by omega
  simp [barrierArrive, hnot]

/-- Execute a sequence of thread arrivals on a `BarrierState`. -/
def barrierRunArrivals {nThreads : Nat} :
    List (Fin nThreads) → BarrierState nThreads → BarrierState nThreads
  | [], st => st
  | t :: ts, st => barrierRunArrivals ts (barrierArrive st t)

/-- **Deadlock-Freedom & Single-Phase Progress Theorem (`barrier_no_deadlock_progress`)**:
1. From ANY valid barrier state `st`, there ALWAYS exists at least one unarrived thread
   `tid : Fin nThreads` able to make progress (`st.hasArrived tid = false`);
2. Arriving ANY nodup sequence `ts` of all remaining unarrived threads releases the barrier
   cleanly to `generation = st.generation + 1`, `arrived = 0`, `sense = !st.sense`,
   preserving `BarrierInv`! -/
theorem barrier_no_deadlock_progress {nThreads : Nat} {st : BarrierState nThreads}
    (hinv : BarrierInv nThreads st) :
    (∃ tid : Fin nThreads, st.hasArrived tid = false) ∧
    (∀ ts : List (Fin nThreads),
      ts.Nodup →
      (∀ t ∈ ts, st.hasArrived t = false) →
      ts.length = nThreads - st.arrived →
      let st' := barrierRunArrivals ts st
      BarrierInv nThreads st' ∧
      st'.generation = st.generation + 1 ∧
      st'.arrived = 0 ∧
      st'.sense = !st.sense) := by
  constructor
  · apply exists_unarrived_of_countP_lt
    rw [← hinv.countEq]
    exact hinv.arrivedLt
  · intro ts hnd hall hlen
    induction ts generalizing st with
    | nil =>
        have := hinv.arrivedLt
        simp at hlen
        omega
    | cons t rest ih =>
        rw [List.nodup_cons] at hnd
        have ht : st.hasArrived t = false := hall t (List.mem_cons_self ..)
        have hinv1 := barrierArrive_preserves_inv hinv ht
        cases rest with
        | nil =>
            have hrel : st.arrived + 1 = nThreads := by
              have := hinv.arrivedLt
              simp at hlen
              omega
            have hsr := barrier_sense_reversing hrel t
            exact ⟨hinv1, hsr.1, hsr.2.1, hsr.2.2.1⟩
        | cons t2 rest2 =>
            have hlt1 : st.arrived + 1 < nThreads := by
              simp at hlen; omega
            have hst1 : barrierArrive st t =
                { generation := st.generation
                  arrived := st.arrived + 1
                  sense := st.sense
                  threadPhase := fun i => if i == t then st.generation + 1 else st.threadPhase i
                  threadSense := fun i => if i == t then !st.sense else st.threadSense i
                  hasArrived := fun i => if i == t then true else st.hasArrived i } := by
              simp [barrierArrive, hlt1]
            have hall' : ∀ x ∈ (t2 :: rest2), (barrierArrive st t).hasArrived x = false := by
              intro x hx
              have hne : x ≠ t := fun he => hnd.1 (he ▸ hx)
              rw [hst1]
              simp [hne, hall x (List.mem_cons_of_mem _ hx)]
            have hlen' : (t2 :: rest2).length = nThreads - (barrierArrive st t).arrived := by
              rw [hst1]; simp at hlen ⊢; omega
            have hres := ih hinv1 hnd.2 hall' hlen'
            simpa [barrierRunArrivals, hst1] using hres

/-- **Multi-Phase Persistent Prover Barrier Completion (`barrier_multiPhase_completes`)**:
running `P` sequential phases (each with ANY permutation of all `nThreads` workers arriving at
the barrier) advances `generation` from `0` to `P` with zero thread respawn and `BarrierInv`
preserved after every phase! -/
theorem barrier_multiPhase_completes {nThreads : Nat} (hpos : 0 < nThreads)
    (phases : List (List (Fin nThreads)))
    (hphases : ∀ ts ∈ phases, ts.Nodup ∧ ts.length = nThreads) :
    let final := phases.foldl (fun st ts => barrierRunArrivals ts st) (BarrierState.init nThreads)
    BarrierInv nThreads final ∧ final.generation = phases.length ∧ final.arrived = 0 := by
  have hgo : ∀ (ps : List (List (Fin nThreads))) (st : BarrierState nThreads),
      BarrierInv nThreads st → st.arrived = 0 →
      (∀ ts ∈ ps, ts.Nodup ∧ ts.length = nThreads) →
      let fin := ps.foldl (fun s ts => barrierRunArrivals ts s) st
      BarrierInv nThreads fin ∧ fin.generation = st.generation + ps.length ∧ fin.arrived = 0 := by
    intro ps
    induction ps with
    | nil =>
        intro st hinv harr _
        exact ⟨hinv, by simp, harr⟩
    | cons ts rest ih =>
        intro st hinv harr hps
        have hts := hps ts (List.mem_cons_self ..)
        have hallFalse : ∀ t : Fin nThreads, st.hasArrived t = false := by
          intro t
          cases ht : st.hasArrived t with
          | false => rfl
          | true =>
              have hcnt := hinv.countEq
              rw [harr] at hcnt
              have hmem := List.mem_finRange t
              have hgt : 0 < (List.finRange nThreads).countP (fun i => st.hasArrived i) :=
                List.countP_pos_iff.mpr ⟨t, hmem, ht⟩
              omega
        obtain ⟨hinv1, hgen1, harr1, _⟩ :=
          (barrier_no_deadlock_progress hinv).2 ts hts.1 (fun t _ => hallFalse t) (by omega)
        have hres := ih (barrierRunArrivals ts st) hinv1 harr1
          (fun p hp => hps p (List.mem_cons_of_mem _ hp))
        simp only [List.foldl_cons, List.length_cons]
        exact ⟨hres.1, by rw [hres.2.1, hgen1]; omega, hres.2.2⟩
  have h := hgo phases (BarrierState.init nThreads) (barrierInit_inv hpos) rfl hphases
  simpa [BarrierState.init] using h

/-! ## 5. Prover Seccomp Filter (`proverSeccompBpf`) & Universal Soundness Proof -/

/-- 31-instruction classic-BPF seccomp filter for persistent multi-phase `ProverShell`:
- Requires `arch = AUDIT_ARCH_X86_64 (0xC000003E)`;
- Allows `exit (60)` and `exit_group (231)`;
- Allows `write (1)` ONLY when `fd ∈ {1, 2}`;
- Allows `clone (56)` ONLY when `flags = safeCloneFlags (0x00210F00)`;
- Allows `futex (202)` ONLY when `op ∈ {FUTEX_WAIT (0), FUTEX_WAKE (1), FUTEX_WAIT_PRIVATE (128), FUTEX_WAKE_PRIVATE (129)}`;
- Allows `madvise (28)` ONLY when `advice = MADV_HUGEPAGE (14)`;
- Kills the process (`SECCOMP_RET_KILL_PROCESS`) on EVERYTHING else — in particular,
  `getrandom (318)` and `openat (257)` are strictly KILLED post-confinement! -/
def proverSeccompBpf : BpfProgram :=
  [ -- 0..1: check arch == AUDIT_ARCH_X86_64
    ⟨bpfLdW,     0,  0, 4⟩,
    ⟨bpfJmpJeqK, 0, 27, auditArchX8664⟩,
    -- 2..4: load nr; allow exit (60) and exit_group (231)
    ⟨bpfLdW,     0,  0, 0⟩,
    ⟨bpfJmpJeqK, 26, 0, nrExit⟩,
    ⟨bpfJmpJeqK, 25, 0, nrExitGroup⟩,
    -- 5..10: write (1) restricted to fd ∈ {1, 2}
    ⟨bpfJmpJeqK, 0,  5, nrWrite⟩,
    ⟨bpfLdW,     0,  0, 20⟩,
    ⟨bpfJmpJeqK, 0, 21, 0⟩,
    ⟨bpfLdW,     0,  0, 16⟩,
    ⟨bpfJmpJeqK, 20, 0, 1⟩,
    ⟨bpfJmpJeqK, 19, 18, 2⟩,
    -- 11..15: clone (56) restricted to safeCloneFlags
    ⟨bpfJmpJeqK, 0,  4, nrClone⟩,
    ⟨bpfLdW,     0,  0, 20⟩,
    ⟨bpfJmpJeqK, 0, 15, 0⟩,
    ⟨bpfLdW,     0,  0, 16⟩,
    ⟨bpfJmpJeqK, 14, 13, safeCloneFlags⟩,
    -- 16..23: futex (202) restricted to WAIT(0), WAKE(1), WAIT_PRIVATE(128), WAKE_PRIVATE(129)
    ⟨bpfJmpJeqK, 0,  7, nrFutex⟩,
    ⟨bpfLdW,     0,  0, 28⟩,
    ⟨bpfJmpJeqK, 0, 10, 0⟩,
    ⟨bpfLdW,     0,  0, 24⟩,
    ⟨bpfJmpJeqK, 9,  0, futexWait⟩,
    ⟨bpfJmpJeqK, 8,  0, futexWake⟩,
    ⟨bpfJmpJeqK, 7,  0, futexWaitPrivate⟩,
    ⟨bpfJmpJeqK, 6,  5, futexWakePrivate⟩,
    -- 24..28: madvise (28) restricted strictly to advice == MADV_HUGEPAGE (14)
    ⟨bpfJmpJeqK, 0,  4, nrMadvise⟩,
    ⟨bpfLdW,     0,  0, 36⟩,
    ⟨bpfJmpJeqK, 0,  2, 0⟩,
    ⟨bpfLdW,     0,  0, 32⟩,
    ⟨bpfJmpJeqK, 1,  0, madvHugepage⟩,
    -- 29..30: KILL / ALLOW
    ⟨bpfRetK,    0,  0, seccompRetKillProcess⟩,
    ⟨bpfRetK,    0,  0, seccompRetAllow⟩
  ]

def proverSeccompFilter : List UInt8 :=
  proverSeccompBpf.encode

theorem proverSeccompBpf_length : proverSeccompBpf.length = 31 := rfl
theorem proverSeccompFilter_length : proverSeccompFilter.length = 248 := by
  simp [proverSeccompFilter, BpfProgram.encode_length, proverSeccompBpf_length]

theorem proverSeccompBpf_fitsEnc : ∀ ins ∈ proverSeccompBpf, ins.fitsEnc := by
  intro ins hmem
  simp only [proverSeccompBpf, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem proverSeccompFilter_decode :
    BpfProgram.decode proverSeccompFilter = some proverSeccompBpf :=
  BpfProgram.decode_encode proverSeccompBpf_fitsEnc

/-- Exact specification predicate of syscalls allowed post-confinement by `proverSeccompBpf`. -/
def ProverSeccompAllowed (inp : SeccompInput) : Prop :=
  inp.arch = auditArchX8664 ∧
  ( inp.nr = nrExit ∨
    inp.nr = nrExitGroup ∨
    (inp.nr = nrWrite ∧ inp.arg0Hi = 0 ∧ (inp.arg0Lo = 1 ∨ inp.arg0Lo = 2)) ∨
    (inp.nr = nrClone ∧ inp.arg0Hi = 0 ∧ inp.arg0Lo = safeCloneFlags) ∨
    (inp.nr = nrFutex ∧ inp.arg1Hi = 0 ∧
      (inp.arg1Lo = futexWait ∨ inp.arg1Lo = futexWake ∨
       inp.arg1Lo = futexWaitPrivate ∨ inp.arg1Lo = futexWakePrivate)) ∨
    (inp.nr = nrMadvise ∧ inp.arg2Hi = 0 ∧ inp.arg2Lo = madvHugepage) )

instance (inp : SeccompInput) : Decidable (ProverSeccompAllowed inp) := by
  unfold ProverSeccompAllowed; infer_instance

private theorem pEval_ldW (inp : SeccompInput) {fuel pc acc k : Nat}
    (hget : proverSeccompBpf[pc]? = some ⟨bpfLdW, 0, 0, k⟩) :
    evalBpfInput proverSeccompBpf inp (fuel + 1) pc acc =
      evalBpfInput proverSeccompBpf inp fuel (pc + 1)
        (if k == 0 then inp.nr
         else if k == 4 then inp.arch
         else if k == 16 then inp.arg0Lo
         else if k == 20 then inp.arg0Hi
         else if k == 24 then inp.arg1Lo
         else if k == 28 then inp.arg1Hi
         else if k == 32 then inp.arg2Lo
         else if k == 36 then inp.arg2Hi
         else 0) := by
  simp [evalBpfInput, hget]

private theorem pEval_jeq_eq (inp : SeccompInput) {fuel pc acc jt jf k : Nat}
    (hget : proverSeccompBpf[pc]? = some ⟨bpfJmpJeqK, jt, jf, k⟩) (heq : acc = k) :
    evalBpfInput proverSeccompBpf inp (fuel + 1) pc acc =
      evalBpfInput proverSeccompBpf inp fuel (pc + 1 + jt) acc := by
  simp [evalBpfInput, hget, bpfJmpJeqK, bpfLdW, heq]

private theorem pEval_jeq_ne (inp : SeccompInput) {fuel pc acc jt jf k : Nat}
    (hget : proverSeccompBpf[pc]? = some ⟨bpfJmpJeqK, jt, jf, k⟩) (hne : acc ≠ k) :
    evalBpfInput proverSeccompBpf inp (fuel + 1) pc acc =
      evalBpfInput proverSeccompBpf inp fuel (pc + 1 + jf) acc := by
  simp [evalBpfInput, hget, bpfJmpJeqK, bpfLdW, hne]

private theorem pEval_ret (inp : SeccompInput) {fuel pc acc k : Nat}
    (hget : proverSeccompBpf[pc]? = some ⟨bpfRetK, 0, 0, k⟩) :
    evalBpfInput proverSeccompBpf inp (fuel + 1) pc acc = some k := by
  simp [evalBpfInput, hget, bpfRetK, bpfLdW, bpfJmpJeqK]

/-- **Exact Universal Soundness of `proverSeccompBpf`**:
allows iff `ProverSeccompAllowed inp`, kills the process (`SECCOMP_RET_KILL_PROCESS`) otherwise. -/
theorem proverSeccompBpf_sound (inp : SeccompInput) :
    evalSeccomp proverSeccompBpf inp =
      if ProverSeccompAllowed inp then some seccompRetAllow
      else some seccompRetKillProcess := by
  unfold evalSeccomp ProverSeccompAllowed
  rw [show proverSeccompBpf.length + 1 = 32 from rfl]
  rw [pEval_ldW _ (pc := 0) (k := 4) rfl]
  simp only [show (4 == 0) = false from rfl, show (4 == 4) = true from rfl, ↓reduceIte, Bool.false_eq_true]
  by_cases harch : inp.arch = auditArchX8664
  · rw [pEval_jeq_eq _ (pc := 1) (jt := 0) (jf := 27) (k := auditArchX8664) rfl harch]
    rw [pEval_ldW _ (pc := 2) (k := 0) rfl]
    simp only [show (0 == 0) = true from rfl, ↓reduceIte]
    by_cases hexit : inp.nr = nrExit
    · rw [pEval_jeq_eq _ (pc := 3) (jt := 26) (jf := 0) (k := nrExit) rfl hexit]
      rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hexit]
    · rw [pEval_jeq_ne _ (pc := 3) (jt := 26) (jf := 0) (k := nrExit) rfl hexit]
      by_cases hegrp : inp.nr = nrExitGroup
      · rw [pEval_jeq_eq _ (pc := 4) (jt := 25) (jf := 0) (k := nrExitGroup) rfl hegrp]
        rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hegrp]
      · rw [pEval_jeq_ne _ (pc := 4) (jt := 25) (jf := 0) (k := nrExitGroup) rfl hegrp]
        by_cases hwr : inp.nr = nrWrite
        · rw [pEval_jeq_eq _ (pc := 5) (jt := 0) (jf := 5) (k := nrWrite) rfl hwr]
          rw [pEval_ldW _ (pc := 6) (k := 20) rfl]
          simp only [show (20 == 0) = false from rfl, show (20 == 4) = false from rfl,
            show (20 == 16) = false from rfl, show (20 == 20) = true from rfl,
            Bool.false_eq_true, ↓reduceIte]
          by_cases ha0h : inp.arg0Hi = 0
          · rw [pEval_jeq_eq _ (pc := 7) (jt := 0) (jf := 21) (k := 0) rfl ha0h]
            rw [pEval_ldW _ (pc := 8) (k := 16) rfl]
            simp only [show (16 == 0) = false from rfl, show (16 == 4) = false from rfl,
              show (16 == 16) = true from rfl, Bool.false_eq_true, ↓reduceIte]
            by_cases ha01 : inp.arg0Lo = 1
            · rw [pEval_jeq_eq _ (pc := 9) (jt := 20) (jf := 0) (k := 1) rfl ha01]
              rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hwr, ha0h, ha01]
            · rw [pEval_jeq_ne _ (pc := 9) (jt := 20) (jf := 0) (k := 1) rfl ha01]
              by_cases ha02 : inp.arg0Lo = 2
              · rw [pEval_jeq_eq _ (pc := 10) (jt := 19) (jf := 18) (k := 2) rfl ha02]
                rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hwr, ha0h, ha02]
              · rw [pEval_jeq_ne _ (pc := 10) (jt := 19) (jf := 18) (k := 2) rfl ha02]
                rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                have hnc : inp.nr ≠ nrClone := by rw [hwr]; decide
                have hnf : inp.nr ≠ nrFutex := by rw [hwr]; decide
                have hnm : inp.nr ≠ nrMadvise := by rw [hwr]; decide
                simp [hexit, hegrp, ha01, ha02, hnc, hnf, hnm]
          · rw [pEval_jeq_ne _ (pc := 7) (jt := 0) (jf := 21) (k := 0) rfl ha0h]
            rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
            have hnc : inp.nr ≠ nrClone := by rw [hwr]; decide
            have hnf : inp.nr ≠ nrFutex := by rw [hwr]; decide
            have hnm : inp.nr ≠ nrMadvise := by rw [hwr]; decide
            simp [hexit, hegrp, ha0h, hnc, hnf, hnm]
        · rw [pEval_jeq_ne _ (pc := 5) (jt := 0) (jf := 5) (k := nrWrite) rfl hwr]
          by_cases hcl : inp.nr = nrClone
          · rw [pEval_jeq_eq _ (pc := 11) (jt := 0) (jf := 4) (k := nrClone) rfl hcl]
            rw [pEval_ldW _ (pc := 12) (k := 20) rfl]
            simp only [show (20 == 0) = false from rfl, show (20 == 4) = false from rfl,
              show (20 == 16) = false from rfl, show (20 == 20) = true from rfl,
              Bool.false_eq_true, ↓reduceIte]
            by_cases ha0h : inp.arg0Hi = 0
            · rw [pEval_jeq_eq _ (pc := 13) (jt := 0) (jf := 15) (k := 0) rfl ha0h]
              rw [pEval_ldW _ (pc := 14) (k := 16) rfl]
              simp only [show (16 == 0) = false from rfl, show (16 == 4) = false from rfl,
                show (16 == 16) = true from rfl, Bool.false_eq_true, ↓reduceIte]
              by_cases ha0f : inp.arg0Lo = safeCloneFlags
              · rw [pEval_jeq_eq _ (pc := 15) (jt := 14) (jf := 13) (k := safeCloneFlags) rfl ha0f]
                rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hcl, ha0h, ha0f]
              · rw [pEval_jeq_ne _ (pc := 15) (jt := 14) (jf := 13) (k := safeCloneFlags) rfl ha0f]
                rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                have hnf : inp.nr ≠ nrFutex := by rw [hcl]; decide
                have hnm : inp.nr ≠ nrMadvise := by rw [hcl]; decide
                simp [hexit, hegrp, hwr, ha0f, hnf, hnm]
            · rw [pEval_jeq_ne _ (pc := 13) (jt := 0) (jf := 15) (k := 0) rfl ha0h]
              rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
              have hnf : inp.nr ≠ nrFutex := by rw [hcl]; decide
              have hnm : inp.nr ≠ nrMadvise := by rw [hcl]; decide
              simp [hexit, hegrp, hwr, ha0h, hnf, hnm]
          · rw [pEval_jeq_ne _ (pc := 11) (jt := 0) (jf := 4) (k := nrClone) rfl hcl]
            by_cases hfu : inp.nr = nrFutex
            · rw [pEval_jeq_eq _ (pc := 16) (jt := 0) (jf := 7) (k := nrFutex) rfl hfu]
              rw [pEval_ldW _ (pc := 17) (k := 28) rfl]
              simp only [show (28 == 0) = false from rfl, show (28 == 4) = false from rfl,
                show (28 == 16) = false from rfl, show (28 == 20) = false from rfl,
                show (28 == 24) = false from rfl, show (28 == 28) = true from rfl,
                Bool.false_eq_true, ↓reduceIte]
              by_cases ha1h : inp.arg1Hi = 0
              · rw [pEval_jeq_eq _ (pc := 18) (jt := 0) (jf := 10) (k := 0) rfl ha1h]
                rw [pEval_ldW _ (pc := 19) (k := 24) rfl]
                simp only [show (24 == 0) = false from rfl, show (24 == 4) = false from rfl,
                  show (24 == 16) = false from rfl, show (24 == 20) = false from rfl,
                  show (24 == 24) = true from rfl, Bool.false_eq_true, ↓reduceIte]
                by_cases ha10 : inp.arg1Lo = futexWait
                · rw [pEval_jeq_eq _ (pc := 20) (jt := 9) (jf := 0) (k := futexWait) rfl ha10]
                  rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hfu, ha1h, ha10]
                · rw [pEval_jeq_ne _ (pc := 20) (jt := 9) (jf := 0) (k := futexWait) rfl ha10]
                  by_cases ha11 : inp.arg1Lo = futexWake
                  · rw [pEval_jeq_eq _ (pc := 21) (jt := 8) (jf := 0) (k := futexWake) rfl ha11]
                    rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hfu, ha1h, ha11]
                  · rw [pEval_jeq_ne _ (pc := 21) (jt := 8) (jf := 0) (k := futexWake) rfl ha11]
                    by_cases ha1wp : inp.arg1Lo = futexWaitPrivate
                    · rw [pEval_jeq_eq _ (pc := 22) (jt := 7) (jf := 0) (k := futexWaitPrivate) rfl ha1wp]
                      rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hfu, ha1h, ha1wp]
                    · rw [pEval_jeq_ne _ (pc := 22) (jt := 7) (jf := 0) (k := futexWaitPrivate) rfl ha1wp]
                      by_cases ha1kp : inp.arg1Lo = futexWakePrivate
                      · rw [pEval_jeq_eq _ (pc := 23) (jt := 6) (jf := 5) (k := futexWakePrivate) rfl ha1kp]
                        rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hfu, ha1h, ha1kp]
                      · rw [pEval_jeq_ne _ (pc := 23) (jt := 6) (jf := 5) (k := futexWakePrivate) rfl ha1kp]
                        rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                        have hnm : inp.nr ≠ nrMadvise := by rw [hfu]; decide
                        simp [hexit, hegrp, hwr, hcl, ha10, ha11, ha1wp, ha1kp, hnm]
              · rw [pEval_jeq_ne _ (pc := 18) (jt := 0) (jf := 10) (k := 0) rfl ha1h]
                rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                have hnm : inp.nr ≠ nrMadvise := by rw [hfu]; decide
                simp [hexit, hegrp, hwr, hcl, ha1h, hnm]
            · rw [pEval_jeq_ne _ (pc := 16) (jt := 0) (jf := 7) (k := nrFutex) rfl hfu]
              by_cases hma : inp.nr = nrMadvise
              · rw [pEval_jeq_eq _ (pc := 24) (jt := 0) (jf := 4) (k := nrMadvise) rfl hma]
                rw [pEval_ldW _ (pc := 25) (k := 36) rfl]
                simp only [show (36 == 0) = false from rfl, show (36 == 4) = false from rfl,
                  show (36 == 16) = false from rfl, show (36 == 20) = false from rfl,
                  show (36 == 24) = false from rfl, show (36 == 28) = false from rfl,
                  show (36 == 32) = false from rfl, show (36 == 36) = true from rfl,
                  Bool.false_eq_true, ↓reduceIte]
                by_cases ha2h : inp.arg2Hi = 0
                · rw [pEval_jeq_eq _ (pc := 26) (jt := 0) (jf := 2) (k := 0) rfl ha2h]
                  rw [pEval_ldW _ (pc := 27) (k := 32) rfl]
                  simp only [show (32 == 0) = false from rfl, show (32 == 4) = false from rfl,
                    show (32 == 16) = false from rfl, show (32 == 20) = false from rfl,
                    show (32 == 24) = false from rfl, show (32 == 28) = false from rfl,
                    show (32 == 32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
                  by_cases ha2m : inp.arg2Lo = madvHugepage
                  · rw [pEval_jeq_eq _ (pc := 28) (jt := 1) (jf := 0) (k := madvHugepage) rfl ha2m]
                    rw [pEval_ret _ (pc := 30) (k := seccompRetAllow) rfl]; simp [harch, hma, ha2h, ha2m]
                  · rw [pEval_jeq_ne _ (pc := 28) (jt := 1) (jf := 0) (k := madvHugepage) rfl ha2m]
                    rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                    simp [hexit, hegrp, hwr, hcl, hfu, ha2m]
                · rw [pEval_jeq_ne _ (pc := 26) (jt := 0) (jf := 2) (k := 0) rfl ha2h]
                  rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                  simp [hexit, hegrp, hwr, hcl, hfu, ha2h]
              · rw [pEval_jeq_ne _ (pc := 24) (jt := 0) (jf := 4) (k := nrMadvise) rfl hma]
                rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]
                simp [hexit, hegrp, hwr, hcl, hfu, hma]
  · rw [pEval_jeq_ne _ (pc := 1) (jt := 0) (jf := 27) (k := auditArchX8664) rfl harch]
    rw [pEval_ret _ (pc := 29) (k := seccompRetKillProcess) rfl]; simp [harch]

/-- Post-confinement `getrandom (318)` is unconditionally killed by `proverSeccompBpf`. -/
theorem proverSeccompBpf_kills_getrandom (a0l a0h a1l a1h a2l a2h : Nat) :
    evalSeccomp proverSeccompBpf
      { arch := auditArchX8664, nr := nrGetrandom,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess := by
  rw [proverSeccompBpf_sound]
  have hnot : ¬ ProverSeccompAllowed
      { arch := auditArchX8664, nr := nrGetrandom,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } := by
    intro ⟨_, h⟩
    rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  simp [hnot]

/-- Post-confinement `openat (257)` is unconditionally killed by `proverSeccompBpf`. -/
theorem proverSeccompBpf_kills_openat (a0l a0h a1l a1h a2l a2h : Nat) :
    evalSeccomp proverSeccompBpf
      { arch := auditArchX8664, nr := nrOpenat,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess := by
  rw [proverSeccompBpf_sound]
  have hnot : ¬ ProverSeccompAllowed
      { arch := auditArchX8664, nr := nrOpenat,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } := by
    intro ⟨_, h⟩
    rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  simp [hnot]

/-! ## 6. Read-Only Prover Shell Data & Complete Typed x86-64 `proverShell` Program -/

/-- Diagnostics written to `stderr` on fail-closed exit. -/
inductive ProverMessage where
  | count | numeral | threads | heap | stack | overflow | trap | abi | notValue
  | confine | cloneErr | futexErr | seedErr
  deriving BEq, DecidableEq, Repr, Inhabited

def ProverMessage.all : List ProverMessage :=
  [.count, .numeral, .threads, .heap, .stack, .overflow, .trap, .abi, .notValue,
   .confine, .cloneErr, .futexErr, .seedErr]

def ProverMessage.text (arity : Nat) : ProverMessage → String
  | .count =>
      let nArgs := arity - 1
      s!"ixcc-prover: expected {nArgs} arguments (<nThreads> plus {nArgs - 1} worker args)\n"
  | .numeral => "ixcc-prover: an argument is not a decimal natural number\n"
  | .threads => "ixcc-prover: thread count out of range (must be 1..maxThreads)\n"
  | .heap => "ixcc-prover: worker heap exhausted\n"
  | .stack => "ixcc-prover: worker stack exhausted\n"
  | .overflow => "ixcc-prover: numeric overflow\n"
  | .trap => "ixcc-prover: worker trap\n"
  | .abi => "ixcc-prover: worker ABI violation\n"
  | .notValue => "ixcc-prover: worker result is not a Nat value\n"
  | .confine => "ixcc-prover: cannot confine process with seccomp\n"
  | .cloneErr => "ixcc-prover: clone(2) failed\n"
  | .futexErr => "ixcc-prover: futex(2) failed\n"
  | .seedErr => "ixcc-prover: pre-seccomp getrandom(2) failed\n"

def ProverMessage.status : ProverMessage → Nat
  | .count => 2
  | .numeral => 3
  | .threads => 4
  | .heap => 65
  | .stack => 66
  | .overflow => 67
  | .trap => 68
  | .abi => 70
  | .notValue => 71
  | .confine => 75
  | .cloneErr => 76
  | .futexErr => 77
  | .seedErr => 78

/-- Fixed 64-byte KAT seed payload embedded in read-only shell data (`BLAKE2b-512("ix/v7zk/seedmix\0", s)`
when `deterministicSeed? = some s`, or 64 zero bytes in OS entropy mode). -/
def katSeedPayload (det? : Option ByteArray) : List UInt8 :=
  match det? with
  | some s => (deriveProverSeedBytes (some s) ByteArray.empty ByteArray.empty).toList
  | none => List.replicate 64 0

private theorem prover_byteArray_toList_loop (bs : ByteArray) :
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
      rw [ite_eq_left hi, prover_byteArray_toList_loop bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem prover_byteArray_toList_length (bs : ByteArray) : bs.toList.length = bs.size := by
  have heq : bs.toList = bs.data.toList := by
    unfold ByteArray.toList
    rw [prover_byteArray_toList_loop bs bs.size 0 [] (by omega)]
    simp
  rw [heq, Array.length_toList]; rfl

theorem katSeedPayload_length (det? : Option ByteArray) : (katSeedPayload det?).length = 64 := by
  cases det? with
  | none => rfl
  | some s =>
      unfold katSeedPayload
      rw [prover_byteArray_toList_length]
      exact deriveProverSeedBytes_size (some s) ByteArray.empty ByteArray.empty ByteArray.empty

/-- Precomputed 16-qword (`128`-byte) `BLAKE2b-512("ix/v7zk/seedmix\0")` initial compression
vector for 48-byte (`AT_RANDOM(16 B) || getrandom(32 B)`) final single-block mixing:
- Qwords `0..7`: `h0 = initState512 ByteArray.empty seedMixPersonal`;
- Qwords `8..15`: `v_init[8..15]` from `initCompressState h0 48 0 true`. -/
def seedMixInitBytes : List UInt8 :=
  let h0 := initState512 ByteArray.empty seedMixPersonal
  let s0 := initCompressState h0 48 0 true
  let words : List UInt64 :=
    [s0.v0, s0.v1, s0.v2, s0.v3, s0.v4, s0.v5, s0.v6, s0.v7,
     s0.v8, s0.v9, s0.v10, s0.v11, s0.v12, s0.v13, s0.v14, s0.v15]
  words.flatMap fun w => le64 w.toNat

theorem seedMixInitBytes_length : seedMixInitBytes.length = 128 := by decide +kernel

/-- RFC 7693 §2.7 `SIGMA[r % 10]` word indices scaled by `8` (byte offsets into `m[0..15]`)
for all 12 rounds (`192` bytes = `12 * 16`). -/
def seedMixSigmaByteOffs : List UInt8 :=
  let row (r : Nat) : List Nat :=
    match r % 10 with
    | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    | 1 => [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
    | 2 => [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]
    | 3 => [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]
    | 4 => [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]
    | 5 => [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]
    | 6 => [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
    | 7 => [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
    | 8 => [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]
    | _ => [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
  (List.range 12).flatMap fun r => (row r).map fun idx => UInt8.ofNat (8 * idx)

theorem seedMixSigmaByteOffs_length : seedMixSigmaByteOffs.length = 192 := by decide +kernel

/-- Quarter-round `v[a, b, c, d]` byte offsets (`8 * idx`) for the 8 quarter-rounds per
BLAKE2b-512 round (`4` column + `4` diagonal, `32` bytes total). -/
def seedMixGIdxByteOffs : List UInt8 :=
  ([ 0,  4,  8, 12,   1,  5,  9, 13,   2,  6, 10, 14,   3,  7, 11, 15,
     0,  5, 10, 15,   1,  6, 11, 12,   2,  7,  8, 13,   3,  4,  9, 14 ] : List Nat).map
    fun idx => UInt8.ofNat (8 * idx)

theorem seedMixGIdxByteOffs_length : seedMixGIdxByteOffs.length = 32 := rfl

/-- Read-only prover shell data at `addr`:
1. 31-instruction `proverSeccompFilter` (`248` bytes);
2. `struct sock_fprog` (`16` bytes);
3. 4-byte LE `defaultMxcsr` (`0x00001F80`);
4. 64-byte deterministic KAT seed block (`katSeedPayload det?`);
5. 128-byte `BLAKE2b-512("ix/v7zk/seedmix\0")` init vector (`seedMixInitBytes`);
6. 192-byte `SIGMA` byte-offset schedule (`seedMixSigmaByteOffs`);
7. 32-byte quarter-round `v`-index byte-offset table (`seedMixGIdxByteOffs`);
8. Error diagnostic strings (`ProverMessage.all`). -/
@[irreducible]
def proverDataBytes (arity : Nat) (det? : Option ByteArray) (addr : Nat) : ByteArray :=
  ⟨(proverSeccompFilter ++ le16 proverSeccompBpf.length ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    le32 defaultMxcsr ++ katSeedPayload det? ++
    seedMixInitBytes ++ seedMixSigmaByteOffs ++ seedMixGIdxByteOffs ++
    (ProverMessage.all.flatMap fun (m : ProverMessage) => (m.text arity).toUTF8.toList)).toArray⟩

def proverFprogAddr (addr : Nat) : Nat :=
  addr + 8 * proverSeccompBpf.length

def proverMxcsrAddr (addr : Nat) : Nat :=
  proverFprogAddr addr + 16

def proverKatSeedAddr (addr : Nat) : Nat :=
  proverMxcsrAddr addr + 4

def proverSeedMixInitAddr (addr : Nat) : Nat :=
  proverKatSeedAddr addr + 64

def proverSeedMixSigmaAddr (addr : Nat) : Nat :=
  proverSeedMixInitAddr addr + 128

def proverSeedMixGIdxAddr (addr : Nat) : Nat :=
  proverSeedMixSigmaAddr addr + 192

def proverMessageAt (arity addr : Nat) (m : ProverMessage) : Nat × Nat :=
  let before := ProverMessage.all.takeWhile (· != m)
  (proverSeedMixGIdxAddr addr + 32 +
    (before.map fun (m' : ProverMessage) => (m'.text arity).utf8ByteSize).sum,
   (m.text arity).utf8ByteSize)

/-- Specification for one certified persistent multi-phase `ProverShell` executable. -/
structure ProverShellSpec where
  arity : Nat
  root : String
  reduce : ReduceOp := .sum
  config : ProverShellConfig := {}
  data : Nat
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
private def imulR (d s : GPR) : Shell.Instr := ins (X86.Instr.imul .w64 d s)
private def shlI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def shrI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def rorI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .ror, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def andI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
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

/-! ## Block Numbers for `proverShell` (97 blocks) -/

namespace PB
-- Pre-seccomp phase (blocks 0..12): ldmxcsr -> AT_RANDOM/getrandom + in-place BLAKE2b-512 seedmix (or KAT) -> prctl -> seccomp
def start := 0
def seedAuxvInit := 1
def seedEnvLoop := 2
def seedAuxvLoop := 3
def seedAuxvCheck := 4
def seedAuxvCopy := 5
def seedGetrandom := 6
def seedMixInit := 7
def seedMixLoop := 8
def seedMixFin := 9
def seedKatCopy := 10
def prctl := 11
def seccomp := 12
-- Post-confinement setup & madvise (blocks 13..24)
def args := 13
def madviseArenaCheck := 14
def madviseArenaSys := 15
def madviseSharedCheck := 16
def madviseSharedSys := 17
def loopInit := 18
def loopHead := 19
def parseArg := 20
def parseErr := 21
def storeArg := 22
def checkThreads := 23
def checkThreadsHi := 24
-- Worker spawn & execution (blocks 25..40); export call order: start(0), workerRun(31), workerCallRoot(33), workerCallInit(40)
def spawnInit := 25
def spawnHead := 26
def spawnOne := 27
def spawnCheck := 28
def spawnNext := 29
def parentEntry := 30
def workerRun := 31
def workerInitBack := 32
def workerCallRoot := 33
def workerRootBack := 34
def workerResult := 35
def workerStore := 36
def workerAbiErr := 37
def workerStatusErr := 38
def workerNotVal := 39
def workerCallInit := 40
-- Exit, join, reduce, output (decimalNat | rawBytesSlice), zeroizeExit (blocks 41..96)
def workerDone := 41
def threadExit := 42
def joinInit := 43
def joinHead := 44
def joinSlot := 45
def joinWait := 46
def joinFutex := 47
def joinFutexEagain := 48
def joinFutexEintr := 49
def joinNext := 50
def reduceInit := 51
def reduceHead := 52
def reduceStep := 53
def reduceCombine := 54
def render := 55
def digit := 56
def output := 57
def outputRaw := 58
def zeroizeExit := 59
def exitGroup := 60
def write := 61
def writeSys := 62
def writeAdv := 63
def writeStep := 64
def writeRet := 65
def writeErr := 66
def parse := 67
def parseLoop := 68
def parseDigit := 69
def parseMul := 70
def parseOvf1 := 71
def parseAdd := 72
def parseOvf2 := 73
def parseNext := 74
def parseDone := 75
def parseBad := 76
def fail := 77
def fail2 := 78
def fail3 := 79
def fail4 := 80
def fail70 := 81
def fail71 := 82
def report := 83
def message (m : ProverMessage) : Nat := 84 + (ProverMessage.all.takeWhile (· != m)).length
end PB

private def proverMessageBlock (s : ProverShellSpec) (m : ProverMessage) : Shell.Block :=
  let (a, n) := proverMessageAt s.arity s.data m
  blk #[movI .rsi a, movI .rdx n, movI .r15 m.status] (jump PB.report)

/-- Pre-seccomp `BLAKE2b-512("ix/v7zk/seedmix\0")` initialization (`PB.seedMixInit`):
copies `[ctrlBase + 48 .. +96)` (`AT_RANDOM(16 B) || getrandom(32 B)`) into scratch
`m[0..5]` (`ctrlBase + 256..+304`), zeroes `m[6..15]` (`+304..+384`), initializes `v[0..15]`
(`+384..+512`) from `seedMixInitBytes`, and sets up loop registers `(r14, r13, r11, r12)`
while preserving `r15` (initial Linux `rsp`) and `rsp` untouched. -/
def seedMixInitInstrs (dataAddr : Nat) : Array Shell.Instr :=
  #[movI .r14 ctrlBase,
    -- Copy AT_RANDOM(16 B) || getrandom(32 B) from [ctrlBase+48..+96) to m[0..5] at [ctrlBase+256..+304)
    ld .rax (addr .r14 (proverSeedOff + 0)),  st (addr .r14 (proverSeedScratchOff + 0))  .rax,
    ld .rax (addr .r14 (proverSeedOff + 8)),  st (addr .r14 (proverSeedScratchOff + 8))  .rax,
    ld .rax (addr .r14 (proverSeedOff + 16)), st (addr .r14 (proverSeedScratchOff + 16)) .rax,
    ld .rax (addr .r14 (proverSeedOff + 24)), st (addr .r14 (proverSeedScratchOff + 24)) .rax,
    ld .rax (addr .r14 (proverSeedOff + 32)), st (addr .r14 (proverSeedScratchOff + 32)) .rax,
    ld .rax (addr .r14 (proverSeedOff + 40)), st (addr .r14 (proverSeedScratchOff + 40)) .rax,
    -- Zero m[6..15] at [ctrlBase+304..+384)
    movI .rax 0,
    st (addr .r14 (proverSeedScratchOff + 48))  .rax, st (addr .r14 (proverSeedScratchOff + 56))  .rax,
    st (addr .r14 (proverSeedScratchOff + 64))  .rax, st (addr .r14 (proverSeedScratchOff + 72))  .rax,
    st (addr .r14 (proverSeedScratchOff + 80))  .rax, st (addr .r14 (proverSeedScratchOff + 88))  .rax,
    st (addr .r14 (proverSeedScratchOff + 96))  .rax, st (addr .r14 (proverSeedScratchOff + 104)) .rax,
    st (addr .r14 (proverSeedScratchOff + 112)) .rax, st (addr .r14 (proverSeedScratchOff + 120)) .rax,
    -- Initialize v[0..15] at [ctrlBase+384..+512) from seedMixInitBytes
    movI .rsi (proverSeedMixInitAddr dataAddr),
    ld .rax (addr .rsi 0),   st (addr .r14 (proverSeedScratchOff + 128)) .rax,
    ld .rax (addr .rsi 8),   st (addr .r14 (proverSeedScratchOff + 136)) .rax,
    ld .rax (addr .rsi 16),  st (addr .r14 (proverSeedScratchOff + 144)) .rax,
    ld .rax (addr .rsi 24),  st (addr .r14 (proverSeedScratchOff + 152)) .rax,
    ld .rax (addr .rsi 32),  st (addr .r14 (proverSeedScratchOff + 160)) .rax,
    ld .rax (addr .rsi 40),  st (addr .r14 (proverSeedScratchOff + 168)) .rax,
    ld .rax (addr .rsi 48),  st (addr .r14 (proverSeedScratchOff + 176)) .rax,
    ld .rax (addr .rsi 56),  st (addr .r14 (proverSeedScratchOff + 184)) .rax,
    ld .rax (addr .rsi 64),  st (addr .r14 (proverSeedScratchOff + 192)) .rax,
    ld .rax (addr .rsi 72),  st (addr .r14 (proverSeedScratchOff + 200)) .rax,
    ld .rax (addr .rsi 80),  st (addr .r14 (proverSeedScratchOff + 208)) .rax,
    ld .rax (addr .rsi 88),  st (addr .r14 (proverSeedScratchOff + 216)) .rax,
    ld .rax (addr .rsi 96),  st (addr .r14 (proverSeedScratchOff + 224)) .rax,
    ld .rax (addr .rsi 104), st (addr .r14 (proverSeedScratchOff + 232)) .rax,
    ld .rax (addr .rsi 112), st (addr .r14 (proverSeedScratchOff + 240)) .rax,
    ld .rax (addr .rsi 120), st (addr .r14 (proverSeedScratchOff + 248)) .rax,
    -- Set up loop registers (preserving r15 and rsp untouched)
    movI .r14 (ctrlBase + proverSeedScratchOff),
    movI .r13 (proverSeedMixSigmaAddr dataAddr),
    movI .r11 (proverSeedMixGIdxAddr dataAddr),
    movI .r12 0]

/-- Single RFC 7693 §3.1 quarter-round loop body (`PB.seedMixLoop`, 96 iterations = 12 rounds × 8 G):
zero stack touches, preserves `r15` untouched. -/
def seedMixLoopInstrs : Array Shell.Instr :=
  #[-- Load message words x = m[sigma[2k]], y = m[sigma[2k+1]]
    ld8 .rdi (addr .r13 0),
    ld8 .rsi (addr .r13 1),
    ld .rdi (addr .r14 0 (some .rdi) .one),
    ld .rsi (addr .r14 0 (some .rsi) .one),
    -- Load quarter-round byte offsets (ia, ib, ic, id) from gIdx[4 * (k % 8)]
    movR .rbp .r12,
    andI .rbp 7,
    shlI .rbp 2,
    ld8 .r8  (addr .r11 0 (some .rbp) .one),
    ld8 .r9  (addr .r11 1 (some .rbp) .one),
    ld8 .r10 (addr .r11 2 (some .rbp) .one),
    ld8 .rbp (addr .r11 3 (some .rbp) .one),
    -- Load (a, b, c, d) from v[ia, ib, ic, id]
    ld .rax (addr .r14 128 (some .r8)  .one),
    ld .rbx (addr .r14 128 (some .r9)  .one),
    ld .rcx (addr .r14 128 (some .r10) .one),
    ld .rdx (addr .r14 128 (some .rbp) .one),
    -- RFC 7693 §3.1 G(a, b, c, d, x, y)
    addR .rax .rbx, addR .rax .rdi, xorR .rdx .rax, rorI .rdx 32,
    addR .rcx .rdx, xorR .rbx .rcx, rorI .rbx 24,
    addR .rax .rbx, addR .rax .rsi, xorR .rdx .rax, rorI .rdx 16,
    addR .rcx .rdx, xorR .rbx .rcx, rorI .rbx 63,
    -- Store updated (a, b, c, d) back to v[ia, ib, ic, id]
    st (addr .r14 128 (some .r8)  .one) .rax,
    st (addr .r14 128 (some .r9)  .one) .rbx,
    st (addr .r14 128 (some .r10) .one) .rcx,
    st (addr .r14 128 (some .rbp) .one) .rdx,
    -- Advance sigma pointer (+2 B) and iteration counter (+1)
    addI .r13 2,
    addI .r12 1]

/-- Pre-seccomp `BLAKE2b-512("ix/v7zk/seedmix\0")` finalization (`PB.seedMixFin`):
writes the full 64-byte uniform digest `h0[i] ^ v[i] ^ v[i+8]` into `[ctrlBase + 48 .. +112)`
and zeroizes all 256 scratch bytes `[ctrlBase + 256 .. +512)` before `PB.prctl`, preserving `r15`. -/
def seedMixFinInstrs (dataAddr : Nat) : Array Shell.Instr :=
  #[movI .r14 ctrlBase, movI .rsi (proverSeedMixInitAddr dataAddr),
    -- Finalize out[i] = h0[i] ^ v[i] ^ v[i+8] into [ctrlBase+48..+112)
    ld .rax (addr .rsi 0),  ld .rcx (addr .r14 (proverSeedScratchOff + 128)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 192)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 0))  .rax,
    ld .rax (addr .rsi 8),  ld .rcx (addr .r14 (proverSeedScratchOff + 136)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 200)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 8))  .rax,
    ld .rax (addr .rsi 16), ld .rcx (addr .r14 (proverSeedScratchOff + 144)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 208)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 16)) .rax,
    ld .rax (addr .rsi 24), ld .rcx (addr .r14 (proverSeedScratchOff + 152)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 216)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 24)) .rax,
    ld .rax (addr .rsi 32), ld .rcx (addr .r14 (proverSeedScratchOff + 160)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 224)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 32)) .rax,
    ld .rax (addr .rsi 40), ld .rcx (addr .r14 (proverSeedScratchOff + 168)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 232)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 40)) .rax,
    ld .rax (addr .rsi 48), ld .rcx (addr .r14 (proverSeedScratchOff + 176)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 240)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 48)) .rax,
    ld .rax (addr .rsi 56), ld .rcx (addr .r14 (proverSeedScratchOff + 184)), xorR .rax .rcx, ld .rcx (addr .r14 (proverSeedScratchOff + 248)), xorR .rax .rcx, st (addr .r14 (proverSeedOff + 56)) .rax,
    -- Zeroize all 256 scratch bytes [ctrlBase+256..+512)
    movI .rax 0,
    st (addr .r14 (proverSeedScratchOff + 0))   .rax, st (addr .r14 (proverSeedScratchOff + 8))   .rax,
    st (addr .r14 (proverSeedScratchOff + 16))  .rax, st (addr .r14 (proverSeedScratchOff + 24))  .rax,
    st (addr .r14 (proverSeedScratchOff + 32))  .rax, st (addr .r14 (proverSeedScratchOff + 40))  .rax,
    st (addr .r14 (proverSeedScratchOff + 48))  .rax, st (addr .r14 (proverSeedScratchOff + 56))  .rax,
    st (addr .r14 (proverSeedScratchOff + 64))  .rax, st (addr .r14 (proverSeedScratchOff + 72))  .rax,
    st (addr .r14 (proverSeedScratchOff + 80))  .rax, st (addr .r14 (proverSeedScratchOff + 88))  .rax,
    st (addr .r14 (proverSeedScratchOff + 96))  .rax, st (addr .r14 (proverSeedScratchOff + 104)) .rax,
    st (addr .r14 (proverSeedScratchOff + 112)) .rax, st (addr .r14 (proverSeedScratchOff + 120)) .rax,
    st (addr .r14 (proverSeedScratchOff + 128)) .rax, st (addr .r14 (proverSeedScratchOff + 136)) .rax,
    st (addr .r14 (proverSeedScratchOff + 144)) .rax, st (addr .r14 (proverSeedScratchOff + 152)) .rax,
    st (addr .r14 (proverSeedScratchOff + 160)) .rax, st (addr .r14 (proverSeedScratchOff + 168)) .rax,
    st (addr .r14 (proverSeedScratchOff + 176)) .rax, st (addr .r14 (proverSeedScratchOff + 184)) .rax,
    st (addr .r14 (proverSeedScratchOff + 192)) .rax, st (addr .r14 (proverSeedScratchOff + 200)) .rax,
    st (addr .r14 (proverSeedScratchOff + 208)) .rax, st (addr .r14 (proverSeedScratchOff + 216)) .rax,
    st (addr .r14 (proverSeedScratchOff + 224)) .rax, st (addr .r14 (proverSeedScratchOff + 232)) .rax,
    st (addr .r14 (proverSeedScratchOff + 240)) .rax, st (addr .r14 (proverSeedScratchOff + 248)) .rax]

/-- Exact 10-instruction zeroize-on-exit sequence (`PB.zeroizeExit`): clears ALL 8 qwords
(`64` bytes) of `[ctrlBase + 48 .. ctrlBase + 112)` while preserving exit code `rdi`. -/
def zeroizeSeedInstrs : Array Shell.Instr :=
  #[movI .r14 ctrlBase, movI .rcx 0,
    st (addr .r14 (proverSeedOff + 0))  .rcx,
    st (addr .r14 (proverSeedOff + 8))  .rcx,
    st (addr .r14 (proverSeedOff + 16)) .rcx,
    st (addr .r14 (proverSeedOff + 24)) .rcx,
    st (addr .r14 (proverSeedOff + 32)) .rcx,
    st (addr .r14 (proverSeedOff + 40)) .rcx,
    st (addr .r14 (proverSeedOff + 48)) .rcx,
    st (addr .r14 (proverSeedOff + 56)) .rcx]

/-- **Certified Persistent Multi-Phase `ProverShell` Program (94 blocks)**:
- Pre-seccomp (`PB.start..PB.seccomp`): `ldmxcsr 0x1F80`, pre-seccomp `AT_RANDOM` (`25`) +
  `getrandom(318)` into `[ctrlBase + 48 .. +112)` (or deterministic KAT copy), then
  `prctl(PR_SET_NO_NEW_PRIVS, 1)` + `seccomp(SECCOMP_SET_MODE_FILTER, 0, proverFprogAddr)`.
- Post-confinement: parses CLI args, publishes `proverSharedArena` (`0x0180_0000_0000`) &
  `sharedInput` (`0x0200_0000_0000`) & `PhaseBarrierSpec` (`ctrlBase + 4096`), issues
  advisory `madvise(MADV_HUGEPAGE)` on large arenas, spawns `N - 1` workers via `clone`,
  executes slice `0` on parent (`ldmxcsr 0x1F80` + `cx_init` + `s.root`), joins via `futex`,
  emits either decimal `Nat` (`OutputMode.decimalNat`) or raw binary proof slice
  (`OutputMode.rawBytesSlice`: `write(1, [ctrlBase + 136], [ctrlBase + 144])`),
  **zeroizes all 64 seed bytes** in `PB.zeroizeExit`, and exits via `exit_group`. -/
def proverShell (s : ProverShellSpec) : Shell.Program :=
  let cfg := s.config
  let L := cfg.layout
  let sharedPtr := if 0 < s.sharedInputSize then sharedInputBase else 0
  let arenaPtr := if 0 < cfg.arenaArea then proverSharedArenaBase else 0
  let isKat := cfg.deterministicSeed?.isSome
  let seedEntry := if isKat then PB.seedKatCopy else PB.seedAuxvInit
  let afterReduce := match cfg.outputMode with
    | .decimalNat => PB.render
    | .rawBytesSlice => PB.outputRaw
  let reduceInstr : Shell.Instr := match s.reduce with
    | .sum => addR .r15 .rdx
    | .xor => xorR .r15 .rdx
  let getrandomBlk : Shell.Block :=
    if isKat then
      blk #[] (jump PB.prctl)
    else
      blk #[movI .rdi (ctrlBase + proverSeedOff + 16), movI .rsi 32, movI .rdx 0,
            movI .rax nrGetrandom, .syscall]
        (cmpI .rax 32 .eq PB.seedMixInit (PB.message .seedErr))
  { blocks := #[
      -- 0 start: ldmxcsr 0x1F80, save initial rsp in r15, zero seed slot [ctrlBase+48..+112)
      blk (#[.callExport mxcsrInitSymbol, movR .r15 .rsp] ++ zeroizeSeedInstrs)
        (jump seedEntry),
      -- 1 seedAuxvInit: rsi := r15 + 8 * argc + 16 (&envp[0])
      blk #[ld .rsi (addr .r15 0), shlI .rsi 3, addR .rsi .r15, addI .rsi 16]
        (jump PB.seedEnvLoop),
      -- 2 seedEnvLoop: skip envp NULL-terminated pointer array
      blk #[ld .rax (addr .rsi 0), addI .rsi 8]
        (ifNonzero .rax PB.seedEnvLoop PB.seedAuxvLoop),
      -- 3 seedAuxvLoop: read (a_type, a_val) pair from Linux ELF auxv; fail closed on AT_NULL!
      blk #[ld .rax (addr .rsi 0), ld .rdx (addr .rsi 8), addI .rsi 16]
        (cmpI .rax atNull .eq (PB.message .seedErr) PB.seedAuxvCheck),
      -- 4 seedAuxvCheck: match AT_RANDOM (25)
      blk #[] (cmpI .rax atRandom .eq PB.seedAuxvCopy PB.seedAuxvLoop),
      -- 5 seedAuxvCopy: copy 16 kernel AT_RANDOM bytes into [ctrlBase+48..+64)
      blk #[movI .r14 ctrlBase, ld .rax (addr .rdx 0), st (addr .r14 proverSeedOff) .rax,
            ld .rax (addr .rdx 8), st (addr .r14 (proverSeedOff + 8)) .rax,
            movI .rax 0, st (addr .r14 proverSeedModeOff) .rax]
        (jump PB.seedGetrandom),
      -- 6 seedGetrandom: pre-seccomp getrandom(ctrlBase+64, 32, 0) (omitted in KAT mode)
      getrandomBlk,
      -- 7 seedMixInit: load AT_RANDOM||getrandom (48 B) into m[0..15] and seedMixInitBytes into v[0..15]
      blk (seedMixInitInstrs s.data) (jump PB.seedMixLoop),
      -- 8 seedMixLoop: 96 quarter-rounds (12 rounds × 8 G) of RFC 7693 BLAKE2b-512
      blk seedMixLoopInstrs (cmpI .r12 96 .unsignedLt PB.seedMixLoop PB.seedMixFin),
      -- 9 seedMixFin: store 64-byte BLAKE2b-512("ix/v7zk/seedmix\0") digest to [ctrlBase+48..+112) and zeroize scratch
      blk (seedMixFinInstrs s.data) (jump PB.prctl),
      -- 10 seedKatCopy: copy 64-byte deterministic KAT seed into [ctrlBase+48..+112), set mode = 1
      blk #[movI .r14 ctrlBase, movI .rsi (proverKatSeedAddr s.data),
            ld .rax (addr .rsi 0),  st (addr .r14 (proverSeedOff + 0))  .rax,
            ld .rax (addr .rsi 8),  st (addr .r14 (proverSeedOff + 8))  .rax,
            ld .rax (addr .rsi 16), st (addr .r14 (proverSeedOff + 16)) .rax,
            ld .rax (addr .rsi 24), st (addr .r14 (proverSeedOff + 24)) .rax,
            ld .rax (addr .rsi 32), st (addr .r14 (proverSeedOff + 32)) .rax,
            ld .rax (addr .rsi 40), st (addr .r14 (proverSeedOff + 40)) .rax,
            ld .rax (addr .rsi 48), st (addr .r14 (proverSeedOff + 48)) .rax,
            ld .rax (addr .rsi 56), st (addr .r14 (proverSeedOff + 56)) .rax,
            movI .rax 1, st (addr .r14 proverSeedModeOff) .rax]
        (jump PB.prctl),
      -- 11 prctl: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[movI .rax nrPrctl, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0, .syscall]
        (ifNonzero .rax (PB.message .confine) PB.seccomp),
      -- 12 seccomp: seccomp(SECCOMP_SET_MODE_FILTER, 0, proverFprogAddr)
      blk #[movI .rax nrSeccomp, movI .rdi 1, movI .rsi 0, movI .rdx (proverFprogAddr s.data), .syscall]
        (ifNonzero .rax (PB.message .confine) PB.args),
      -- 10 args: read argc/argv from saved r15, switch to parent shell stack, init header & barrier
      blk #[ld .rbx (addr .r15 0), ins (X86.Instr.lea .r12 (addr .r15 8)),
            movI .rsp (cfg.shellTop 0), movI .r14 ctrlBase,
            movI .rax 0, st (addr .r14 0) .rax, st (addr .r14 8) .rax,
            st (addr .r14 16) .rax, st (addr .r14 24) .rax,
            movI .rax sharedPtr, st (addr .r14 sharedInputPtrOff) .rax,
            movI .rax s.sharedInputSize, st (addr .r14 sharedInputLenOff) .rax,
            movI .rax arenaPtr, st (addr .r14 proverArenaBaseOff) .rax,
            movI .rax cfg.arenaArea, st (addr .r14 proverArenaSizeOff) .rax,
            movI .rax 0, st (addr .r14 proverOutPtrOff) .rax, st (addr .r14 proverOutLenOff) .rax,
            movI .rcx proverBarrierBase,
            st (addr .rcx 0) .rax, st (addr .rcx 64) .rax, st (addr .rcx 128) .rax,
            movI .rax cfg.numPhases, st (addr .rcx 192) .rax]
        (cmpI .rbx s.arity .ne (PB.message .count) PB.madviseArenaCheck),
      -- 11 madviseArenaCheck: advise proverSharedArena iff arenaArea ≥ 2 MiB
      blk #[movI .rsi cfg.arenaArea, movI .rcx hugepageThreshold]
        (cmpR .rsi .rcx .unsignedLt PB.madviseSharedCheck PB.madviseArenaSys),
      -- 12 madviseArenaSys: advisory madvise(proverSharedArenaBase, arenaArea, MADV_HUGEPAGE)
      blk #[movI .rdi proverSharedArenaBase, movI .rsi cfg.arenaArea,
            movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
        (jump PB.madviseSharedCheck),
      -- 13 madviseSharedCheck: advise C2 shared input iff sharedInputSize ≥ 2 MiB
      blk #[movI .rsi s.sharedInputSize, movI .rcx hugepageThreshold]
        (cmpR .rsi .rcx .unsignedLt PB.loopInit PB.madviseSharedSys),
      -- 14 madviseSharedSys: advisory madvise(sharedInputBase, sharedInputSize, MADV_HUGEPAGE)
      blk #[movI .rdi sharedInputBase, movI .rsi s.sharedInputSize,
            movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
        (jump PB.loopInit),
      -- 15 loopInit
      blk #[movI .r15 0] (jump PB.loopHead),
      -- 16 loopHead
      blk #[] (cmpI .r15 (s.arity - 1) .unsignedGe PB.checkThreads PB.parseArg),
      -- 17 parseArg
      blk #[ld .rsi (addr .r12 8 (some .r15) .eight), callBlk PB.parse]
        (cmpI .rdx 0 .ne PB.parseErr PB.storeArg),
      -- 18 parseErr
      blk #[] (cmpI .rdx 1 .eq (PB.message .overflow) (PB.message .numeral)),
      -- 19 storeArg
      blk #[st (addr .r14 0 (some .r15) .eight) .rax, addI .r15 1] (jump PB.loopHead),
      -- 20 checkThreads
      blk #[ld .r13 (addr .r14 0)] (cmpI .r13 0 .eq (PB.message .threads) PB.checkThreadsHi),
      -- 21 checkThreadsHi
      blk #[] (cmpI .r13 L.maxThreads .unsignedGt (PB.message .threads) PB.spawnInit),
      -- 22 spawnInit
      blk #[movI .r12 1] (jump PB.spawnHead),
      -- 23 spawnHead
      blk #[] (cmpR .r12 .r13 .unsignedGe PB.parentEntry PB.spawnOne),
      -- 24 spawnOne
      blk #[movR .r10 .r12, shlI .r10 6, movI .rcx proverSlotBase, addR .r10 .rcx,
            movI .rax 1, st (addr .r10 0) .rax,
            movI .rax 0, st (addr .r10 8) .rax, st (addr .r10 16) .rax,
            movR .rsi .r12, movI .rcx L.sliceStride, imulR .rsi .rcx,
            movI .rcx (cfg.slicesBase + L.stackArea), addR .rsi .rcx,
            movI .rdi safeCloneFlags, movI .rdx 0, movI .r8 0,
            movI .rax nrClone, .syscall]
        (cmpI .rax 0 .eq PB.workerRun PB.spawnCheck),
      -- 25 spawnCheck
      blk #[] (cmpI .rax 0 .signedLt (PB.message .cloneErr) PB.spawnNext),
      -- 26 spawnNext
      blk #[addI .r12 1] (jump PB.spawnHead),
      -- 27 parentEntry
      blk #[movI .r12 0, movI .rcx proverSlotBase, movI .rax 0,
            st (addr .rcx 0) .rax, st (addr .rcx 8) .rax, st (addr .rcx 16) .rax]
        (jump PB.workerRun),
      -- 28 workerRun: ldmxcsr 0x1F80, compute disjoint slice addresses, jump to workerCallInit
      blk #[.callExport mxcsrInitSymbol,
            movR .rbp .r12, shlI .rbp 6, movI .rcx proverSlotBase, addR .rbp .rcx,
            movR .rax .r12, movI .rcx L.sliceStride, imulR .rax .rcx,
            movI .rcx cfg.slicesBase, addR .rax .rcx,
            movR .r15 .rax, movI .rcx (L.stackArea - scratch), addR .r15 .rcx,
            movR .rbx .rax, movI .rcx (L.stackArea + guardGap), addR .rbx .rcx,
            movI .rax L.budget, st (addr .rbx 16) .rax]
        (jump PB.workerCallInit),
      -- 29 workerInitBack
      blk #[movR .rsp .r15, addI .rsp scratch] (ifNonzero .rax PB.workerStatusErr PB.workerCallRoot),
      -- 30 workerCallRoot
      blk #[movR .rdi .rbx, movR .rsi .r13, movR .rdx .r12,
            ld .rcx (addr .r14 8), ld .r8 (addr .r14 16), ld .r9 (addr .r14 24),
            movI .r10 0, movI .r11 0, movR .rsp .r15, .callExport s.root]
        (cmpR .rsp .r15 .ne PB.workerAbiErr PB.workerRootBack),
      -- 31 workerRootBack
      blk #[movR .rsp .r15, addI .rsp scratch] (ifNonzero .rax PB.workerStatusErr PB.workerResult),
      -- 32 workerResult
      blk #[movR .rax .rdx, movR .rcx .rdx, ins (X86.Instr.alu .and .w32 .rcx (.imm 1))]
        (cmpI .rcx 0 .eq PB.workerNotVal PB.workerStore),
      -- 33 workerStore
      blk #[shrI .rax 1, movI .rcx 0, st (addr .rbp 8) .rcx, st (addr .rbp 16) .rax]
        (jump PB.workerDone),
      -- 34 workerAbiErr
      blk #[movR .rsp .r15, addI .rsp scratch, movI .rcx 70, st (addr .rbp 8) .rcx]
        (jump PB.workerDone),
      -- 35 workerStatusErr
      blk #[st (addr .rbp 8) .rax] (jump PB.workerDone),
      -- 36 workerNotVal
      blk #[movI .rcx 71, st (addr .rbp 8) .rcx] (jump PB.workerDone),
      -- 37 workerCallInit (after workerCallRoot so export call list matches expectedThreadCalls!)
      blk #[movR .rdi .rbx, movI .rsi L.region, movI .rdx L.budget,
            movI .rcx 0, movI .r8 0, movI .r9 0,
            movR .rsp .r15, .callExport initSymbol]
        (cmpR .rsp .r15 .ne PB.workerAbiErr PB.workerInitBack),
      -- 38 workerDone
      blk #[] (cmpI .r12 0 .eq PB.joinInit PB.threadExit),
      -- 39 threadExit
      blk #[movI .rdi 0, movI .rax nrExit, .syscall, .ud2] (jump PB.threadExit),
      -- 40 joinInit
      blk #[movI .r12 1] (jump PB.joinHead),
      -- 41 joinHead
      blk #[] (cmpR .r12 .r13 .unsignedGe PB.reduceInit PB.joinSlot),
      -- 42 joinSlot
      blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx proverSlotBase, addR .rbp .rcx] (jump PB.joinWait),
      -- 43 joinWait
      blk #[ld32 .rdx (addr .rbp 0)] (cmpI .rdx 0 .eq PB.joinNext PB.joinFutex),
      -- 44 joinFutex
      blk #[movR .rdi .rbp, movI .rsi futexWait, movI .r10 0, movI .r8 0, movI .r9 0,
            movI .rax nrFutex, .syscall]
        (cmpI .rax 0 .eq PB.joinWait PB.joinFutexEagain),
      -- 45 joinFutexEagain
      blk #[movI .rcx (2 ^ 64 - 11)] (cmpR .rax .rcx .eq PB.joinWait PB.joinFutexEintr),
      -- 46 joinFutexEintr
      blk #[movI .rcx (2 ^ 64 - 4)] (cmpR .rax .rcx .eq PB.joinWait (PB.message .futexErr)),
      -- 47 joinNext
      blk #[addI .r12 1] (jump PB.joinHead),
      -- 48 reduceInit
      blk #[movI .r12 0, movI .r15 0] (jump PB.reduceHead),
      -- 49 reduceHead
      blk #[] (cmpR .r12 .r13 .unsignedGe afterReduce PB.reduceStep),
      -- 50 reduceStep
      blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx proverSlotBase, addR .rbp .rcx,
            ld .rax (addr .rbp 8)]
        (ifNonzero .rax PB.fail PB.reduceCombine),
      -- 51 reduceCombine
      blk #[ld .rdx (addr .rbp 16), reduceInstr, addI .r12 1] (jump PB.reduceHead),
      -- 52 render (OutputMode.decimalNat)
      blk #[movI .rbp (cfg.stackTop 0), movR .rax .r15,
            ins (X86.Instr.lea .rsi (addr .rbp 103)), movI .r8 10, st8 (addr .rsi) .r8]
        (jump PB.digit),
      -- 53 digit
      blk #[movI .rdx 0, movI .rcx 10, ins (.op (Op.divM .w64) [.reg .rcx]),
            addI .rdx 48, subI .rsi 1, st8 (addr .rsi) .rdx]
        (ifNonzero .rax PB.digit PB.output),
      -- 54 output (decimalNat): write(1, rsi, rdx), then zeroize seed and exit_group(0)
      blk #[ins (X86.Instr.lea .rdx (addr .rbp 104)), subR .rdx .rsi,
            movI .rdi 1, callBlk PB.write, movI .rdi 0]
        (jump PB.zeroizeExit),
      -- 55 outputRaw (OutputMode.rawBytesSlice): write(1, [ctrlBase+136], [ctrlBase+144]), zeroize, exit(0)
      blk #[movI .r14 ctrlBase, ld .rsi (addr .r14 proverOutPtrOff),
            ld .rdx (addr .r14 proverOutLenOff), movI .rdi 1, callBlk PB.write, movI .rdi 0]
        (jump PB.zeroizeExit),
      -- 56 zeroizeExit: zero all 64 bytes of [ctrlBase + 48 .. ctrlBase + 112), preserving rdi
      blk zeroizeSeedInstrs (jump PB.exitGroup),
      -- 57 exitGroup
      blk #[movI .rax nrExitGroup, .syscall, .ud2] (jump PB.exitGroup),
      -- 58..63 write(edi, rsi, rdx) loop
      blk #[] (cmpI .rdx 0 .eq PB.writeRet PB.writeSys),
      blk #[movI .rax nrWrite, .syscall] (cmpI .rax 0 .signedLe PB.writeErr PB.writeAdv),
      blk #[] (cmpR .rax .rdx .unsignedGt PB.writeErr PB.writeStep),
      blk #[addR .rsi .rax, subR .rdx .rax] (jump PB.write),
      blk #[] .ret,
      blk #[movI .rdi writeFailed] (jump PB.zeroizeExit),
      -- 64..73 parse(rsi): exact overflow-detecting decimal Nat parser
      blk #[movI .rax 0, movI .r9 0, ld8 .rcx (addr .rsi)] (cmpI .rcx 0 .eq PB.parseBad PB.parseLoop),
      blk #[ld8 .rcx (addr .rsi)] (cmpI .rcx 0 .eq PB.parseDone PB.parseDigit),
      blk #[subI .rcx 48] (cmpI .rcx 9 .unsignedGt PB.parseBad PB.parseMul),
      blk #[movI .r8 10, ins (.op (Op.mulM .w64) [.reg .r8])] (cmpI .rdx 0 .ne PB.parseOvf1 PB.parseAdd),
      blk #[movI .r9 1] (jump PB.parseAdd),
      blk #[] (.branch { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx] .unsignedLt
        (UInt32.ofNat PB.parseOvf2) (UInt32.ofNat PB.parseNext)),
      blk #[movI .r9 1] (jump PB.parseNext),
      blk #[addI .rsi 1] (jump PB.parseLoop),
      blk #[movR .rdx .r9] .ret,
      blk #[movI .rdx 2] .ret,
      -- 74..79 fail dispatch
      blk #[] (cmpI .rax 1 .eq (PB.message .heap) PB.fail2),
      blk #[] (cmpI .rax 2 .eq (PB.message .stack) PB.fail3),
      blk #[] (cmpI .rax 3 .eq (PB.message .overflow) PB.fail4),
      blk #[] (cmpI .rax 4 .eq (PB.message .trap) PB.fail70),
      blk #[] (cmpI .rax 70 .eq (PB.message .abi) PB.fail71),
      blk #[] (cmpI .rax 71 .eq (PB.message .notValue) (PB.message .abi)),
      -- 80 report: write stderr message, then zeroize seed and exit_group(r15)
      blk #[movI .rsp (cfg.shellTop 0), movI .rdi 2, callBlk PB.write, movR .rdi .r15]
        (jump PB.zeroizeExit),
      -- 81..93 message blocks (ProverMessage.all)
      proverMessageBlock s .count,
      proverMessageBlock s .numeral,
      proverMessageBlock s .threads,
      proverMessageBlock s .heap,
      proverMessageBlock s .stack,
      proverMessageBlock s .overflow,
      proverMessageBlock s .trap,
      proverMessageBlock s .abi,
      proverMessageBlock s .notValue,
      proverMessageBlock s .confine,
      proverMessageBlock s .cloneErr,
      proverMessageBlock s .futexErr,
      proverMessageBlock s .seedErr
    ] }

theorem proverShell_blocks_size (s : ProverShellSpec) : (proverShell s).blocks.size = 97 := rfl

theorem proverShell_valid_rawOs :
    (proverShell { arity := 2, root := "cx_worker", config := ProverShellConfig.compact,
                   data := fileBase }).valid = true := by
  decide +kernel

/-- 32-byte non-zero KAT test fixture seed (`P1-2` compliant). -/
def proverShellKatTestSeed : ByteArray :=
  "ix-prover-shell-kat-test-seed-32".toUTF8

theorem proverShellKatTestSeed_ok :
    ({ ProverShellConfig.compact with deterministicSeed? := some proverShellKatTestSeed }).check = true := by
  decide

theorem proverShell_valid_rawKat :
    (proverShell { arity := 2, root := "cx_worker",
                   config := { ProverShellConfig.compact with deterministicSeed? := some proverShellKatTestSeed },
                   data := fileBase }).valid = true := by
  decide +kernel

theorem proverShell_valid_decimal :
    (proverShell { arity := 3, root := "cx_worker",
                   config := { ProverShellConfig.compact with outputMode := .decimalNat },
                   data := fileBase }).valid = true := by
  decide +kernel

/-! ## 7. Static Confinement, Pre-Seccomp `getrandom` & `seedMix`, & Real `ByteEval` Zeroize-on-Exit Proofs -/

/-- The exact 10 blocks permitted to contain `.syscall` in `proverShell` (3 pre-seccomp:
`PB.seedGetrandom`, `PB.prctl`, `PB.seccomp`; 7 post-confinement: `PB.madviseArenaSys`,
`PB.madviseSharedSys`, `PB.spawnOne`, `PB.threadExit`, `PB.joinFutex`, `PB.exitGroup`,
`PB.writeSys`). -/
def proverAllowedSyscallBlocks : List Nat :=
  [PB.seedGetrandom, PB.prctl, PB.seccomp,
   PB.madviseArenaSys, PB.madviseSharedSys, PB.spawnOne,
   PB.threadExit, PB.joinFutex, PB.exitGroup, PB.writeSys]

/-- **Static AST Syscall Confinement (`proverShell_syscall_blocks_confined`)**:
for ANY `ProverShellSpec`, every block containing `.syscall` lies in `proverAllowedSyscallBlocks`. -/
theorem proverShell_syscall_blocks_confined (s : ProverShellSpec) (idx : Nat)
    (hi : idx < (proverShell s).blocks.size)
    (hsys : blockHasSyscall ((proverShell s).blocks[idx]'hi) = true) :
    idx ∈ proverAllowedSyscallBlocks := by
  have hlt : idx < 97 := hi
  rcases s with ⟨arity, root, red, cfg, data, shSz⟩
  have hnot : ∀ (v : Nat) (hv : v < 97), v ∉ proverAllowedSyscallBlocks →
      blockHasSyscall ((proverShell { arity, root, reduce := red, config := cfg, data, sharedInputSize := shSz }).blocks[v]'hv) = false := by
    intro v hv hni
    have hred : ∀ op : ReduceOp,
        blockHasSyscall (blk #[ld .rdx (addr .rbp 16), match op with | .sum => addR .r15 .rdx | .xor => xorR .r15 .rdx, addI .r12 1] (jump PB.reduceHead)) = false := by
      intro op; cases op <;> rfl
    have hmsg : ∀ m : ProverMessage,
        blockHasSyscall (proverMessageBlock { arity, root, reduce := red, config := cfg, data, sharedInputSize := shSz } m) = false := by
      intro m; rfl
    match v, hv with
    | 6, _ | 11, _ | 12, _ | 15, _ | 17, _ | 27, _ | 42, _ | 47, _ | 60, _ | 62, _ =>
        exact False.elim (hni (by decide))
    | 54, _ => exact hred red
    | 84, _ => exact hmsg .count
    | 85, _ => exact hmsg .numeral
    | 86, _ => exact hmsg .threads
    | 87, _ => exact hmsg .heap
    | 88, _ => exact hmsg .stack
    | 89, _ => exact hmsg .overflow
    | 90, _ => exact hmsg .trap
    | 91, _ => exact hmsg .abi
    | 92, _ => exact hmsg .notValue
    | 93, _ => exact hmsg .confine
    | 94, _ => exact hmsg .cloneErr
    | 95, _ => exact hmsg .futexErr
    | 96, _ => exact hmsg .seedErr
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ | 8, _ | 9, _ | 10, _ | 13, _ | 14, _ | 16, _
    | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 28, _
    | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _
    | 39, _ | 40, _ | 41, _ | 43, _ | 44, _ | 45, _ | 46, _ | 48, _ | 49, _ | 50, _
    | 51, _ | 52, _ | 53, _ | 55, _ | 56, _ | 57, _ | 58, _ | 59, _ | 61, _ | 63, _
    | 64, _ | 65, _ | 66, _ | 67, _ | 68, _ | 69, _ | 70, _ | 71, _ | 72, _ | 73, _
    | 74, _ | 75, _ | 76, _ | 77, _ | 78, _ | 79, _ | 80, _ | 81, _ | 82, _ | 83, _ => rfl
    | _ + 97, hv => exact absurd hv (by omega)
  by_cases hmem : idx ∈ proverAllowedSyscallBlocks
  · exact hmem
  · exact False.elim (Bool.noConfusion (hsys.symm.trans (hnot idx hlt hmem)))

/-- Extract direct terminator jump/branch targets of a `Shell.Block`. -/
def blockTermTargets (b : Shell.Block) : List Nat :=
  match b.terminator with
  | .jump t | .tailCall t => [t.toNat]
  | .branch _ _ _ y n _ => [y.toNat, n.toNat]
  | .ret | .externBlob _ => []

/-- Extract internal block `call` targets of a `Shell.Block`. -/
def blockCallTargets (b : Shell.Block) : List Nat :=
  b.instructions.toList.filterMap fun
    | .instr (.call t) => some t.toNat
    | _ => none

private def blockTargetsClosedFrom (minB : Nat) (b : Shell.Block) : Bool :=
  (blockTermTargets b).all (fun t => decide (minB ≤ t)) &&
  (blockCallTargets b).all (fun t => decide (minB ≤ t))

private theorem blockTargetsClosedFrom_sound {minB : Nat} {b : Shell.Block}
    (h : blockTargetsClosedFrom minB b = true) :
    (∀ t ∈ blockTermTargets b, minB ≤ t) ∧
    (∀ t ∈ blockCallTargets b, minB ≤ t) := by
  simp only [blockTargetsClosedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- **Post-Seccomp Control-Flow Closure Theorem (`proverShell_postSeccomp_closed`)**:
for ANY `ProverShellSpec`, NO post-confinement block (`b ≥ PB.args = 13`) can jump, branch,
or `call` back into ANY pre-seccomp block (`< PB.args = 13`), sealing `PB.seedAuxv*`,
`PB.seedGetrandom`, `PB.seedMix*`, `PB.seedKatCopy`, `PB.prctl`, and `PB.seccomp` strictly
before seccomp confinement! -/
theorem proverShell_postSeccomp_closed (s : ProverShellSpec) :
    ∀ (b : Nat) (hb : b < (proverShell s).blocks.size), PB.args ≤ b →
      (∀ t ∈ blockTermTargets ((proverShell s).blocks[b]'hb), PB.args ≤ t) ∧
      (∀ t ∈ blockCallTargets ((proverShell s).blocks[b]'hb), PB.args ≤ t) := by
  intro b hb hge
  apply blockTargetsClosedFrom_sound
  have hlt : b < 97 := hb
  rcases s with ⟨arity, root, red, cfg, data, shSz⟩
  have hmsg : ∀ m : ProverMessage,
      blockTargetsClosedFrom PB.args (proverMessageBlock { arity, root, reduce := red, config := cfg, data, sharedInputSize := shSz } m) = true := by
    intro m; rfl
  match b, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
      exact absurd hge (by decide)
  | 52, _ => rcases cfg with ⟨_, _, _, om, _⟩; cases om <;> rfl
  | 54, _ => cases red <;> rfl
  | 84, _ => exact hmsg .count
  | 85, _ => exact hmsg .numeral
  | 86, _ => exact hmsg .threads
  | 87, _ => exact hmsg .heap
  | 88, _ => exact hmsg .stack
  | 89, _ => exact hmsg .overflow
  | 90, _ => exact hmsg .trap
  | 91, _ => exact hmsg .abi
  | 92, _ => exact hmsg .notValue
  | 93, _ => exact hmsg .confine
  | 94, _ => exact hmsg .cloneErr
  | 95, _ => exact hmsg .futexErr
  | 96, _ => exact hmsg .seedErr
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _
  | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _
  | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _ | 40, _ | 41, _ | 42, _
  | 43, _ | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 53, _
  | 55, _ | 56, _ | 57, _ | 58, _ | 59, _ | 60, _ | 61, _ | 62, _ | 63, _ | 64, _
  | 65, _ | 66, _ | 67, _ | 68, _ | 69, _ | 70, _ | 71, _ | 72, _ | 73, _ | 74, _
  | 75, _ | 76, _ | 77, _ | 78, _ | 79, _ | 80, _ | 81, _ | 82, _ | 83, _ => rfl
  | _ + 97, hv => exact absurd hv (by omega)

/-- **Pre-Seccomp `getrandom` Isolation Theorem (`proverShell_getrandom_strictly_pre_seccomp`)**:
1. `PB.seedGetrandom` (`6`) < `PB.prctl` (`11`) < `PB.seccomp` (`12`) < `PB.args` (`13`);
2. In deterministic KAT mode (`s.config.deterministicSeed?.isSome = true`), `PB.seedGetrandom`
   emits ZERO `.syscall` instructions;
3. NO post-confinement block (`b ≥ PB.args = 13`) can EVER jump or branch back to any
   pre-seccomp block (`< PB.args = 13`) — so zero entropy syscalls can execute after `seccomp`! -/
theorem proverShell_getrandom_strictly_pre_seccomp (s : ProverShellSpec) :
    PB.seedGetrandom < PB.prctl ∧ PB.prctl < PB.seccomp ∧ PB.seccomp < PB.args ∧
    (s.config.deterministicSeed?.isSome = true →
      blockHasSyscall ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) = false) ∧
    (∀ (b : Nat) (hb : b < (proverShell s).blocks.size), PB.args ≤ b →
      ∀ t ∈ blockTermTargets ((proverShell s).blocks[b]'hb), PB.args ≤ t) := by
  refine ⟨by decide, by decide, by decide, ?_, fun b hb hge => (proverShell_postSeccomp_closed s b hb hge).1⟩
  intro hkat
  simp [proverShell, PB.seedGetrandom, hkat, blockHasSyscall, blk]

/-- **Fail-Closed `AT_RANDOM` & Pre-Seccomp `BLAKE2b-512` Seed-Mix Structural Theorem (`P1-4.A`)**:
1. `PB.seedAuxvLoop` branches directly to `PB.message .seedErr` on `AT_NULL` (never silently falls
   back to zeroed `AT_RANDOM` bytes!);
2. In OS-entropy mode (`deterministicSeed? = none`), `PB.seedGetrandom` routes `rax == 32` to
   `PB.seedMixInit`, which runs `PB.seedMixLoop` → `PB.seedMixFin` → `PB.prctl` strictly pre-seccomp
   with zero syscalls inside `seedMixInit..seedMixFin`! -/
theorem proverShell_seedMix_pre_seccomp_and_auxv_fail_closed (s : ProverShellSpec) :
    PB.seedGetrandom < PB.seedMixInit ∧ PB.seedMixInit < PB.seedMixLoop ∧
    PB.seedMixLoop < PB.seedMixFin ∧ PB.seedMixFin < PB.prctl ∧
    blockTermTargets ((proverShell s).blocks[PB.seedAuxvLoop]'(by rw [proverShell_blocks_size]; decide)) =
      [PB.message .seedErr, PB.seedAuxvCheck] ∧
    (s.config.deterministicSeed?.isSome = false →
      blockTermTargets ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) =
        [PB.seedMixInit, PB.message .seedErr]) ∧
    blockTermTargets ((proverShell s).blocks[PB.seedMixInit]'(by rw [proverShell_blocks_size]; decide)) = [PB.seedMixLoop] ∧
    blockTermTargets ((proverShell s).blocks[PB.seedMixLoop]'(by rw [proverShell_blocks_size]; decide)) = [PB.seedMixLoop, PB.seedMixFin] ∧
    blockTermTargets ((proverShell s).blocks[PB.seedMixFin]'(by rw [proverShell_blocks_size]; decide)) = [PB.prctl] := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, ?_, rfl, rfl, rfl⟩
  intro hos
  simp only [proverShell, PB.seedGetrandom, hos, ↓reduceIte, Bool.false_eq_true]
  rfl

private theorem pRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : ByteEval.step text base st0 = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (n + 1) st0 = .ok st2 := by
  simp only [ByteEval.run, h1, bind, Except.bind]; exact h2

private theorem pStep_mov_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR) (v : Word)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.mov .w64 r (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg r v, instrAddr p origin b blk (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov, X86.Instr.ofRow] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b blk j, fl⟩ r (.imm v) _)

private theorem pStep_store64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (a : MemAddr) (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.store .w64 a r)))
    {c : Core} {fl : ByteEval.Flags} {m' : Memory}
    (hw : c.memory.write64? (a.eval c) (c.readReg r) = .ok m') :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨{ c with memory := m' }, instrAddr p origin b blk (j + 1), fl⟩ := by
  have hex := Process.exec_store64 ⟨c, instrAddr p origin b blk j, fl⟩ a r
    (Shell.Instr.size (.instr (X86.Instr.store .w64 a r)))
  rw [hw] at hex
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.store] at h) rfl hex

private theorem write64_zero_bytes (m : Memory) (a : Word) {k : Nat} (hk : k < 8) :
    (m.write64 a 0).bytes (a + UInt64.ofNat k) = 0 := by
  change (m.writeLittle a 0 8).bytes (a + UInt64.ofNat k) = 0
  rw [Memory.writeLittle_bytes m a 0 (by omega) hk]
  simp

private theorem prover_u64_add_left_cancel {a b c : Word} (h : a + b = a + c) : b = c := by
  have h' := congrArg (fun x => x - a) h
  simpa [UInt64.add_comm, UInt64.add_sub_cancel] using h'

private theorem zeroize_64_chain_bytes (m : Memory) (base : Word) :
    let m1 := m.write64  (base + UInt64.ofNat 48) 0
    let m2 := m1.write64 (base + UInt64.ofNat 56) 0
    let m3 := m2.write64 (base + UInt64.ofNat 64) 0
    let m4 := m3.write64 (base + UInt64.ofNat 72) 0
    let m5 := m4.write64 (base + UInt64.ofNat 80) 0
    let m6 := m5.write64 (base + UInt64.ofNat 88) 0
    let m7 := m6.write64 (base + UInt64.ofNat 96) 0
    let m8 := m7.write64 (base + UInt64.ofNat 104) 0
    ∀ k < 64, m8.bytes (base + UInt64.ofNat (48 + k)) = 0 := by
  intro m1 m2 m3 m4 m5 m6 m7 m8 k hk
  have hne : ∀ (a b i j : Nat), i < 8 → j < 8 → a + i ≠ b + j → a + i < 200 → b + j < 200 →
      base + UInt64.ofNat (a + i) ≠ base + UInt64.ofNat (b + j) := by
    intro a b i j _ _ hneq ha hb heq
    have h1 := prover_u64_add_left_cancel heq
    have h2 := congrArg UInt64.toNat h1
    simp only [UInt64.toNat_ofNat'] at h2
    omega
  have hadd : ∀ (a i : Nat), base + UInt64.ofNat a + UInt64.ofNat i = base + UInt64.ofNat (a + i) := by
    intro a i; rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  have hdisj : ∀ (mem : Memory) (off : Nat) (x : Nat),
      (∀ j < 8, x ≠ off + j) → x < 200 → off < 120 →
      (mem.write64 (base + UInt64.ofNat off) 0).bytes (base + UInt64.ofNat x) =
        mem.bytes (base + UInt64.ofNat x) := by
    intro mem off x hall hx hoff
    apply Memory.write64_bytes_outside
    intro j hj
    rw [hadd]
    exact hne x off 0 j (by decide) hj (by simpa using hall j hj) (by omega) (by omega)
  have hwrite_at : ∀ (mem : Memory) (off j : Nat), j < 8 →
      (mem.write64 (base + UInt64.ofNat off) 0).bytes (base + UInt64.ofNat (off + j)) = 0 := by
    intro mem off j hj
    rw [← hadd]
    exact write64_zero_bytes mem (base + UInt64.ofNat off) hj
  have hcases : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · dsimp only [m8, m7, m6, m5, m4, m3, m2, m1]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 96  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 88  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 80  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 72  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 64  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 56  (48 + k) (by omega) (by omega) (by omega)]
    exact hwrite_at m 48 k h
  · dsimp only [m8, m7, m6, m5, m4, m3, m2]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 96  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 88  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 80  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 72  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 64  (48 + k) (by omega) (by omega) (by omega),
        show 48 + k = 56 + (k - 8) by omega]
    exact hwrite_at m1 56 (k - 8) (by omega)
  · dsimp only [m8, m7, m6, m5, m4, m3]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 96  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 88  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 80  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 72  (48 + k) (by omega) (by omega) (by omega),
        show 48 + k = 64 + (k - 16) by omega]
    exact hwrite_at m2 64 (k - 16) (by omega)
  · dsimp only [m8, m7, m6, m5, m4]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 96  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 88  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 80  (48 + k) (by omega) (by omega) (by omega),
        show 48 + k = 72 + (k - 24) by omega]
    exact hwrite_at m3 72 (k - 24) (by omega)
  · dsimp only [m8, m7, m6, m5]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 96  (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 88  (48 + k) (by omega) (by omega) (by omega),
        show 48 + k = 80 + (k - 32) by omega]
    exact hwrite_at m4 80 (k - 32) (by omega)
  · dsimp only [m8, m7, m6]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        hdisj _ 96  (48 + k) (by omega) (by omega) (by omega),
        show 48 + k = 88 + (k - 40) by omega]
    exact hwrite_at m5 88 (k - 40) (by omega)
  · dsimp only [m8, m7]
    rw [hdisj _ 104 (48 + k) (by omega) (by omega) (by omega),
        show 48 + k = 96 + (k - 48) by omega]
    exact hwrite_at m6 96 (k - 48) (by omega)
  · dsimp only [m8]
    rw [show 48 + k = 104 + (k - 56) by omega]
    exact hwrite_at m7 104 (k - 56) (by omega)

/-- **Real x86-64 `ByteEval` Seed Zeroize-on-Exit Proof (`proverShell_seed_zeroized_on_exit`)**:
on ANY certified `Shell.Valid (proverShell s) image origin ex`, executing `PB.zeroizeExit`
(11 `ByteEval` steps) before `PB.exitGroup`:
1. Writes `0` to ALL 64 bytes `[ctrlBase + 48 .. ctrlBase + 112)` (proving zero residual CSPRNG
   seed bytes remain in user memory at `exit_group`);
2. Preserves exit status register `rdi` verbatim;
3. Transfers directly to `PB.exitGroup` (and 1 more step reaches `exit_group` syscall)! -/
private theorem list_getElem?_drop8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (xs : List α) (n : Nat) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs)[n + 8]? = xs[n]? := rfl

private theorem proverShell_zeroizeExit_block (s : ProverShellSpec) :
    (proverShell s).blocks[PB.zeroizeExit]? = some (blk zeroizeSeedInstrs (jump PB.exitGroup)) := by
  rw [← Array.getElem?_toList]
  change (proverShell s).blocks.toList[59]? = _
  dsimp only [proverShell]
  try rw [Array.toList_toArray]
  rw [list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 51,
      list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 43,
      list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 35,
      list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 27,
      list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 19,
      list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 11,
      list_getElem?_drop8 _ _ _ _ _ _ _ _ _ 3]
  rfl

private theorem zeroizeExit_block_run_11 (p : Shell.Program) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[PB.zeroizeExit]? = some (blk zeroizeSeedInstrs (jump PB.exitGroup)))
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr p origin PB.zeroizeExit)
    (hwr : ∀ k < 64, st.core.memory.writable (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = true) :
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 11 st = .ok st' ∧
      st'.rip = blockAddr p origin PB.exitGroup ∧
      st'.core.readReg .rdi = st.core.readReg .rdi ∧
      (∀ k < 64, st'.core.memory.bytes (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = 0) := by
  let b : Shell.Block := blk zeroizeSeedInstrs (jump PB.exitGroup)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin PB.zeroizeExit b 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hperm : ∀ (m : Memory) (off : Nat), m.writable = c.memory.writable →
      48 ≤ off → off + 8 ≤ 112 →
      m.write64? (UInt64.ofNat ctrlBase + UInt64.ofNat off) 0 =
        .ok (m.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat off) 0) := by
    intro m off hw hlo hhi
    unfold Memory.write64? Memory.write?
    have hra : Memory.rangeAllowed m.writable (UInt64.ofNat ctrlBase + UInt64.ofNat off) 8 = true := by
      apply Memory.rangeAllowed_of_forall
      intro i hi
      rw [hw, UInt64.add_assoc, ← UInt64.ofNat_add]
      have h1 := hwr (off - 48 + i) (by omega)
      have heq : 48 + (off - 48 + i) = off + i := by omega
      rwa [heq] at h1
    simp only [Width.bytes, hra, ↓reduceIte, Memory.write64, Memory.write]
  have hs0 := pStep_mov_imm hv hfit hb .r14 (UInt64.ofNat ctrlBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .r14 (UInt64.ofNat ctrlBase)
  have hs1 := pStep_mov_imm hv hfit hb .rcx 0 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx 0
  have hc2_r14 : c2.readReg .r14 = UInt64.ofNat ctrlBase := by
    simp [c2, c1, Core.setReg, Core.readReg]
  have hc2_rcx : c2.readReg .rcx = 0 := by simp [c2, Core.setReg, Core.readReg]
  have hr14_mem : ∀ m : Memory, ({ c2 with memory := m } : Core).readReg .r14 = UInt64.ofNat ctrlBase :=
    fun _ => hc2_r14
  have hrcx_mem : ∀ m : Memory, ({ c2 with memory := m } : Core).readReg .rcx = 0 :=
    fun _ => hc2_rcx
  have hea : ∀ (c' : Core) (d : Nat), c'.readReg .r14 = UInt64.ofNat ctrlBase →
      d < 200 → (addr .r14 d).eval c' = UInt64.ofNat ctrlBase + UInt64.ofNat d := by
    intro c' d hr hd
    have hse : signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
      have hlt : UInt32.ofNat d < (0x80000000 : UInt32) := by
        change (UInt32.ofNat d).toNat < (0x80000000 : UInt32).toNat
        have h2 : (0x80000000 : UInt32).toNat = 2147483648 := rfl
        rw [h2, UInt32.toNat_ofNat']; omega
      simp only [signExtend32, hlt, ↓reduceIte]
      apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', UInt64.toNat_ofNat']
      omega
    simp only [addr, MemAddr.eval, hr, hse, UInt64.add_zero]
  let m1 := c.memory.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 48) 0
  let m2 := m1.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 56) 0
  let m3 := m2.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 64) 0
  let m4 := m3.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 72) 0
  let m5 := m4.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 80) 0
  let m6 := m5.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 88) 0
  let m7 := m6.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 96) 0
  let m8 := m7.write64 (UInt64.ofNat ctrlBase + UInt64.ofNat 104) 0
  have hs2 := pStep_store64 hv hfit hb (addr .r14 48) .rcx (j := 2) rfl (c := c2) (fl := fl) (m' := m1)
    (by rw [hea c2 48 hc2_r14 (by decide), hc2_rcx]; exact hperm c.memory 48 rfl (by decide) (by decide))
  have hs3 := pStep_store64 hv hfit hb (addr .r14 56) .rcx (j := 3) rfl (c := { c2 with memory := m1 }) (fl := fl) (m' := m2)
    (by rw [hea _ 56 (hr14_mem m1) (by decide), hrcx_mem m1]; exact hperm m1 56 rfl (by decide) (by decide))
  have hs4 := pStep_store64 hv hfit hb (addr .r14 64) .rcx (j := 4) rfl (c := { c2 with memory := m2 }) (fl := fl) (m' := m3)
    (by rw [hea _ 64 (hr14_mem m2) (by decide), hrcx_mem m2]; exact hperm m2 64 rfl (by decide) (by decide))
  have hs5 := pStep_store64 hv hfit hb (addr .r14 72) .rcx (j := 5) rfl (c := { c2 with memory := m3 }) (fl := fl) (m' := m4)
    (by rw [hea _ 72 (hr14_mem m3) (by decide), hrcx_mem m3]; exact hperm m3 72 rfl (by decide) (by decide))
  have hs6 := pStep_store64 hv hfit hb (addr .r14 80) .rcx (j := 6) rfl (c := { c2 with memory := m4 }) (fl := fl) (m' := m5)
    (by rw [hea _ 80 (hr14_mem m4) (by decide), hrcx_mem m4]; exact hperm m4 80 rfl (by decide) (by decide))
  have hs7 := pStep_store64 hv hfit hb (addr .r14 88) .rcx (j := 7) rfl (c := { c2 with memory := m5 }) (fl := fl) (m' := m6)
    (by rw [hea _ 88 (hr14_mem m5) (by decide), hrcx_mem m5]; exact hperm m5 88 rfl (by decide) (by decide))
  have hs8 := pStep_store64 hv hfit hb (addr .r14 96) .rcx (j := 8) rfl (c := { c2 with memory := m6 }) (fl := fl) (m' := m7)
    (by rw [hea _ 96 (hr14_mem m6) (by decide), hrcx_mem m6]; exact hperm m6 96 rfl (by decide) (by decide))
  have hs9 := pStep_store64 hv hfit hb (addr .r14 104) .rcx (j := 9) rfl (c := { c2 with memory := m7 }) (fl := fl) (m' := m8)
    (by rw [hea _ 104 (hr14_mem m7) (by decide), hrcx_mem m7]; exact hperm m7 104 rfl (by decide) (by decide))
  let c10 : Core := { c2 with memory := m8 }
  have hs10 := hv.step_jump hfit hb (t := UInt32.ofNat PB.exitGroup) rfl
    (s := ⟨c10, instrAddr p origin PB.zeroizeExit b 10, fl⟩) rfl
  refine ⟨⟨c10, blockAddr p origin PB.exitGroup, fl⟩,
    pRun_succ hs0 (pRun_succ hs1 (pRun_succ hs2 (pRun_succ hs3 (pRun_succ hs4 (pRun_succ hs5
      (pRun_succ hs6 (pRun_succ hs7 (pRun_succ hs8 (pRun_succ hs9 (pRun_succ hs10 rfl)))))))))),
    rfl, ?_, zeroize_64_chain_bytes c.memory (UInt64.ofNat ctrlBase)⟩
  simp [c10, c2, c1, Core.setReg, Core.readReg]

theorem proverShell_seed_zeroized_on_exit (s : ProverShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (proverShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (proverShell s) origin PB.zeroizeExit)
    (hwr : ∀ k < 64, st.core.memory.writable (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = true) :
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 11 st = .ok st' ∧
      st'.rip = blockAddr (proverShell s) origin PB.exitGroup ∧
      st'.core.readReg .rdi = st.core.readReg .rdi ∧
      (∀ k < 64, st'.core.memory.bytes (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = 0) :=
  zeroizeExit_block_run_11 (proverShell s) hv hfit (proverShell_zeroizeExit_block s) st hrip hwr

/-! ## 8. Certified `ProverShell` ELF64 Builder (Reusing `ThreadShell.writeThreadForWith`) -/

/-- Input specification for building a certified standalone persistent `ProverShell` ELF64 executable. -/
structure ProverInput where
  object : ByteArray
  root : String
  arity : Nat
  reduce : ReduceOp := .sum
  config : ProverShellConfig := {}
  sharedInput : Option ByteArray := none
  deriving Inhabited

def ProverInput.sharedInputSize (input : ProverInput) : Nat :=
  match normalizeSharedInput input.sharedInput with
  | some bs => bs.size
  | none => 0

/-- The `Write.Frame` for a certified `ProverShell` executable. -/
def ProverInput.frame (input : ProverInput) : Frame where
  data := proverDataBytes input.arity input.config.deterministicSeed?
  code := fun data =>
    proverShell { arity := input.arity, root := input.root, reduce := input.reduce,
                  config := input.config, data, sharedInputSize := input.sharedInputSize }
  exports := [initSymbol, input.root]
  segments := input.config.segments

/-- Certified standalone persistent multi-phase `ProverShell` ELF64 executable. -/
structure Certified (input : ProverInput) where
  checked : ThreadCheckedWith input.frame input.object input.sharedInput
  arityOk : 2 ≤ input.arity ∧ input.arity ≤ 5
  configOk : input.config.check = true
  rootNotMxcsr : input.root ≠ mxcsrInitSymbol
  callsInText : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧
    c.ret < dataBase
  shell : Shell.Valid (input.frame.code (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset
    (threadExportAt input.object checked.plan.placement)

/-- Build and formally certify a standalone Linux x86-64 `ProverShell` ELF64 executable
(with `ldmxcsr 0x1F80`, pre-seccomp `AT_RANDOM`/`getrandom` or KAT seed harvesting,
`proverSharedArena` at `0x0180_0000_0000` with `MADV_HUGEPAGE`, `proverSeccompFilter`,
`OutputMode.rawBytesSlice` binary `stdout`, and `PB.zeroizeExit` verified by `Shell.check_sound`). -/
def writeChecked (input : ProverInput) : Except Error (Certified input) :=
  if ha : 2 ≤ input.arity ∧ input.arity ≤ 5 then
    if hc : input.config.check = true then
      if hr : input.root ≠ mxcsrInitSymbol then
        match writeThreadForWith input.frame input.object input.sharedInput with
        | .error e => .error e
        | .ok c =>
            if hcalls : ∀ call ∈ c.plan.calls,
                fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ call.ret ∧
                call.ret < dataBase then
              if hs : threadShellOk input.frame input.object c.plan c.bytes = true then
                .ok { checked := c, arityOk := ha, configOk := hc, rootNotMxcsr := hr,
                      callsInText := hcalls, shell := Shell.check_sound hs }
              else
                .error .invalidExecutable
            else
              .error .contract
      else
        .error .contract
    else
      .error .layout
  else
    .error (.arity input.arity)

/-- **`P1-2` Fail-Closed `writeChecked` Seed Rejection Theorem (`writeChecked_seed_fail_closed`):**
Any `ProverInput` whose `deterministicSeed?` is shorter than 32 bytes or has an all-zero
32-byte prefix fails closed in `ProverShell.writeChecked` with `.error .layout` (for valid arity). -/
theorem writeChecked_seed_fail_closed (input : ProverInput) (s : ByteArray)
    (ha : 2 ≤ input.arity ∧ input.arity ≤ 5)
    (hSeed : input.config.deterministicSeed? = some s)
    (hBad : s.size < ProverShellConfig.minDeterministicSeedBytes ∨ ProverShellConfig.seedPrefixNonZero s = false) :
    writeChecked input = .error .layout := by
  have hchk : input.config.check = false :=
    ProverShellConfig.check_seed_fail_closed input.config s hSeed hBad
  unfold writeChecked
  simp [ha, hchk]

end IxCC.X86.Exe.Thread.ProverShell
