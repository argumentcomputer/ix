import IxCC.X86.Exe.ThreadShell

/-!
# Formal Correctness, Unmapped Guard-Page Isolation, Seccomp Confinement & `ByteEval` Proofs (`IxCC.X86.Exe.Thread.Proof`)

Proves end-to-end formal guarantees for `IxCC.X86.Exe.ThreadShell` (zero `sorry`, zero custom axioms):

### Machine-Checked Guarantees (0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`)
1. **ELF Segment Admissibility & Unmapped 4 KiB MMU Guard Pages (`segmentsOk_of_check`, `programCountWith_le_max`, `guardGaps_unmapped`)**:
   - Every `ThreadLayout` passing `L.check` emits separate 4 KiB-aligned RW `PT_LOAD` segments
     for `ctrl` and for every worker `i < L.maxThreads`'s stack `(stackStart i, stackArea)` and
     heap `(regionStart i, regionArea)`, strictly increasing below `2^47` (`segmentsOk L.segments = true`)
     and within `maxThreadProgramHeaders` (`256`).
   - `guardGaps_unmapped` proves that NO `PT_LOAD` header in `expectedProgramsFor L.segments p`
     maps ANY byte of ANY 4 KiB guard page (`ctrl`↔`stack_0`, `stack_i`↔`region_i`, or
     `region_i`↔`stack_{i+1}`), backing hardware `SIGSEGV` guard-page enforcement at the ELF
     program-header level.
2. **Disjoint-Slice & Read-Only Memory Partition (`layout_disjoint`, `layout_roDisjoint`)**:
   - Every worker `i < L.maxThreads`'s writable footprint `workerRegion L i = stack_i ∪ region_i ∪ slot_i`
     is pairwise disjoint from `workerRegion L j` for all `i ≠ j` AND disjoint from shared read-only
     memory `roMem` (`.text`, `.rodata`, shell rodata, and the 64-byte immutable launch-arg header).
3. **Per-Thread `X86.Driver.CanonicalOk` Contract (`threadDriver_canonicalOk`, `certified_threadDriver_canonicalOk`)**:
   - Every worker thread `i < L.maxThreads` enters `cx_init` and `cx_<root>` satisfying ALL clauses
     of `X86.Driver.CanonicalOk`, unlocking sequential IxCC soundness theorems (`VerifySoundShipped`,
     `RcReplay.sound_at`, `Recheck.sound_at`) directly per worker thread.
4. **Seccomp Agreement (`threadShell_postConfine_seccomp_allowed`)**:
   - Combined with `ThreadShell.threadShell_syscall_blocks_confined` and
     `IxCC.Sys.Thread.Syscall.threadSeccompBpf_sound`, every post-confinement syscall emitted by
     `threadShell` with its exact arguments is permitted by the 24-instruction cBPF filter.
5. **Real x86-64 `ByteEval` Machine-Code Simulation (`joinSlot_byteEval`, `reduceCombine_byteEval`)**:
   - Decodes and executes the actual encoded x86-64 machine-code bytes of `TB.joinSlot` (`blocks[29]`,
     15 bytes) and `TB.reduceCombine` (`blocks[38]`, 11 bytes, both `.sum` and `.xor`) through
     `ByteEval.run` (`Decode.decodeAt` → `ByteEval.execute` → `Op.exec`), proving exact register
     updates, zero memory writes, and exact RIP advancement.
6. **Abstract Fork-Join Parallel Soundness Bridge (`toParSystem`, `threadShell_forkJoin_sound`)**:
   - Instantiates `IxCC.Sys.Thread.ParSystem` with `workerRegion L` and `roMem`, proving via
     `ParSystem.forkJoin_lift_soundness` that ANY completing OS thread interleaving produces the
     exact same `resultSlot[0..n-1]` values and `reduceEval` output as isolated sequential execution.

### Explicit Unproved TCB Boundary
- `ByteEval` machine-code simulation currently covers **2 of 78** shell blocks (`TB.joinSlot`,
  `TB.reduceCombine`); the remaining 76 shell blocks (startup `prctl`/`seccomp`, `argv` parsing,
  `clone` spawn loop, `workerRun` dispatch, `futex` join loop, decimal render, error reporting)
  are checked for syntactic/byte-decoding `Shell.Valid` and static syscall-block confinement,
  not full `ByteEval` control-flow refinement.
- `toParSystem` / `threadShell_forkJoin_sound` takes abstract `LocalThread` instances satisfying
  `writeLocal`/`readLocal`; concrete instantiation from `X86.LinkedAt` plus the Linux kernel ELF
  loader (`fs/binfmt_elf.c`), `CLONE_CHILD_CLEARTID`/`futex` synchronization, and x86-TSO
  hardware memory semantics remain in the trusted computing base.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.Proof

open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell

/-! ## 1. ELF `segmentsOk` & Disjoint-Slice Memory Partition -/

private theorem pageAlign_ge (n : Nat) : n ≤ pageAlign n := by
  unfold pageAlign
  omega

private theorem pageAlign_lt (n : Nat) : pageAlign n < n + 4096 := by
  unfold pageAlign
  omega

private theorem pageAlign_mod (n : Nat) : pageAlign n % 0x1000 = 0 := by
  unfold pageAlign
  omega

private theorem pageAlign_pos {n : Nat} (h : 0 < n) : 0 < pageAlign n := by
  unfold pageAlign
  omega

private theorem segmentsOk_append_pair {l : List (Nat × Nat)} {a n b m : Nat}
    (hl : segmentsOk l = true)
    (hlast : ∀ p ∈ l, p.1 + p.2 ≤ a)
    (ha : a % 0x1000 = 0) (hn : 0 < n) (hab : a + n ≤ b)
    (hb : b % 0x1000 = 0) (hm : 0 < m) (hlim : b + m ≤ 2 ^ 47) :
    segmentsOk (l ++ [(a, n), (b, m)]) = true := by
  induction l with
  | nil =>
      simp [segmentsOk, ha, hn, hab, hb, hm, hlim]
  | cons x xs ih =>
      rcases x with ⟨x1, x2⟩
      cases xs with
      | nil =>
          simp only [segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
          have hx := hlast (x1, x2) (List.mem_cons_self ..)
          simp [segmentsOk, hl.1.1, hl.1.2, hx, ha, hn, hab, hb, hm, hlim]
      | cons y ys =>
          rcases y with ⟨y1, y2⟩
          simp only [segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
          have hrest := ih hl.2 (fun p hp => hlast p (List.mem_cons_of_mem _ hp))
          simp only [List.cons_append, segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨hl.1.1.1, hl.1.1.2⟩, hl.1.2⟩, hrest⟩

private theorem sliceSegments_bound (L : ThreadLayout) :
    ∀ (k : Nat) (p : Nat × Nat),
      p ∈ L.sliceSegments k → p.1 + p.2 ≤ L.slicesBase + k * L.sliceStride
  | 0, _, h => by cases h
  | k + 1, p, h => by
      simp only [ThreadLayout.sliceSegments, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with hp | rfl | rfl
      · have ih := sliceSegments_bound L k p hp
        have hstep : k * L.sliceStride ≤ (k + 1) * L.sliceStride := by
          rw [Nat.succ_mul]
          omega
        omega
      · simp only [ThreadLayout.stackStart, ThreadLayout.sliceStride]
        rw [Nat.succ_mul]
        omega
      · simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.sliceStride]
        rw [Nat.succ_mul]
        omega

/-- Exact count of RW `PT_LOAD` segments: `1` control segment + `2 * maxThreads` separate
per-thread stack and heap segments. -/
theorem segments_length (L : ThreadLayout) : L.segments.length = 1 + 2 * L.maxThreads := by
  have hlen : ∀ k, (L.sliceSegments k).length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        simp only [ThreadLayout.sliceSegments, List.length_append, List.length_cons, List.length_nil]
        omega
  simp only [ThreadLayout.segments, List.length_cons, hlen]
  omega

/-- Every valid `ThreadLayout` emits at most `maxThreadProgramHeaders` (`256`) ELF program headers. -/
theorem programCountWith_le_max (L : ThreadLayout) (hL : L.check = true) (hasRodata : Bool) :
    programCountWith L.segments.length hasRodata ≤ maxThreadProgramHeaders := by
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, hmaxT⟩, _⟩, _⟩, _⟩, _⟩ := hL
  rw [segments_length]
  have hm : maxSupportedThreads = 64 := rfl
  have hp : maxThreadProgramHeaders = 256 := rfl
  cases hasRodata <;> simp only [programCountWith, programCount, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Every `ThreadLayout` accepted by `check` produces valid, 4 KiB-aligned, strictly
increasing, non-overlapping RW `PT_LOAD` segments below `2^47` (separate stack and heap
segments per worker thread, separated by unmapped 4 KiB guard pages). -/
theorem segmentsOk_of_check (L : ThreadLayout) (hL : L.check = true) :
    segmentsOk L.segments = true := by
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨hminT, _⟩, _⟩, hs⟩, hr⟩, htot⟩ := hL
  have hd : ctrlBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hca_mod : L.ctrlArea % 0x1000 = 0 := pageAlign_mod _
  have hca_pos : 0 < L.ctrlArea := pageAlign_pos (by omega)
  have hsa_mod : L.stackArea % 0x1000 = 0 := pageAlign_mod _
  have hsa_pos : 0 < L.stackArea := pageAlign_pos (by omega)
  have hra_mod : L.regionArea % 0x1000 = 0 := pageAlign_mod _
  have hra_pos : 0 < L.regionArea := pageAlign_pos (by omega)
  have hstr_mod : L.sliceStride % 0x1000 = 0 := by
    simp only [ThreadLayout.sliceStride]
    omega
  have hsb_mod : L.slicesBase % 0x1000 = 0 := by
    simp only [ThreadLayout.slicesBase]
    omega
  have hgo : ∀ k ≤ L.maxThreads,
      segmentsOk ((ctrlBase, L.ctrlArea) :: L.sliceSegments k) = true := by
    intro k hk
    induction k with
    | zero =>
        simp only [ThreadLayout.sliceSegments, segmentsOk, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq]
        refine ⟨⟨by omega, hca_pos⟩, by omega⟩
    | succ m ih =>
        have ihm := ih (by omega)
        have hsn : (ctrlBase, L.ctrlArea) :: L.sliceSegments (m + 1) =
            ((ctrlBase, L.ctrlArea) :: L.sliceSegments m) ++
              [(L.stackStart m, L.stackArea), (L.regionStart m, L.regionArea)] := rfl
        rw [hsn]
        apply segmentsOk_append_pair ihm
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hmem
          · simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase]
            omega
          · have hb := sliceSegments_bound L m p hmem
            simpa [ThreadLayout.stackStart] using hb
        · simp only [ThreadLayout.stackStart]
          have hm : (m * L.sliceStride) % 0x1000 = 0 := by
            rw [Nat.mul_mod, hstr_mod, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact hsa_pos
        · simp only [ThreadLayout.regionStart]; omega
        · simp only [ThreadLayout.regionStart, ThreadLayout.stackStart]
          have hm : (m * L.sliceStride) % 0x1000 = 0 := by
            rw [Nat.mul_mod, hstr_mod, Nat.mul_zero, Nat.zero_mod]
          omega
        · exact hra_pos
        · have hmul : (m + 1) * L.sliceStride ≤ L.maxThreads * L.sliceStride :=
            Nat.mul_le_mul_right _ hk
          have hstep : m * L.sliceStride + L.sliceStride ≤ L.maxThreads * L.sliceStride := by
            rwa [Nat.succ_mul] at hmul
          have hstr_eq : L.sliceStride = L.stackArea + guardGap + L.regionArea + guardGap := rfl
          simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase]
          omega
  exact hgo L.maxThreads (Nat.le_refl _)

/-! ## 1b. Hardware Unmapped 4 KiB Guard-Page Proof (`guardGaps_unmapped`) -/

/-- A `PT_LOAD` (`kind = 1`) ELF program header maps virtual address `a`. -/
def PhdrMapsAddr (ph : Read.ProgramHeader) (a : Nat) : Prop :=
  ph.kind = 1 ∧ ph.address ≤ a ∧ a < ph.address + ph.memorySize

/-- Address `a` lies inside one of `ThreadLayout`'s 4 KiB unmapped MMU guard pages:
- Control-to-slice-0 guard page `[ctrlBase + ctrlArea, stackStart 0)`;
- Any worker `i < maxThreads`'s stack-to-heap guard page `[stackStart i + stackArea, regionStart i)`;
- Any worker `i < maxThreads`'s inter-slice guard page `[regionStart i + regionArea, stackStart (i + 1))`. -/
def InGuardGap (L : ThreadLayout) (a : Nat) : Prop :=
  (ctrlBase + L.ctrlArea ≤ a ∧ a < L.stackStart 0) ∨
  (∃ i < L.maxThreads, L.stackStart i + L.stackArea ≤ a ∧ a < L.regionStart i) ∨
  (∃ i < L.maxThreads, L.regionStart i + L.regionArea ≤ a ∧ a < L.stackStart (i + 1))

private theorem sliceSegments_mem_iff (L : ThreadLayout) :
    ∀ (k : Nat) (seg : Nat × Nat),
      seg ∈ L.sliceSegments k ↔
        ∃ j < k, seg = (L.stackStart j, L.stackArea) ∨ seg = (L.regionStart j, L.regionArea)
  | 0, seg => by simp [ThreadLayout.sliceSegments]
  | k + 1, seg => by
      simp only [ThreadLayout.sliceSegments, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, sliceSegments_mem_iff L k]
      constructor
      · rintro (⟨j, hj, h⟩ | rfl | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
        · exact ⟨k, Nat.lt_succ_self k, .inl rfl⟩
        · exact ⟨k, Nat.lt_succ_self k, .inr rfl⟩
      · rintro ⟨j, hj, h⟩
        by_cases hjk : j = k
        · subst hjk
          rcases h with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
        · exact .inl ⟨j, by omega, h⟩

private theorem inGuardGap_ge_ctrlEnd (L : ThreadLayout) {a : Nat} (hg : InGuardGap L a) :
    ctrlBase + L.ctrlArea ≤ a := by
  rcases hg with ⟨hlo, _⟩ | ⟨i, _, hlo, _⟩ | ⟨i, _, hlo, _⟩
  · exact hlo
  · simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hlo; omega
  · simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase] at hlo; omega

private theorem inGuardGap_not_in_slice (L : ThreadLayout) {a : Nat} (hg : InGuardGap L a)
    (j : Nat) :
    ¬ (L.stackStart j ≤ a ∧ a < L.stackStart j + L.stackArea) ∧
    ¬ (L.regionStart j ≤ a ∧ a < L.regionStart j + L.regionArea) := by
  have hstr_eq : L.sliceStride = L.stackArea + guardGap + L.regionArea + guardGap := rfl
  rcases hg with ⟨_, hhi⟩ | ⟨i, _, hlo, hhi⟩ | ⟨i, _, hlo, hhi⟩
  · constructor
    · rintro ⟨hs, _⟩
      simp only [ThreadLayout.stackStart] at hhi hs
      omega
    · rintro ⟨hr, _⟩
      simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hhi hr
      omega
  · constructor
    · rintro ⟨hs, hse⟩
      by_cases hij : i = j
      · subst hij; omega
      · by_cases hlt : i < j
        · have hle : (i + 1) * L.sliceStride ≤ j * L.sliceStride := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at hle
          simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hhi hs
          omega
        · have hgt : j < i := by omega
          have hle : (j + 1) * L.sliceStride ≤ i * L.sliceStride := Nat.mul_le_mul_right _ hgt
          rw [Nat.succ_mul] at hle
          simp only [ThreadLayout.stackStart] at hlo hse
          omega
    · rintro ⟨hr, hre⟩
      by_cases hij : i = j
      · subst hij; omega
      · by_cases hlt : i < j
        · have hle : (i + 1) * L.sliceStride ≤ j * L.sliceStride := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at hle
          simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hhi hr
          omega
        · have hgt : j < i := by omega
          have hle : (j + 1) * L.sliceStride ≤ i * L.sliceStride := Nat.mul_le_mul_right _ hgt
          rw [Nat.succ_mul] at hle
          simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hlo hre
          omega
  · constructor
    · rintro ⟨hs, hse⟩
      by_cases hle_ij : i + 1 ≤ j
      · have hle : (i + 1) * L.sliceStride ≤ j * L.sliceStride := Nat.mul_le_mul_right _ hle_ij
        simp only [ThreadLayout.stackStart] at hhi hs
        omega
      · have hji : j ≤ i := by omega
        have hle : j * L.sliceStride ≤ i * L.sliceStride := Nat.mul_le_mul_right _ hji
        simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hlo hse
        omega
    · rintro ⟨hr, hre⟩
      by_cases hle_ij : i + 1 ≤ j
      · have hle : (i + 1) * L.sliceStride ≤ j * L.sliceStride := Nat.mul_le_mul_right _ hle_ij
        simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hhi hr
        omega
      · have hji : j ≤ i := by omega
        have hle : j * L.sliceStride ≤ i * L.sliceStride := Nat.mul_le_mul_right _ hji
        simp only [ThreadLayout.regionStart, ThreadLayout.stackStart] at hlo hre
        omega

/-- **Hardware Unmapped 4 KiB Guard-Page Theorem (`guardGaps_unmapped`)**:
for any placement `p` whose file and optional `.rodata` segments stay below `dataBase`,
NO `PT_LOAD` program header in `expectedProgramsFor L.segments p` maps ANY address in
ANY 4 KiB guard page (`ctrl`↔`stack_0`, `stack_i`↔`region_i`, or `region_i`↔`stack_{i+1}`).
Every overflow into a guard page therefore triggers an immediate hardware `SIGSEGV`. -/
theorem guardGaps_unmapped (L : ThreadLayout) (p : Placement)
    (hFile : fileBase + p.fileSize ≤ dataBase)
    (hRo : p.hasRodata = true → rodataBase + p.rodataSize ≤ dataBase)
    {ph : Read.ProgramHeader} (hph : ph ∈ expectedProgramsFor L.segments p)
    {a : Nat} (hg : InGuardGap L a) :
    ¬ PhdrMapsAddr ph a := by
  intro ⟨hkind, hlo, hhi⟩
  have hge : ctrlBase + L.ctrlArea ≤ a := inGuardGap_ge_ctrlEnd L hg
  have hdb : ctrlBase = dataBase := rfl
  obtain ⟨h, hmem, rfl⟩ := List.mem_map.mp hph
  rcases programHeadersFor_mem_iff.mp hmem with rfl | ⟨hro, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
  · -- File RX PT_LOAD: ends at `fileBase + p.fileSize ≤ dataBase ≤ ctrlBase + ctrlArea ≤ a`
    simp only at hhi; omega
  · -- Optional .rodata PT_LOAD: ends at `rodataBase + p.rodataSize ≤ dataBase ≤ a`
    have hr := hRo hro
    simp only at hhi; omega
  · -- RW zero-filled PT_LOAD: either `(ctrlBase, ctrlArea)` or `(stackStart j, stackArea)` or `(regionStart j, regionArea)`
    rcases List.mem_cons.mp hseg with rfl | hslice
    · simp only at hhi; omega
    · obtain ⟨j, _, hj⟩ := (sliceSegments_mem_iff L L.maxThreads seg).mp hslice
      have hnot := inGuardGap_not_in_slice L hg j
      rcases hj with rfl | rfl
      · exact hnot.1 ⟨hlo, hhi⟩
      · exact hnot.2 ⟨hlo, hhi⟩
  · -- PT_NOTE (`kind = 4 ≠ 1`)
    simp only at hkind; omega
  · -- PT_GNU_STACK (`kind = 0x6474e551 ≠ 1`)
    simp only at hkind; omega

/-! ## 2. Worker Writable Regions & Pairwise Disjointness -/

/-- Worker `i`'s contiguous stack segment `[stackStart i, stackStart i + stackArea)`. -/
def stackSegment (L : ThreadLayout) (i : Nat) : Segment :=
  ⟨L.stackStart i, L.stackArea⟩

/-- Worker `i`'s contiguous heap region segment `[regionStart i, regionStart i + regionArea)`. -/
def regionSegment (L : ThreadLayout) (i : Nat) : Segment :=
  ⟨L.regionStart i, L.regionArea⟩

/-- Worker `i`'s 64-byte cache-line-aligned slot `[slotAddr i, slotAddr i + 64)`. -/
def slotSegment (i : Nat) : Segment :=
  ⟨ThreadLayout.slotAddr i, slotStride⟩

/-- Complete writable footprint owned exclusively by worker `i`:
`stackSegment L i ∪ regionSegment L i ∪ slotSegment i`. -/
def workerRegion (L : ThreadLayout) (i : Nat) : Region :=
  (Region.ofSegment (stackSegment L i)).union
    ((Region.ofSegment (regionSegment L i)).union (Region.ofSegment (slotSegment i)))

/-- Shared read-only address space during parallel execution:
- all addresses below `dataBase` (`.text`, `.rodata` at `rodataBase`, shell rodata / seccomp BPF);
- the 64-byte immutable launch-argument header `[ctrlBase, ctrlBase + 64)`. -/
def roMem (a : Nat) : Prop :=
  a < dataBase ∨ (ctrlBase ≤ a ∧ a < ctrlBase + 64)

private theorem stack_lt_region (L : ThreadLayout) (i : Nat) :
    (stackSegment L i).base + (stackSegment L i).size ≤ (regionSegment L i).base := by
  simp only [stackSegment, regionSegment, ThreadLayout.regionStart]
  omega

private theorem region_lt_next_stack (L : ThreadLayout) {i j : Nat} (hlt : i < j) :
    (regionSegment L i).base + (regionSegment L i).size ≤ (stackSegment L j).base := by
  simp only [regionSegment, stackSegment, ThreadLayout.regionStart,
    ThreadLayout.stackStart, ThreadLayout.sliceStride]
  have hle : (i + 1) * (L.stackArea + guardGap + L.regionArea + guardGap) ≤
      j * (L.stackArea + guardGap + L.regionArea + guardGap) :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.succ_mul] at hle
  omega

private theorem slot_lt_stack (L : ThreadLayout) {i j : Nat} (hi : i < L.maxThreads) :
    (slotSegment i).base + (slotSegment i).size ≤ (stackSegment L j).base := by
  simp only [slotSegment, ThreadLayout.slotAddr, slotBase, slotStride,
    stackSegment, ThreadLayout.stackStart, ThreadLayout.slicesBase]
  have hca : 64 + L.maxThreads * 64 ≤ L.ctrlArea := pageAlign_ge _
  have hmul : (i + 1) * 64 ≤ L.maxThreads * 64 := Nat.mul_le_mul_right 64 hi
  rw [Nat.succ_mul] at hmul
  omega

private theorem slot_disjoint_of_ne {i j : Nat} (hne : i ≠ j) :
    (slotSegment i).disjoint (slotSegment j) := by
  by_cases hlt : i < j
  · apply Segment.disjoint_of_le
    simp only [slotSegment, ThreadLayout.slotAddr, slotStride]
    have hle : (i + 1) * 64 ≤ j * 64 := Nat.mul_le_mul_right 64 hlt
    rw [Nat.succ_mul] at hle
    omega
  · have hgt : j < i := by omega
    apply Segment.disjoint_of_ge
    simp only [slotSegment, ThreadLayout.slotAddr, slotStride]
    have hle : (j + 1) * 64 ≤ i * 64 := Nat.mul_le_mul_right 64 hgt
    rw [Nat.succ_mul] at hle
    omega

/-- **Pairwise Disjointness Theorem (`layout_disjoint`)**:
for any `ThreadLayout` and any two distinct worker threads `i ≠ j < L.maxThreads`,
their complete writable footprints `(stack_i ∪ region_i ∪ slot_i)` and
`(stack_j ∪ region_j ∪ slot_j)` are strictly disjoint. -/
theorem layout_disjoint (L : ThreadLayout) {i j : Nat}
    (hi : i < L.maxThreads) (hj : j < L.maxThreads) (hne : i ≠ j) :
    (workerRegion L i).disjoint (workerRegion L j) := by
  have hss : (stackSegment L i).disjoint (stackSegment L j) := by
    by_cases hlt : i < j
    · exact Segment.disjoint_of_le (Nat.le_trans (stack_lt_region L i)
        (Nat.le_trans (Nat.le_add_right _ _) (region_lt_next_stack L hlt)))
    · exact Segment.disjoint_of_ge (Nat.le_trans (stack_lt_region L j)
        (Nat.le_trans (Nat.le_add_right _ _) (region_lt_next_stack L (by omega))))
  have hsr : (stackSegment L i).disjoint (regionSegment L j) := by
    by_cases hlt : i < j
    · exact Segment.disjoint_of_le (Nat.le_trans (stack_lt_region L i)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (region_lt_next_stack L hlt)
            (Nat.le_trans (Nat.le_add_right _ _) (stack_lt_region L j)))))
    · exact Segment.disjoint_of_ge (region_lt_next_stack L (by omega))
  have hrs : (regionSegment L i).disjoint (stackSegment L j) := by
    by_cases hlt : i < j
    · exact Segment.disjoint_of_le (region_lt_next_stack L hlt)
    · exact Segment.disjoint_of_ge (Nat.le_trans (stack_lt_region L j)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (region_lt_next_stack L (by omega))
            (Nat.le_trans (Nat.le_add_right _ _) (stack_lt_region L i)))))
  have hrr : (regionSegment L i).disjoint (regionSegment L j) := by
    by_cases hlt : i < j
    · exact Segment.disjoint_of_le (Nat.le_trans (region_lt_next_stack L hlt)
        (Nat.le_trans (Nat.le_add_right _ _) (stack_lt_region L j)))
    · exact Segment.disjoint_of_ge (Nat.le_trans (region_lt_next_stack L (by omega))
        (Nat.le_trans (Nat.le_add_right _ _) (stack_lt_region L i)))
  have hsls_ij : (slotSegment i).disjoint (stackSegment L j) :=
    Segment.disjoint_of_le (slot_lt_stack L hi)
  have hslr_ij : (slotSegment i).disjoint (regionSegment L j) :=
    Segment.disjoint_of_le (Nat.le_trans (slot_lt_stack L hi)
      (Nat.le_trans (Nat.le_add_right _ _) (stack_lt_region L j)))
  have hsls_ji : (stackSegment L i).disjoint (slotSegment j) :=
    Segment.disjoint_of_ge (slot_lt_stack L hj)
  have hslr_ji : (regionSegment L i).disjoint (slotSegment j) :=
    Segment.disjoint_of_ge (Nat.le_trans (slot_lt_stack L hj)
      (Nat.le_trans (Nat.le_add_right _ _) (stack_lt_region L i)))
  have hsl : (slotSegment i).disjoint (slotSegment j) := slot_disjoint_of_ne hne
  unfold workerRegion
  apply Region.union_disjoint_left
  · apply Region.union_disjoint_right (Region.ofSegment_disjoint hss)
    exact Region.union_disjoint_right (Region.ofSegment_disjoint hsr) (Region.ofSegment_disjoint hsls_ji)
  · apply Region.union_disjoint_left
    · apply Region.union_disjoint_right (Region.ofSegment_disjoint hrs)
      exact Region.union_disjoint_right (Region.ofSegment_disjoint hrr) (Region.ofSegment_disjoint hslr_ji)
    · apply Region.union_disjoint_right (Region.ofSegment_disjoint hsls_ij)
      exact Region.union_disjoint_right (Region.ofSegment_disjoint hslr_ij) (Region.ofSegment_disjoint hsl)

/-- **Read-Only Disjointness Theorem (`layout_roDisjoint`)**:
every worker `i`'s writable footprint `workerRegion L i` is strictly disjoint from shared
read-only memory `roMem` (`.text`, `.rodata`, shell rodata, and the immutable launch header). -/
theorem layout_roDisjoint (L : ThreadLayout) (i : Nat) :
    RoDisjoint roMem (workerRegion L i) := by
  intro a hro hmem
  have hca : 64 ≤ L.ctrlArea := Nat.le_trans (Nat.le_add_right 64 _) (pageAlign_ge _)
  have hge64 : ctrlBase + 64 ≤ a := by
    unfold workerRegion at hmem
    rcases (Region.union_contains _ _ a).1 hmem with hs | hrest
    · have hc := (Region.ofSegment_contains _ a).1 hs
      simp only [stackSegment, ThreadLayout.stackStart, ThreadLayout.slicesBase,
        Segment.contains] at hc
      omega
    · rcases (Region.union_contains _ _ a).1 hrest with hr | hsl
      · have hc := (Region.ofSegment_contains _ a).1 hr
        simp only [regionSegment, ThreadLayout.regionStart, ThreadLayout.stackStart,
          ThreadLayout.slicesBase, Segment.contains] at hc
        omega
      · have hc := (Region.ofSegment_contains _ a).1 hsl
        simp only [slotSegment, ThreadLayout.slotAddr, slotBase, Segment.contains] at hc
        omega
  have hdb : ctrlBase = dataBase := rfl
  rcases hro with hlt | ⟨_, hlt64⟩ <;> omega

/-! ## 3. Per-Thread `X86.Driver.CanonicalOk` Contract -/

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-- **Per-Thread Driver Contract (`threadDriver_canonicalOk`)**:
for any valid `ThreadLayout`, EVERY worker thread `i < L.maxThreads` enters `cx_init` and
`cx_<root>` satisfying ALL clauses of `X86.Driver.CanonicalOk` on its own disjoint stack and
heap region. -/
theorem threadDriver_canonicalOk (L : ThreadLayout) (hL : L.check = true)
    {i textOffset textSize ret : Nat} (hi : i < L.maxThreads)
    (hText : fileBase + textOffset + textSize ≤ ret) (hRet : ret < dataBase)
    (init : Word → UInt8) (flags : ByteEval.Flags) (other : GPR → Word) :
    (L.driverAt i textOffset ret init flags other).CanonicalOk textSize := by
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, h16⟩, hs⟩, hr⟩, htot⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hcb : ctrlBase = 268435456 := rfl
  have hf : fileBase = 4194304 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hstr_eq : L.sliceStride = L.stackArea + guardGap + L.regionArea + guardGap := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := pageAlign_ge _
  have hsa_hi : L.stackArea < L.stack + scratch + 4096 := pageAlign_lt _
  have hsa_16 : L.stackArea % 16 = 0 := by
    have hm : L.stackArea % 0x1000 = 0 := pageAlign_mod _
    omega
  have hra_lo : L.region ≤ L.regionArea := pageAlign_ge _
  have hca_mod : L.ctrlArea % 16 = 0 := by
    have hm : L.ctrlArea % 0x1000 = 0 := pageAlign_mod _
    omega
  have hstr_16 : L.sliceStride % 16 = 0 := by
    have hra_m : L.regionArea % 0x1000 = 0 := pageAlign_mod _
    omega
  have hmul_le : i * L.sliceStride + L.sliceStride ≤ L.maxThreads * L.sliceStride := by
    have h := Nat.mul_le_mul_right L.sliceStride hi
    rwa [Nat.succ_mul] at h
  have hst_ge : dataBase ≤ L.stackStart i := by
    simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase]; omega
  have hst_16 : L.stackStart i % 16 = 0 := by
    have hm : (i * L.sliceStride) % 16 = 0 := by
      rw [Nat.mul_mod, hstr_16, Nat.mul_zero, Nat.zero_mod]
    simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase]
    omega
  have hreg_end : L.regionStart i + L.region ≤ dataBase + maxDataBytes := by
    simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase]
    omega
  have hreg_mod : L.regionStart i % 8 = 0 := by
    simp only [ThreadLayout.regionStart]
    omega
  have hst_top : L.stackTop i = L.stackStart i + L.stackArea - scratch := rfl
  have hreg_start : L.regionStart i = L.stackStart i + L.stackArea + guardGap := rfl
  have hbase : (UInt64.ofNat (fileBase + textOffset)).toNat = fileBase + textOffset :=
    toNat_small (by omega)
  have hreg : (UInt64.ofNat (L.regionStart i)).toNat = L.regionStart i :=
    toNat_small (by omega)
  have hsize : (UInt64.ofNat L.region).toNat = L.region := toNat_small (by omega)
  have hbud : (UInt64.ofNat L.budget).toNat = L.budget :=
    toNat_small (by simp only [ThreadLayout.budget, stackReserve]; omega)
  have hsp : (UInt64.ofNat (L.stackTop i - 8)).toNat = L.stackTop i - 8 :=
    toNat_small (by omega)
  have hret : (UInt64.ofNat ret).toNat = ret := toNat_small (by omega)
  have hsub : (UInt64.ofNat ret - UInt64.ofNat (fileBase + textOffset)).toNat =
      ret - (fileBase + textOffset) := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hret, hbase]
    · rw [UInt64.le_iff_toNat_le, hret, hbase]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [ThreadLayout.driverAt, hbase, hreg, hsize, hbud, hsp, hret, hsub] <;>
    (try simp only [ThreadLayout.budget, stackReserve]) <;>
    omega

/-- Specialization of `threadDriver_canonicalOk` to any `ThreadShell.Certified` executable:
every worker thread `i < input.layout.maxThreads` and every export call (`cx_init` and `root`)
satisfies `X86.Driver.CanonicalOk`. -/
theorem certified_threadDriver_canonicalOk {input : ThreadInput} (cert : ThreadShell.Certified input)
    {i : Nat} (hi : i < input.layout.maxThreads) {c : Call} (hc : c ∈ cert.checked.plan.calls) :
    (input.layout.driver i cert.checked.plan.placement.textOffset c.ret).CanonicalOk
      cert.checked.plan.placement.textSize :=
  threadDriver_canonicalOk input.layout cert.layoutOk hi (cert.callsInText c hc).1
    (cert.callsInText c hc).2 (fun _ => 0) {} (fun _ => 0)

/-! ## 4. Seccomp Confinement Agreement -/

/-- Every post-confinement syscall emitted by `threadShell` (`clone` with `safeCloneFlags`,
`futex` with `futexWait`, `exit`, `exit_group`, `write` to stdout/stderr) is permitted by
`threadSeccompBpf`. -/
theorem threadShell_postConfine_seccomp_allowed :
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrClone, arg0Lo := safeCloneFlags, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrFutex, arg0Lo := 0, arg0Hi := 0, arg1Lo := futexWait, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrExit, arg0Lo := 0, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrExitGroup, arg0Lo := 0, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrWrite, arg0Lo := 1, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrWrite, arg0Lo := 2, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetAllow := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [threadSeccompBpf_sound]; decide)

/-! ## 5. Real x86-64 `ByteEval` Machine-Code Simulation of Key `ThreadShell` Blocks -/

/-- Encode an instruction array of a `Shell.Block` into raw x86-64 bytes. -/
def encodeBlockInstrs (is : Array Shell.Instr) : ByteArray :=
  (is.foldl (fun (c : Shell.Chunk) i => c.append (Shell.encodeInstr i))
    ({ bytes := .empty, fixups := #[] } : Shell.Chunk)).bytes

/-- Real encoded x86-64 bytes of `TB.joinSlot` (`(threadShell s).blocks[29].instructions`). -/
def joinSlotBytes (s : ThreadSpec) : ByteArray :=
  encodeBlockInstrs ((threadShell s).blocks[TB.joinSlot]'(by rw [threadShell_blocks_size]; decide)).instructions

/-- Real encoded x86-64 bytes of `TB.reduceCombine` (`(threadShell s).blocks[38].instructions`). -/
def reduceCombineBytes (s : ThreadSpec) : ByteArray :=
  encodeBlockInstrs ((threadShell s).blocks[TB.reduceCombine]'(by rw [threadShell_blocks_size]; decide)).instructions

private def joinSlotRef : ByteArray := encodeBlockInstrs joinSlotInstrs
private def reduceSumRef : ByteArray := encodeBlockInstrs (reduceCombineInstrs .sum)
private def reduceXorRef : ByteArray := encodeBlockInstrs (reduceCombineInstrs .xor)

private theorem joinSlotBytes_eq (s : ThreadSpec) : joinSlotBytes s = joinSlotRef := by
  unfold joinSlotBytes joinSlotRef
  rw [threadShell_joinSlot_instrs]

private theorem reduceCombineBytes_sum (s : ThreadSpec) (hr : s.reduce = .sum) :
    reduceCombineBytes s = reduceSumRef := by
  unfold reduceCombineBytes reduceSumRef
  rw [threadShell_reduceCombine_instrs, hr]

private theorem reduceCombineBytes_xor (s : ThreadSpec) (hr : s.reduce = .xor) :
    reduceCombineBytes s = reduceXorRef := by
  unfold reduceCombineBytes reduceXorRef
  rw [threadShell_reduceCombine_instrs, hr]

private theorem rip_sub_toNat (base : Word) (n : Nat) (hn : n < 2 ^ 64) :
    ((base + UInt64.ofNat n) - base).toNat = n := by
  have hsub : base + UInt64.ofNat n - base = UInt64.ofNat n := by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub, UInt64.toNat_ofNat_of_lt' hn]

private theorem rip_add_ofNat (base : Word) (a b : Nat) :
    (base + UInt64.ofNat a) + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]

private theorem byteEval_run_succ {text : ByteArray} {base : Word} {n : Nat}
    {st st1 st2 : ByteEval.State}
    (h1 : ByteEval.step text base st = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (n + 1) st = .ok st2 := by
  simp only [ByteEval.run, h1, bind, Except.bind, h2]

private theorem readReg_setReg_eq (c : Core) (r : GPR) (v : Word) :
    (c.setReg r v).readReg r = v := by
  simp [Core.readReg, Core.setReg, Registers.set]

private theorem readReg_setReg_ne (c : Core) {r₁ r₂ : GPR} (h : r₁ ≠ r₂) (v : Word) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by
  simp [Core.readReg, Core.setReg, Registers.set, Ne.symm h]

private theorem jsDec0 : Decode.decodeAt joinSlotRef 0 = some {
  length := 3
  operation := .op { mn := .mov, w := .w64, form := .MR, src := .w64 } [.reg .rbp, .reg .r12] } := by
  decide +kernel

private theorem jsDec1 : Decode.decodeAt joinSlotRef 3 = some {
  length := 4
  operation := .op { mn := .shl, w := .w64, form := .MI, src := .w64 } [.reg .rbp, .imm 6] } := by
  decide +kernel

private theorem jsDec2 : Decode.decodeAt joinSlotRef 7 = some {
  length := 5
  operation := .op { mn := .mov, w := .w32, form := .OI, src := .w32 }
    [.reg .rcx, .imm (UInt64.ofNat slotBase)] } := by
  decide +kernel

private theorem jsDec3 : Decode.decodeAt joinSlotRef 12 = some {
  length := 3
  operation := .op { mn := .add, w := .w64, form := .MR, src := .w64 } [.reg .rbp, .reg .rcx] } := by
  decide +kernel

private theorem joinSlotRef_size : joinSlotRef.size = 15 := by decide +kernel

/-- **Real x86-64 `ByteEval` simulation of `TB.joinSlot` (`blocks[29]`)**:
decoding and executing all 4 encoded x86-64 instructions (15 bytes) computes the exact
cache-line-aligned per-thread slot address `rbp' = (r12 <<< 6) + slotBase`, preserves memory
and `r12`/`r13`/`r14`/`r15`, and advances `rip` by 15. -/
theorem joinSlot_byteEval (s : ThreadSpec) (textBase : Word) (st : ByteEval.State)
    (hrip : st.rip = textBase) :
    ∃ st',
      ByteEval.run (joinSlotBytes s) textBase 4 st = .ok st' ∧
      st'.rip = textBase + UInt64.ofNat (joinSlotBytes s).size ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rbp = (st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase ∧
      st'.core.readReg .r12 = st.core.readReg .r12 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      st'.core.readReg .r15 = st.core.readReg .r15 := by
  rw [joinSlotBytes_eq]
  have hrip0 : st.rip = textBase + UInt64.ofNat 0 := by rw [hrip]; exact (UInt64.add_zero textBase).symm
  let tid := st.core.readReg .r12
  let c1 := st.core.setReg .rbp tid
  let c2 := c1.setReg .rbp (tid <<< 6)
  let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
  let c4 := c3.setReg .rbp ((tid <<< 6) + UInt64.ofNat slotBase)
  have hs0 : ∃ fl0, ByteEval.step joinSlotRef textBase st =
      .ok { core := c1, rip := textBase + UInt64.ofNat 3, flags := fl0 } := by
    have hstep : ∃ fl', ({ mn := .mov, w := .w64, form := .MR, src := .w64 } : Op).exec
        [.reg .rbp, .reg .r12] st.core st.flags = .ok (c1, fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, hrip0, rip_sub_toNat textBase 0 (by decide), jsDec0, ByteEval.execute,
      rip_add_ofNat, hstep, Except.mapError, bind, Except.bind, pure, Except.pure]
  obtain ⟨fl0, hs0⟩ := hs0
  have hs1 : ∃ fl1, ByteEval.step joinSlotRef textBase
      { core := c1, rip := textBase + UInt64.ofNat 3, flags := fl0 } =
      .ok { core := c2, rip := textBase + UInt64.ofNat 7, flags := fl1 } := by
    have hrbp1 : c1.readReg .rbp = tid := readReg_setReg_eq st.core .rbp tid
    have hstep : ∃ fl', ({ mn := .shl, w := .w64, form := .MI, src := .w64 } : Op).exec
        [.reg .rbp, .imm 6] c1 fl0 = .ok (c1.setReg .rbp (c1.readReg .rbp <<< 6), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 3 (by decide), jsDec1, ByteEval.execute,
      rip_add_ofNat, hstep, hrbp1, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl1, hs1⟩ := hs1
  have hs2 : ∃ fl2, ByteEval.step joinSlotRef textBase
      { core := c2, rip := textBase + UInt64.ofNat 7, flags := fl1 } =
      .ok { core := c3, rip := textBase + UInt64.ofNat 12, flags := fl2 } := by
    have htrunc : Width.w32.truncate (UInt64.ofNat slotBase) = UInt64.ofNat slotBase := by decide
    have hstep : ∃ fl', ({ mn := .mov, w := .w32, form := .OI, src := .w32 } : Op).exec
        [.reg .rcx, .imm (UInt64.ofNat slotBase)] c2 fl1 =
        .ok (c2.setReg .rcx (Width.w32.truncate (UInt64.ofNat slotBase)), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 7 (by decide), jsDec2, ByteEval.execute,
      rip_add_ofNat, hstep, htrunc, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl2, hs2⟩ := hs2
  have hs3 : ∃ fl3, ByteEval.step joinSlotRef textBase
      { core := c3, rip := textBase + UInt64.ofNat 12, flags := fl2 } =
      .ok { core := c4, rip := textBase + UInt64.ofNat 15, flags := fl3 } := by
    have hrbp3 : c3.readReg .rbp = tid <<< 6 := by
      simp [c3, readReg_setReg_ne, c2, readReg_setReg_eq]
    have hrcx3 : c3.readReg .rcx = UInt64.ofNat slotBase := readReg_setReg_eq c2 .rcx _
    have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MR, src := .w64 } : Op).exec
        [.reg .rbp, .reg .rcx] c3 fl2 =
        .ok (c3.setReg .rbp (c3.readReg .rbp + c3.readReg .rcx), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 12 (by decide), jsDec3, ByteEval.execute,
      rip_add_ofNat, hstep, hrbp3, hrcx3, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl3, hs3⟩ := hs3
  refine ⟨{ core := c4, rip := textBase + UInt64.ofNat 15, flags := fl3 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
      (byteEval_run_succ hs3 rfl)))
  · rw [joinSlotRef_size]
  · rfl
  · exact readReg_setReg_eq c3 .rbp _
  · simp [c4, c3, c2, c1, readReg_setReg_ne]
  · simp [c4, c3, c2, c1, readReg_setReg_ne]
  · simp [c4, c3, c2, c1, readReg_setReg_ne]
  · simp [c4, c3, c2, c1, readReg_setReg_ne]

private theorem rcSumDec0 : Decode.decodeAt reduceSumRef 0 = some {
  length := 4
  operation := .op { mn := .mov, w := .w64, form := .RM, src := .w64 }
    [.reg .rdx, .mem { base := some .rbp, index := none, scale := .one, displacement := 16 }] } := by
  decide +kernel

private theorem rcSumDec1 : Decode.decodeAt reduceSumRef 4 = some {
  length := 3
  operation := .op { mn := .add, w := .w64, form := .MR, src := .w64 } [.reg .r15, .reg .rdx] } := by
  decide +kernel

private theorem rcSumDec2 : Decode.decodeAt reduceSumRef 7 = some {
  length := 4
  operation := .op { mn := .add, w := .w64, form := .MI8, src := .w64 } [.reg .r12, .imm 1] } := by
  decide +kernel

private theorem reduceSumRef_size : reduceSumRef.size = 11 := by decide +kernel

private theorem rcXorDec0 : Decode.decodeAt reduceXorRef 0 = some {
  length := 4
  operation := .op { mn := .mov, w := .w64, form := .RM, src := .w64 }
    [.reg .rdx, .mem { base := some .rbp, index := none, scale := .one, displacement := 16 }] } := by
  decide +kernel

private theorem rcXorDec1 : Decode.decodeAt reduceXorRef 4 = some {
  length := 3
  operation := .op { mn := .xor, w := .w64, form := .MR, src := .w64 } [.reg .r15, .reg .rdx] } := by
  decide +kernel

private theorem rcXorDec2 : Decode.decodeAt reduceXorRef 7 = some {
  length := 4
  operation := .op { mn := .add, w := .w64, form := .MI8, src := .w64 } [.reg .r12, .imm 1] } := by
  decide +kernel

private theorem reduceXorRef_size : reduceXorRef.size = 11 := by decide +kernel

private theorem load64_mem_exec (dst : GPR) (a : MemAddr) (core : Core) (flags : ByteEval.Flags)
    (v : Word) (hr : core.memory.read? .w64 (a.eval core) = .ok v) :
    ∃ fl', ({ mn := .mov, w := .w64, form := .RM, src := .w64 } : Op).exec
        [.reg dst, .mem a] core flags = .ok (core.setReg dst v, fl') := by
  simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.movDesc, Table.regSlot, Table.rmSlot,
    Table.moveSem, readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits,
    writeImplicits, hr, bind, Except.bind, Except.mapError, pure, Except.pure,
    List.headD, List.filterMap, List.append_nil]
  exact ⟨_, rfl⟩

/-- Binary reduction step semantics for `ReduceOp`. -/
def reduceStep : ReduceOp → Word → Word → Word
  | .sum, acc, v => acc + v
  | .xor, acc, v => acc ^^^ v

/-- Fold `reduceStep` across a list of per-thread 64-bit results from initial accumulator `0`. -/
def reduceEval (op : ReduceOp) (vals : List Word) : Word :=
  vals.foldl (reduceStep op) 0

/-- **Real x86-64 `ByteEval` simulation of `TB.reduceCombine` (`blocks[38]`)**:
for BOTH `ReduceOp.sum` and `ReduceOp.xor`, decoding and executing all 3 encoded x86-64
instructions (11 bytes) loads `v := [rbp + 16]` (`resultSlot[i]`), updates `r15' = reduceStep s.reduce r15 v`,
advances `r12' = r12 + 1`, preserves memory and `r13`/`r14`/`rbp`, and advances `rip` by 11. -/
theorem reduceCombine_byteEval (s : ThreadSpec) (textBase : Word) (st : ByteEval.State) (v : Word)
    (hrip : st.rip = textBase)
    (hread : st.core.memory.read? .w64 (st.core.readReg .rbp + 16) = .ok v) :
    ∃ st',
      ByteEval.run (reduceCombineBytes s) textBase 3 st = .ok st' ∧
      st'.rip = textBase + UInt64.ofNat (reduceCombineBytes s).size ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .r15 = reduceStep s.reduce (st.core.readReg .r15) v ∧
      st'.core.readReg .r12 = st.core.readReg .r12 + 1 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      st'.core.readReg .rbp = st.core.readReg .rbp := by
  have hrip0 : st.rip = textBase + UInt64.ofNat 0 := by rw [hrip]; exact (UInt64.add_zero textBase).symm
  have haddr : MemAddr.eval { base := some .rbp, displacement := 16 } st.core =
      st.core.readReg .rbp + 16 := by
    simp [MemAddr.eval, signExtend32]
  have hr0 : st.core.memory.read? .w64
      (MemAddr.eval { base := some .rbp, displacement := 16 } st.core) = .ok v := by
    rw [haddr]; exact hread
  obtain ⟨fl0, hop0⟩ := load64_mem_exec .rdx { base := some .rbp, displacement := 16 } st.core st.flags v hr0
  let c1 := st.core.setReg .rdx v
  have hc1_rdx : c1.readReg .rdx = v := readReg_setReg_eq st.core .rdx v
  have hc1_r15 : c1.readReg .r15 = st.core.readReg .r15 := readReg_setReg_ne st.core (by decide) v
  cases hred : s.reduce with
  | sum =>
      rw [reduceCombineBytes_sum s hred]
      let c2 := c1.setReg .r15 (st.core.readReg .r15 + v)
      let c3 := c2.setReg .r12 (st.core.readReg .r12 + 1)
      have hs0 : ByteEval.step reduceSumRef textBase st =
          .ok { core := c1, rip := textBase + UInt64.ofNat 4, flags := fl0 } := by
        simp only [ByteEval.step, hrip0, rip_sub_toNat textBase 0 (by decide), rcSumDec0,
          ByteEval.execute, rip_add_ofNat, hop0, Except.mapError, bind, Except.bind, pure, Except.pure]
        rfl
      have hs1 : ∃ fl1, ByteEval.step reduceSumRef textBase
          { core := c1, rip := textBase + UInt64.ofNat 4, flags := fl0 } =
          .ok { core := c2, rip := textBase + UInt64.ofNat 7, flags := fl1 } := by
        have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MR, src := .w64 } : Op).exec
            [.reg .r15, .reg .rdx] c1 fl0 =
            .ok (c1.setReg .r15 (c1.readReg .r15 + c1.readReg .rdx), fl') := ⟨_, rfl⟩
        obtain ⟨fl', hstep⟩ := hstep
        refine ⟨fl', ?_⟩
        simp only [ByteEval.step, rip_sub_toNat textBase 4 (by decide), rcSumDec1, ByteEval.execute,
          rip_add_ofNat, hstep, hc1_r15, hc1_rdx, Except.mapError, bind, Except.bind, pure, Except.pure]
        rfl
      obtain ⟨fl1, hs1⟩ := hs1
      have hs2 : ∃ fl2, ByteEval.step reduceSumRef textBase
          { core := c2, rip := textBase + UInt64.ofNat 7, flags := fl1 } =
          .ok { core := c3, rip := textBase + UInt64.ofNat 11, flags := fl2 } := by
        have hc2_r12 : c2.readReg .r12 = st.core.readReg .r12 := by
          simp [c2, c1, readReg_setReg_ne]
        have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MI8, src := .w64 } : Op).exec
            [.reg .r12, .imm 1] c2 fl1 =
            .ok (c2.setReg .r12 (c2.readReg .r12 + 1), fl') := ⟨_, rfl⟩
        obtain ⟨fl', hstep⟩ := hstep
        refine ⟨fl', ?_⟩
        simp only [ByteEval.step, rip_sub_toNat textBase 7 (by decide), rcSumDec2, ByteEval.execute,
          rip_add_ofNat, hstep, hc2_r12, Except.mapError, bind, Except.bind, pure, Except.pure]
        rfl
      obtain ⟨fl2, hs2⟩ := hs2
      refine ⟨{ core := c3, rip := textBase + UInt64.ofNat 11, flags := fl2 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 rfl))
      · rw [reduceSumRef_size]
      · rfl
      · simp [reduceStep, c3, c2, readReg_setReg_ne, readReg_setReg_eq]
      · exact readReg_setReg_eq c2 .r12 _
      · simp [c3, c2, c1, readReg_setReg_ne]
      · simp [c3, c2, c1, readReg_setReg_ne]
      · simp [c3, c2, c1, readReg_setReg_ne]
  | xor =>
      rw [reduceCombineBytes_xor s hred]
      let c2 := c1.setReg .r15 (st.core.readReg .r15 ^^^ v)
      let c3 := c2.setReg .r12 (st.core.readReg .r12 + 1)
      have hs0 : ByteEval.step reduceXorRef textBase st =
          .ok { core := c1, rip := textBase + UInt64.ofNat 4, flags := fl0 } := by
        simp only [ByteEval.step, hrip0, rip_sub_toNat textBase 0 (by decide), rcXorDec0,
          ByteEval.execute, rip_add_ofNat, hop0, Except.mapError, bind, Except.bind, pure, Except.pure]
        rfl
      have hs1 : ∃ fl1, ByteEval.step reduceXorRef textBase
          { core := c1, rip := textBase + UInt64.ofNat 4, flags := fl0 } =
          .ok { core := c2, rip := textBase + UInt64.ofNat 7, flags := fl1 } := by
        have hstep : ∃ fl', ({ mn := .xor, w := .w64, form := .MR, src := .w64 } : Op).exec
            [.reg .r15, .reg .rdx] c1 fl0 =
            .ok (c1.setReg .r15 (c1.readReg .r15 ^^^ c1.readReg .rdx), fl') := ⟨_, rfl⟩
        obtain ⟨fl', hstep⟩ := hstep
        refine ⟨fl', ?_⟩
        simp only [ByteEval.step, rip_sub_toNat textBase 4 (by decide), rcXorDec1, ByteEval.execute,
          rip_add_ofNat, hstep, hc1_r15, hc1_rdx, Except.mapError, bind, Except.bind, pure, Except.pure]
        rfl
      obtain ⟨fl1, hs1⟩ := hs1
      have hs2 : ∃ fl2, ByteEval.step reduceXorRef textBase
          { core := c2, rip := textBase + UInt64.ofNat 7, flags := fl1 } =
          .ok { core := c3, rip := textBase + UInt64.ofNat 11, flags := fl2 } := by
        have hc2_r12 : c2.readReg .r12 = st.core.readReg .r12 := by
          simp [c2, c1, readReg_setReg_ne]
        have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MI8, src := .w64 } : Op).exec
            [.reg .r12, .imm 1] c2 fl1 =
            .ok (c2.setReg .r12 (c2.readReg .r12 + 1), fl') := ⟨_, rfl⟩
        obtain ⟨fl', hstep⟩ := hstep
        refine ⟨fl', ?_⟩
        simp only [ByteEval.step, rip_sub_toNat textBase 7 (by decide), rcXorDec2, ByteEval.execute,
          rip_add_ofNat, hstep, hc2_r12, Except.mapError, bind, Except.bind, pure, Except.pure]
        rfl
      obtain ⟨fl2, hs2⟩ := hs2
      refine ⟨{ core := c3, rip := textBase + UInt64.ofNat 11, flags := fl2 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 rfl))
      · rw [reduceXorRef_size]
      · rfl
      · simp [reduceStep, c3, c2, readReg_setReg_ne, readReg_setReg_eq]
      · exact readReg_setReg_eq c2 .r12 _
      · simp [c3, c2, c1, readReg_setReg_ne]
      · simp [c3, c2, c1, readReg_setReg_ne]
      · simp [c3, c2, c1, readReg_setReg_ne]

/-! ## 6. End-to-End Bridge to `IxCC.Sys.Thread.ParSystem.forkJoin_eq_seq` -/

/-- Read an 8-byte little-endian `Word` from abstract memory `m : Mem` at address `a`. -/
def readLe64Mem (m : Mem) (a : Nat) : Word :=
  let b (k : Nat) : Word := (m (a + k)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Read worker `i`'s 64-bit output from `resultSlot[i]` (`slotAddr i + 16`). -/
def readResultSlot (i : Nat) (m : Mem) : Word :=
  readLe64Mem m (ThreadLayout.slotAddr i + 16)

private theorem readResultSlot_local (L : ThreadLayout) (i : Nat) {m₁ m₂ : Mem}
    (hag : MemAgreeOn (fun a => (workerRegion L i).contains a ∨ roMem a) m₁ m₂) :
    readResultSlot i m₁ = readResultSlot i m₂ := by
  have hbyte : ∀ k < 8, m₁ (ThreadLayout.slotAddr i + 16 + k) = m₂ (ThreadLayout.slotAddr i + 16 + k) := by
    intro k hk
    apply hag
    left
    unfold workerRegion
    rw [Region.union_contains]
    right
    rw [Region.union_contains]
    right
    rw [Region.ofSegment_contains]
    simp only [slotSegment, slotStride, Segment.contains]
    omega
  unfold readResultSlot readLe64Mem
  simp only [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

/-- Instantiate the abstract C1/C2 `ParSystem` from `ThreadLayout` for any `n ≤ L.maxThreads`
localized sequential worker threads. -/
def toParSystem (L : ThreadLayout) {n : Nat} (hn : n ≤ L.maxThreads) {σ : Type}
    (workers : (i : Fin n) → LocalThread roMem (workerRegion L i.val) σ) :
    ParSystem n roMem σ where
  regions := fun i => workerRegion L i.val
  threads := workers
  disjoint := fun i j hne =>
    layout_disjoint L (Nat.lt_of_lt_of_le i.isLt hn) (Nat.lt_of_lt_of_le j.isLt hn)
      (fun h => hne (Fin.ext h))
  roDisjoint := fun i => layout_roDisjoint L i.val

/-- **End-to-End Multi-Core `ThreadShell` Soundness Theorem (`threadShell_forkJoin_sound`)**:
given any valid `ThreadLayout`, any `n ≤ L.maxThreads` localized IxCC workers whose isolated
single-thread executions store `spec i` into `resultSlot[i]` within `steps i` steps, ANY
completing parallel OS interleaving schedule `sched` produces the EXACT SAME `resultSlot[0..n-1]`
and final `reduceEval op` output as sequential evaluation `reduceEval op (List.ofFn spec)`. -/
theorem threadShell_forkJoin_sound (L : ThreadLayout) {n : Nat} (hn : n ≤ L.maxThreads)
    {σ : Type} (workers : (i : Fin n) → LocalThread roMem (workerRegion L i.val) σ)
    (initMem : Mem) (steps : Fin n → Nat) (op : ReduceOp)
    (spec : Fin n → Word)
    (hterm : (toParSystem L hn workers).TerminatesIn initMem steps)
    (hSeqSound : ∀ i : Fin n,
      let p := (toParSystem L hn workers).isolatedRun initMem i (steps i)
      readResultSlot i.val p.2 = spec i)
    {sched : Schedule n} (hcomp : ParSystem.Completes steps sched) :
    let final := (toParSystem L hn workers).runSchedule ((toParSystem L hn workers).initState initMem) sched
    reduceEval op (List.ofFn fun i : Fin n => readResultSlot i.val final.mem) =
      reduceEval op (List.ofFn spec) := by
  exact (toParSystem L hn workers).forkJoin_lift_soundness hterm hcomp
    (fun i _ m => readResultSlot i.val m)
    (fun i _ _ _ hag => readResultSlot_local L i.val hag)
    (fun f => reduceEval op (List.ofFn f))
    spec
    hSeqSound

end IxCC.X86.Exe.Thread.Proof
