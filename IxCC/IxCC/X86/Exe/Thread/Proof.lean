import IxCC.X86.Exe.ThreadShell
import IxCC.X86.Exe.Machine.Proof.Steps

/-!
# Formal Correctness, Unmapped Guard-Page Isolation, C2 Shared Input, Seccomp Confinement & `ByteEval` Proofs (`IxCC.X86.Exe.Thread.Proof`)

Proves end-to-end formal guarantees for `IxCC.X86.Exe.ThreadShell` (zero `sorry`, zero custom axioms):

### Machine-Checked Guarantees (0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`)
1. **ELF Segment Admissibility, Unmapped 4 KiB MMU Guard Pages & C2 Read-Only Shared Input
   (`segmentsOk_of_check`, `programCountWith_le_max`, `threadProgramCount_le_max`,
   `guardGaps_unmapped`, `guardGaps_unmapped_withShared`, `sharedInput_phdr_readonly`)**:
   - Every `ThreadLayout` passing `L.check` emits separate 4 KiB-aligned RW `PT_LOAD` segments
     for `ctrl` and for every worker `i < L.maxThreads`'s stack `(stackStart i, stackArea)` and
     heap `(regionStart i, regionArea)`, strictly increasing below `2^47` (`segmentsOk L.segments = true`)
     and within `maxThreadProgramHeaders` (`256`).
   - `guardGaps_unmapped` & `guardGaps_unmapped_withShared` prove that NO `PT_LOAD` header in
     `expectedThreadPrograms L.segments p shared?` maps ANY byte of ANY 4 KiB guard page.
   - `sharedInput_phdr_readonly` proves that every `PT_LOAD` header mapping any address of an
     optional C2 frozen shared input segment `[sharedInputBase, sharedInputBase + sh.size)` has
     exact flags `PF_R = 4` (strictly non-writable `(flags &&& 2) = 0` and non-executable
     `(flags &&& 1) = 0`), while `runSchedule_preserves_sharedInput` proves byte-for-byte
     preservation across arbitrary parallel interleavings.
2. **Disjoint-Slice & Read-Only Memory Partition (`layout_disjoint`, `layout_roDisjoint`, `sharedInput_disjoint_workers`)**:
   - Every worker `i < L.maxThreads`'s writable footprint `workerRegion L i = stack_i ∪ region_i ∪ slot_i`
     is pairwise disjoint from `workerRegion L j` for all `i ≠ j` AND disjoint from shared read-only
     memory `roMem` (`.text`, `.rodata`, C2 frozen shared input, shell rodata, and the 64-byte
     immutable launch-arg header).
3. **Per-Thread `X86.Driver.CanonicalOk` Contract (`threadDriver_canonicalOk`, `certified_threadDriver_canonicalOk`)**:
   - Every worker thread `i < L.maxThreads` enters `cx_init` and `cx_<root>` satisfying ALL clauses
     of `X86.Driver.CanonicalOk`, unlocking sequential IxCC soundness theorems directly per worker thread.
4. **Seccomp Agreement (`threadShell_postConfine_seccomp_allowed`)**:
   - Combined with `ThreadShell.threadShell_syscall_blocks_confined` and
     `IxCC.Sys.Thread.Syscall.threadSeccompBpf_sound`, every post-confinement syscall emitted by
     `threadShell` with its exact arguments is permitted by the 24-instruction cBPF filter.
5. **Expanded Real x86-64 `ByteEval` Machine-Code Verification (14 `ThreadShell` blocks)**:
   - Standalone byte-level proofs: `joinSlot_byteEval` (`blocks[29]`) and `reduceCombine_byteEval`
     (`blocks[38]`, both `.sum` and `.xor`).
   - Certified-image `Shell.Valid` + `ByteEval.run` proofs covering:
     - **Seccomp prologue**: `start_prologue_byteEval`, `start_branch_byteEval` (`TB.start`),
       `seccomp_prologue_byteEval`, `seccomp_branch_byteEval` (`TB.seccomp`);
     - **Worker trampoline & stack/TLS/region init**: `parentEntry_byteEval` (`TB.parentEntry`),
       `workerRun_trampoline_byteEval` (`TB.workerRun`, all 24 instructions → `CallsTo cx_init`),
       `workerInitBack_byteEval` (`TB.workerInitBack`), `workerCallRoot_trampoline_byteEval`
       (`TB.workerCallRoot`, 9 instructions → `CallsTo root`), `workerRootBack_byteEval`
       (`TB.workerRootBack`), `workerStore_byteEval` (`TB.workerStore`), `workerDone_byteEval`
       (`TB.workerDone`);
     - **Exit blocks**: `threadExit_byteEval` (`TB.threadExit` → `syscall` + `ud2`),
       `exitGroup_byteEval` (`TB.exitGroup` → `syscall` + `ud2`);
     - **Futex join setup**: `joinFutex_byteEval` (`TB.joinFutex` → `syscall`).
6. **Abstract Fork-Join Parallel Soundness Bridge (`toParSystem`, `threadShell_forkJoin_sound`)**:
   - Instantiates `IxCC.Sys.Thread.ParSystem` with `workerRegion L` and `roMem`, proving via
     `ParSystem.forkJoin_lift_soundness` that ANY completing OS thread interleaving produces the
     exact same `resultSlot[0..n-1]` values and `reduceEval` output as isolated sequential execution.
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

/-- Every valid `ThreadLayout` with optional `.rodata` AND optional C2 read-only shared input
emits at most `maxThreadProgramHeaders` (`256`) ELF program headers (`≤ 134`). -/
theorem threadProgramCount_le_max (L : ThreadLayout) (hL : L.check = true)
    (hasRodata hasShared : Bool) :
    threadProgramCount L.segments.length hasRodata hasShared ≤ maxThreadProgramHeaders := by
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, hmaxT⟩, _⟩, _⟩, _⟩, _⟩ := hL
  rw [threadProgramCount, segments_length]
  have hm : maxSupportedThreads = 64 := rfl
  have hp : maxThreadProgramHeaders = 256 := rfl
  cases hasRodata <;> cases hasShared <;>
    simp only [programCountWith, programCount, Bool.false_eq_true, ↓reduceIte] <;> omega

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

/-- **Hardware Unmapped 4 KiB Guard-Page Theorem with C2 Shared Input (`guardGaps_unmapped_withShared`)**:
preserving `guardGaps_unmapped` when an optional C2 read-only shared input segment is present:
NO `PT_LOAD` program header in `expectedThreadPrograms L.segments p shared?` maps ANY address
in ANY 4 KiB guard page. -/
theorem guardGaps_unmapped_withShared (L : ThreadLayout) (p : Placement)
    (shared? : Option SharedInputPlan)
    (hFile : fileBase + p.fileSize ≤ dataBase)
    (hRo : p.hasRodata = true → rodataBase + p.rodataSize ≤ dataBase)
    (hSh : ∀ sh, shared? = some sh → sharedInputBase + sh.size ≤ dataBase)
    {ph : Read.ProgramHeader} (hph : ph ∈ expectedThreadPrograms L.segments p shared?)
    {a : Nat} (hg : InGuardGap L a) :
    ¬ PhdrMapsAddr ph a := by
  intro ⟨hkind, hlo, hhi⟩
  have hge : ctrlBase + L.ctrlArea ≤ a := inGuardGap_ge_ctrlEnd L hg
  have hdb : ctrlBase = dataBase := rfl
  obtain ⟨h, hmem, rfl⟩ := List.mem_map.mp hph
  rcases threadProgramHeaders_mem_iff.mp hmem with
    rfl | ⟨hro, rfl⟩ | ⟨sh, hshEq, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
  · simp only at hhi; omega
  · have hr := hRo hro; simp only at hhi; omega
  · have hs := hSh sh hshEq; simp only at hhi; omega
  · rcases List.mem_cons.mp hseg with rfl | hslice
    · simp only at hhi; omega
    · obtain ⟨j, _, hj⟩ := (sliceSegments_mem_iff L L.maxThreads seg).mp hslice
      have hnot := inGuardGap_not_in_slice L hg j
      rcases hj with rfl | rfl
      · exact hnot.1 ⟨hlo, hhi⟩
      · exact hnot.2 ⟨hlo, hhi⟩
  · simp only at hkind; omega
  · simp only at hkind; omega

/-- **Proved Non-Writability & Non-Executability of the C2 Shared Input Segment (`sharedInput_phdr_readonly`)**:
every `PT_LOAD` program header in `expectedThreadPrograms L.segments p (some sh)` mapping ANY
address `a ∈ [sharedInputBase, sharedInputBase + sh.size)` is uniquely the `PF_R` (`flags = 4`)
shared-input segment: non-writable (`(ph.flags &&& 2) = 0`) and non-executable
(`(ph.flags &&& 1) = 0`). -/
theorem sharedInput_phdr_readonly (L : ThreadLayout) (p : Placement) (sh : SharedInputPlan)
    (hFile : fileBase + p.fileSize ≤ rodataBase)
    (hRo : p.hasRodata = true → rodataBase + p.rodataSize ≤ sharedInputBase)
    (hSh : sharedInputBase + sh.size ≤ dataBase)
    {ph : Read.ProgramHeader} (hph : ph ∈ expectedThreadPrograms L.segments p (some sh))
    {a : Nat} (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + sh.size)
    (hmap : PhdrMapsAddr ph a) :
    ph = ⟨1, 4, sh.offset, sharedInputBase, sharedInputBase, sh.size, sh.size, 0x1000⟩ ∧
    ph.flags = 4 ∧ (ph.flags &&& 2) = 0 ∧ (ph.flags &&& 1) = 0 := by
  obtain ⟨hkind, hlo, hhi⟩ := hmap
  obtain ⟨h, hmem, rfl⟩ := List.mem_map.mp hph
  have hro_lt : rodataBase < sharedInputBase := rodataBase_lt_sharedInputBase
  have hdb : ctrlBase = dataBase := rfl
  rcases threadProgramHeaders_mem_iff.mp hmem with
    rfl | ⟨hro, rfl⟩ | ⟨sh', hshEq, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
  · simp only at hhi; omega
  · have hr := hRo hro; simp only at hhi; omega
  · cases hshEq
    exact ⟨rfl, rfl, by show 4 &&& 2 = 0; decide, by show 4 &&& 1 = 0; decide⟩
  · rcases List.mem_cons.mp hseg with rfl | hslice
    · simp only at hlo; omega
    · obtain ⟨j, _, hj⟩ := (sliceSegments_mem_iff L L.maxThreads seg).mp hslice
      rcases hj with rfl | rfl
      · simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hlo; omega
      · simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase] at hlo; omega
  · simp only at hkind; omega
  · simp only at hkind; omega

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

/-- Every address inside the C2 frozen shared input `[sharedInputBase, sharedInputBase + shSize)`
lies in `roMem`. -/
theorem sharedInput_in_roMem {shSize a : Nat}
    (hSh : sharedInputBase + shSize ≤ dataBase)
    (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + shSize) :
    roMem a :=
  .inl (by omega)

/-- Every worker `i`'s writable footprint `workerRegion L i` is strictly disjoint from the
C2 frozen shared input `[sharedInputBase, sharedInputBase + shSize)`. -/
theorem sharedInput_disjoint_workers (L : ThreadLayout) (i : Nat) {shSize a : Nat}
    (hSh : sharedInputBase + shSize ≤ dataBase)
    (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + shSize) :
    ¬ (workerRegion L i).contains a :=
  layout_roDisjoint L i a (sharedInput_in_roMem hSh ha)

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

/-! ## 5b. Expanded Real x86-64 `ByteEval` Machine-Code Verification on Certified `Shell.Valid` Images

Verifies **12 additional critical `ThreadShell` blocks** directly against ANY certified ELF image
`image : ByteArray` satisfying `hv : Shell.Valid (threadShell s) image origin ex` (covering
**14 blocks total** including `joinSlot` and `reduceCombine` above):

- **Seccomp prologue**: `TB.start` (`prctl` setup + branch), `TB.seccomp` (`seccomp` setup + branch)
- **Stack/TLS init & worker trampoline**: `TB.parentEntry`, `TB.workerRun` (all 24 instructions →
  `CallsTo cx_init`), `TB.workerInitBack`, `TB.workerCallRoot` (9 instructions → `CallsTo root`),
  `TB.workerRootBack`, `TB.workerStore`, `TB.workerDone`
- **Exit blocks**: `TB.threadExit` (`exit(0)` + `ud2`), `TB.exitGroup` (`exit_group(rdi)` + `ud2`)
- **Join futex setup**: `TB.joinFutex` (`futex(rbp, FUTEX_WAIT, rdx, 0, 0, 0)`). -/

/-- Virtual address of block `b` inside shell `p` loaded at file offset `origin`. -/
def blockAddr (p : Shell.Program) (origin b : Nat) : Word :=
  UInt64.ofNat (fileBase + (origin + Shell.blockOffset p b))

/-- Virtual address of instruction `j` inside block `b` (`blk`) of shell `p` at `origin`. -/
def instrAddr (p : Shell.Program) (origin b : Nat) (blk : Shell.Block) (j : Nat) : Word :=
  UInt64.ofNat (fileBase + (origin + Shell.blockOffset p b + Shell.instrOffset blk j))

/-- A `ud2` (`0F 0B`) trap instruction resides at virtual address `rip` in `image`. -/
def ud2At (image : ByteArray) (rip : Word) : Prop :=
  image[(rip - Process.fetchBase).toNat]? = some 0x0f ∧
  image[(rip - Process.fetchBase).toNat + 1]? = some 0x0b

private theorem blockAddr_eq_instrAddr0 (p : Shell.Program) (origin b : Nat) (blk : Shell.Block) :
    blockAddr p origin b = instrAddr p origin b blk 0 := by
  simp [blockAddr, instrAddr, Process.instrOffset_zero]

private theorem valid_ud2_at {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (hi : blk.instructions[j]? = some .ud2) {rip : Word}
    (hrip : rip = instrAddr p origin b blk j) :
    Decode.decodeAt image (rip - Process.fetchBase).toNat = none ∧ ud2At image rip := by
  have hm := hv.instr b blk hb j _ hi
  simp only [Shell.instrMatches, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨hnone, h0⟩, h1⟩ := hm
  have hlt : origin + Shell.blockOffset p b + Shell.instrOffset blk j < image.size := by
    rcases Nat.lt_or_ge (origin + Shell.blockOffset p b + Shell.instrOffset blk j) image.size with hc | hc
    · exact hc
    · rw [getElem?_neg image _ (by omega)] at h0
      cases h0
  have hidx := Process.fetch_index (pos := origin + Shell.blockOffset p b + Shell.instrOffset blk j) (by omega)
  refine ⟨by rw [hrip, instrAddr, hidx]; exact hnone,
    ⟨by rw [hrip, instrAddr, hidx]; exact h0, by rw [hrip, instrAddr, hidx]; exact h1⟩⟩

private theorem exec_imul64 (st : ByteEval.State) (d r : GPR) (len : Nat) :
    ∃ fl, ByteEval.execute ⟨Encode.instructionOperation (X86.Instr.imul .w64 d r), len⟩ st =
      .ok ⟨st.core.setReg d (st.core.readReg d * st.core.readReg r), st.rip + UInt64.ofNat len, fl⟩ := by
  have h := Process.execute_of_advance (i := X86.Instr.imul .w64 d r) rfl (s := st)
    (core' := st.core.setReg d (st.core.readReg d * st.core.readReg r))
    (by simp [Core.writeReg, MulWidth.width, Process.probe_core]) len
  exact h

private theorem exec_shl64_6 (st : ByteEval.State) (r : GPR) (len : Nat) :
    ∃ fl, ByteEval.execute
        ⟨Encode.instructionOperation (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm 6]), len⟩ st =
      .ok ⟨st.core.setReg r (st.core.readReg r <<< 6), st.rip + UInt64.ofNat len, fl⟩ := by
  rw [Encode.instructionOperation, Encode.execute_linear rfl]
  have hstep : ∃ fl', ({ mn := .shl, w := .w64, form := .MI } : Op).exec [.reg r, .imm 6] st.core st.flags =
      .ok (st.core.setReg r (st.core.readReg r <<< 6), fl') := ⟨_, rfl⟩
  obtain ⟨fl', hstep⟩ := hstep
  rw [hstep]
  exact ⟨fl', rfl⟩

private theorem exec_shr64_1 (st : ByteEval.State) (r : GPR) (len : Nat) :
    ∃ fl, ByteEval.execute
        ⟨Encode.instructionOperation (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm 1]), len⟩ st =
      .ok ⟨st.core.setReg r (st.core.readReg r >>> 1), st.rip + UInt64.ofNat len, fl⟩ := by
  rw [Encode.instructionOperation, Encode.execute_linear rfl]
  have hstep : ∃ fl', ({ mn := .shr, w := .w64, form := .MI } : Op).exec [.reg r, .imm 1] st.core st.flags =
      .ok (st.core.setReg r (st.core.readReg r >>> 1), fl') := ⟨_, rfl⟩
  obtain ⟨fl', hstep⟩ := hstep
  rw [hstep]
  exact ⟨fl', rfl⟩

private theorem step_mov_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR) (v : Word)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.mov .w64 r (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg r v, instrAddr p origin b blk (j + 1), fl⟩ := by
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov, X86.Instr.ofRow] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b blk j, fl⟩ r (.imm v) _)

private theorem step_mov_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.mov .w64 d (.reg r))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg r), instrAddr p origin b blk (j + 1), fl⟩ := by
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b blk j, fl⟩ d (.reg r) _)

private theorem step_add_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.alu .add .w64 d (.reg r))))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg d + c.readReg r), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := Process.exec_alu ⟨c, instrAddr p origin b blk j, fl⟩ .add .w64 d (.reg r)
    (Shell.Instr.size (.instr (X86.Instr.alu .add .w64 d (.reg r))))
  have hwr : c.writeReg .w64 d (AluOp.eval .add (c.readReg d) (AluSource.eval (.reg r) c)) =
      c.setReg d (c.readReg d + c.readReg r) := by
    simp [Core.writeReg, AluOp.eval, AluSource.eval]
  rw [hwr] at hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.alu] at h) rfl hex⟩

private theorem step_add_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (v : Imm32)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.alu .add .w64 d (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg d + signExtend32 v), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := Process.exec_alu ⟨c, instrAddr p origin b blk j, fl⟩ .add .w64 d (.imm v)
    (Shell.Instr.size (.instr (X86.Instr.alu .add .w64 d (.imm v))))
  have hwr : c.writeReg .w64 d (AluOp.eval .add (c.readReg d) (AluSource.eval (.imm v) c)) =
      c.setReg d (c.readReg d + signExtend32 v) := by
    simp [Core.writeReg, AluOp.eval, AluSource.eval]
  rw [hwr] at hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.alu, X86.Instr.ofRow] at h) rfl hex⟩

private theorem step_imul64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.imul .w64 d r)))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg d * c.readReg r), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := exec_imul64 ⟨c, instrAddr p origin b blk j, fl⟩ d r _
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.imul] at h) rfl hex⟩

private theorem step_shl64_6 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm 6])))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg r (c.readReg r <<< 6), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := exec_shl64_6 ⟨c, instrAddr p origin b blk j, fl⟩ r _
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; cases h) rfl hex⟩

private theorem step_shr64_1 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm 1])))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg r (c.readReg r >>> 1), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := exec_shr64_1 ⟨c, instrAddr p origin b blk j, fl⟩ r _
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; cases h) rfl hex⟩

private theorem step_load64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (a : MemAddr)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.load .w64 d a)))
    {c : Core} {fl : ByteEval.Flags} {v : Word}
    (hr : c.memory.read64? (a.eval c) = .ok v) :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d v, instrAddr p origin b blk (j + 1), fl⟩ := by
  have hex := Process.exec_load64 ⟨c, instrAddr p origin b blk j, fl⟩ d a
    (Shell.Instr.size (.instr (X86.Instr.load .w64 d a)))
  rw [hr] at hex
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.load] at h) rfl hex

private theorem step_store64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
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

private theorem eval_addr_disp (b : GPR) (d : Imm32) (c : Core) :
    ({ base := some b, index := none, scale := .one, displacement := d } : MemAddr).eval c =
      c.readReg b + signExtend32 d := by
  simp [MemAddr.eval]

/-! ### 5b.1 Seccomp Prologue Blocks (`TB.start`, `TB.seccomp`) -/

/-- **Seccomp Prologue 1 (`TB.start` = `blocks[0]`)**:
on ANY certified `ThreadShell` image, executing 6 real x86-64 instructions from entry
(`blockAddr (threadShell s) origin TB.start`) loads the exact `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)`
ABI registers, preserves memory, satisfies `ThreadDocumented`, and lands directly on `.syscall` (`0F 05`). -/
theorem start_prologue_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.start) :
    ∃ st',
      ByteEval.run image Process.fetchBase 6 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat nrPrctl ∧
      st'.core.readReg .rdi = Process.prSetNoNewPrivs ∧
      st'.core.readReg .rsi = 1 ∧
      st'.core.readReg .rdx = 0 ∧
      st'.core.readReg .r10 = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      ThreadDocumented st' ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.start]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.start blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.start blk)
    subst hrip0
    have hs0 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrPrctl) (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rax (UInt64.ofNat nrPrctl)
    have hs1 := step_mov_imm hv hfit hb .rdi (UInt64.ofNat 38) (j := 1) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .rdi (UInt64.ofNat 38)
    have hs2 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat 1) (j := 2) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .rsi (UInt64.ofNat 1)
    have hs3 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat 0) (j := 3) rfl (c := c3) (fl := fl)
    let c4 := c3.setReg .rdx (UInt64.ofNat 0)
    have hs4 := step_mov_imm hv hfit hb .r10 (UInt64.ofNat 0) (j := 4) rfl (c := c4) (fl := fl)
    let c5 := c4.setReg .r10 (UInt64.ofNat 0)
    have hs5 := step_mov_imm hv hfit hb .r8 (UInt64.ofNat 0) (j := 5) rfl (c := c5) (fl := fl)
    let st' : ByteEval.State := ⟨c5.setReg .r8 (UInt64.ofNat 0), instrAddr p origin TB.start blk 6, fl⟩
    have hsys := hv.syscall_at hfit hb (j := 6) rfl (s := st') rfl
    refine ⟨st',
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl))))),
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsys.1, hsys.2.1⟩
    · simp [st', c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq, Process.prSetNoNewPrivs]
    · simp [st', c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, c4, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', readReg_setReg_eq]
    · left
      exact ⟨by simp [st', c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
             by simp [st', c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq, Process.prSetNoNewPrivs]⟩

/-- **`TB.start` Post-Syscall Branch (`start_branch_byteEval`)**:
after `prctl` returns, `TB.start`'s terminator (`test rax, rax; jne confine; jmp seccomp`) routes
to `TB.seccomp` iff `rax = 0` and fails closed to `TB.message .confine` iff `rax ≠ 0`. -/
theorem start_branch_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.start
      ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)) 7) :
    let nonzero := st.core.readReg .rax != 0
    ∃ fl', ByteEval.run image Process.fetchBase (if nonzero then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if nonzero then TB.message .confine else TB.seccomp), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.start]? = some blk := by simp [blk, p]
  have hrun := hv.run_branch hfit hb (hterm := rfl) (s := st) hrip
    (Process.exec_test st .rax .rax _) (Process.test_ne_self (st.core.readReg .rax))
  dsimp only
  cases hnz : (st.core.readReg .rax != 0)
  · rw [hnz] at hrun
    exact ⟨_, by simpa [blockAddr, p, TB.seccomp] using hrun⟩
  · rw [hnz] at hrun
    have hconf : (UInt32.ofNat (TB.message .confine)).toNat = TB.message .confine := by decide
    simp only [↓reduceIte, hconf] at hrun
    exact ⟨_, hrun⟩

/-- **Seccomp Prologue 2 (`TB.seccomp` = `blocks[1]`)**:
on ANY certified `ThreadShell` image, executing 4 real x86-64 instructions from `TB.seccomp`
loads the exact `seccomp(SECCOMP_SET_MODE_FILTER, 0, threadFprogAddr s.data)` ABI registers,
preserves memory, satisfies `ThreadDocumented`, and lands directly on `.syscall` (`0F 05`). -/
theorem seccomp_prologue_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.seccomp) :
    ∃ st',
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat nrSeccomp ∧
      st'.core.readReg .rdi = Process.seccompSetModeFilter ∧
      st'.core.readReg .rsi = 0 ∧
      st'.core.readReg .rdx = UInt64.ofNat (threadFprogAddr s.data) ∧
      ThreadDocumented st' ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.seccomp]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.seccomp]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.seccomp blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.seccomp blk)
    subst hrip0
    have hs0 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrSeccomp) (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rax (UInt64.ofNat nrSeccomp)
    have hs1 := step_mov_imm hv hfit hb .rdi (UInt64.ofNat 1) (j := 1) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .rdi (UInt64.ofNat 1)
    have hs2 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat 0) (j := 2) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .rsi (UInt64.ofNat 0)
    have hs3 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat (threadFprogAddr s.data)) (j := 3) rfl (c := c3) (fl := fl)
    let st' : ByteEval.State :=
      ⟨c3.setReg .rdx (UInt64.ofNat (threadFprogAddr s.data)), instrAddr p origin TB.seccomp blk 4, fl⟩
    have hsys := hv.syscall_at hfit hb (j := 4) rfl (s := st') rfl
    refine ⟨st',
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 rfl))),
      rfl, ?_, ?_, ?_, ?_, ?_, hsys.1, hsys.2.1⟩
    · simp [st', c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c3, c2, readReg_setReg_ne, readReg_setReg_eq, Process.seccompSetModeFilter]
    · simp [st', c3, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', readReg_setReg_eq]
    · right; left
      exact ⟨by simp [st', c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
             by simp [st', c3, c2, readReg_setReg_ne, readReg_setReg_eq, Process.seccompSetModeFilter],
             by simp [st', c3, readReg_setReg_ne, readReg_setReg_eq]⟩

/-- **`TB.seccomp` Post-Syscall Branch (`seccomp_branch_byteEval`)**:
after `seccomp` returns, routes to `TB.args` iff `rax = 0`, else fails closed to `TB.message .confine`. -/
theorem seccomp_branch_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.seccomp
      ((threadShell s).blocks[TB.seccomp]'(by rw [threadShell_blocks_size]; decide)) 5) :
    let nonzero := st.core.readReg .rax != 0
    ∃ fl', ByteEval.run image Process.fetchBase (if nonzero then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if nonzero then TB.message .confine else TB.args), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.seccomp]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.seccomp]? = some blk := by simp [blk, p]
  have hrun := hv.run_branch hfit hb (hterm := rfl) (s := st) hrip
    (Process.exec_test st .rax .rax _) (Process.test_ne_self (st.core.readReg .rax))
  dsimp only
  cases hnz : (st.core.readReg .rax != 0)
  · rw [hnz] at hrun
    exact ⟨_, by simpa [blockAddr, p, TB.args] using hrun⟩
  · rw [hnz] at hrun
    have hconf : (UInt32.ofNat (TB.message .confine)).toNat = TB.message .confine := by decide
    simp only [↓reduceIte, hconf] at hrun
    exact ⟨_, hrun⟩

/-! ### 5b.2 Stack/TLS Init & Worker Trampoline Blocks (`parentEntry`, `workerRun`, `workerInitBack`, `workerCallRoot`, `workerRootBack`, `workerStore`, `workerDone`) -/

/-- **Parent Slice-0 Entry (`TB.parentEntry` = `blocks[15]`)**:
zeros `r12 := 0` and clears `tidSlot[0]`, `statusSlot[0]`, `resultSlot[0]` at `slotBase + 0/8/16`,
then jumps directly to `TB.workerRun`. -/
theorem parentEntry_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    {m1 m2 m3 : Memory}
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parentEntry)
    (hw0 : st.core.memory.write64? (UInt64.ofNat slotBase + 0) 0 = .ok m1)
    (hw1 : m1.write64? (UInt64.ofNat slotBase + 8) 0 = .ok m2)
    (hw2 : m2.write64? (UInt64.ofNat slotBase + 16) 0 = .ok m3) :
    ∃ st',
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = blockAddr (threadShell s) origin TB.workerRun ∧
      st'.core.memory = m3 ∧
      st'.core.readReg .r12 = 0 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 := by
  let p := threadShell s
  let blk := p.blocks[TB.parentEntry]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parentEntry]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.parentEntry blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parentEntry blk)
    subst hrip0
    have hs0 := step_mov_imm hv hfit hb .r12 (UInt64.ofNat 0) (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .r12 0
    have hs1 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 1) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .rcx (UInt64.ofNat slotBase)
    have hs2 := step_mov_imm hv hfit hb .rax (UInt64.ofNat 0) (j := 2) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .rax 0
    have hc3_rcx : c3.readReg .rcx = UInt64.ofNat slotBase := by simp [c3, c2, readReg_setReg_ne, readReg_setReg_eq]
    have hc3_rax : c3.readReg .rax = 0 := readReg_setReg_eq _ .rax 0
    have hs3 := step_store64 hv hfit hb { base := some .rcx, displacement := 0 } .rax (j := 3) rfl
      (c := c3) (fl := fl) (m' := m1)
      (by simp only [eval_addr_disp, hc3_rcx, hc3_rax]; exact hw0)
    let c4 := { c3 with memory := m1 }
    have hs4 := step_store64 hv hfit hb { base := some .rcx, displacement := 8 } .rax (j := 4) rfl
      (c := c4) (fl := fl) (m' := m2)
      (by simp only [eval_addr_disp]; show m1.write64? (c3.readReg .rcx + signExtend32 8) (c3.readReg .rax) = .ok m2
          rw [hc3_rcx, hc3_rax]; exact hw1)
    let c5 := { c4 with memory := m2 }
    have hs5 := step_store64 hv hfit hb { base := some .rcx, displacement := 16 } .rax (j := 5) rfl
      (c := c5) (fl := fl) (m' := m3)
      (by simp only [eval_addr_disp]; show m2.write64? (c3.readReg .rcx + signExtend32 16) (c3.readReg .rax) = .ok m3
          rw [hc3_rcx, hc3_rax]; exact hw2)
    let c6 := { c5 with memory := m3 }
    have hs6 := hv.step_jump hfit hb (t := UInt32.ofNat TB.workerRun) rfl
      (s := ⟨c6, instrAddr p origin TB.parentEntry blk 6, fl⟩) rfl
    refine ⟨⟨c6, blockAddr p origin TB.workerRun, fl⟩,
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5
          (byteEval_run_succ hs6 rfl)))))),
      rfl, rfl, ?_, ?_, ?_⟩
    · show c3.readReg .r12 = 0; simp [c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    · show c3.readReg .r13 = c.readReg .r13; simp [c3, c2, c1, readReg_setReg_ne]
    · show c3.readReg .r14 = c.readReg .r14; simp [c3, c2, c1, readReg_setReg_ne]

private theorem byteEval_run_add {text : ByteArray} {base : Word} {m n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : ByteEval.run text base m st0 = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (m + n) st0 = .ok st2 := by
  induction m generalizing st0 with
  | zero =>
      simp only [ByteEval.run, Except.ok.injEq] at h1
      subst h1
      simpa using h2
  | succ k ih =>
      simp only [Nat.succ_add, ByteEval.run, bind, Except.bind] at h1 ⊢
      cases hs : ByteEval.step text base st0 with
      | error e => rw [hs] at h1; cases h1
      | ok stm =>
          rw [hs] at h1
          exact ih h1

private theorem workerRun_part1 (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (c : Core) (fl : ByteEval.Flags) :
    let p := threadShell s
    let L := s.layout
    let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
    let tid := c.readReg .r12
    let slotW := (tid <<< 6) + UInt64.ofNat slotBase
    let sliceBase := tid * UInt64.ofNat L.sliceStride + UInt64.ofNat L.slicesBase
    ∃ c9 fl9,
      ByteEval.run image Process.fetchBase 9 ⟨c, instrAddr p origin TB.workerRun blk 0, fl⟩ =
        .ok ⟨c9, instrAddr p origin TB.workerRun blk 9, fl9⟩ ∧
      c9.memory = c.memory ∧
      c9.readReg .rax = sliceBase ∧
      c9.readReg .rbp = slotW ∧
      c9.readReg .r12 = tid ∧
      c9.readReg .r13 = c.readReg .r13 ∧
      c9.readReg .r14 = c.readReg .r14 := by
  let p := threadShell s
  let L := s.layout
  let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerRun]? = some blk := by simp [blk, p]
  let tid := c.readReg .r12
  let slotW := (tid <<< 6) + UInt64.ofNat slotBase
  let sliceBase := tid * UInt64.ofNat L.sliceStride + UInt64.ofNat L.slicesBase
  have hs0 := step_mov_reg hv hfit hb .rbp .r12 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rbp tid
  obtain ⟨fl2, hs1⟩ := step_shl64_6 hv hfit hb .rbp (j := 1) rfl (c := c1) (fl := fl)
  have hc1_rbp : c1.readReg .rbp = tid := readReg_setReg_eq c .rbp tid
  rw [hc1_rbp] at hs1
  let c2 := c1.setReg .rbp (tid <<< 6)
  have hs2 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 2) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
  obtain ⟨fl4, hs3⟩ := step_add_reg hv hfit hb .rbp .rcx (j := 3) rfl (c := c3) (fl := fl2)
  have hc3_rbp : c3.readReg .rbp = tid <<< 6 := by simp [c3, c2, readReg_setReg_ne, readReg_setReg_eq]
  have hc3_rcx : c3.readReg .rcx = UInt64.ofNat slotBase := readReg_setReg_eq c2 .rcx _
  rw [hc3_rbp, hc3_rcx] at hs3
  let c4 := c3.setReg .rbp slotW
  have hc4_rbp : c4.readReg .rbp = slotW := readReg_setReg_eq c3 .rbp _
  have hc4_r12 : c4.readReg .r12 = tid := by simp [c4, c3, c2, c1, tid, readReg_setReg_ne]
  have hc4_r13 : c4.readReg .r13 = c.readReg .r13 := by simp [c4, c3, c2, c1, readReg_setReg_ne]
  have hc4_r14 : c4.readReg .r14 = c.readReg .r14 := by simp [c4, c3, c2, c1, readReg_setReg_ne]
  have hs4 := step_mov_reg hv hfit hb .rax .r12 (j := 4) rfl (c := c4) (fl := fl4)
  rw [hc4_r12] at hs4
  let c5 := c4.setReg .rax tid
  have hs5 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat L.sliceStride) (j := 5) rfl (c := c5) (fl := fl4)
  let c6 := c5.setReg .rcx (UInt64.ofNat L.sliceStride)
  obtain ⟨fl7, hs6⟩ := step_imul64 hv hfit hb .rax .rcx (j := 6) rfl (c := c6) (fl := fl4)
  have hc6_rax : c6.readReg .rax = tid := by simp [c6, c5, readReg_setReg_ne, readReg_setReg_eq]
  have hc6_rcx : c6.readReg .rcx = UInt64.ofNat L.sliceStride := readReg_setReg_eq c5 .rcx _
  rw [hc6_rax, hc6_rcx] at hs6
  let c7 := c6.setReg .rax (tid * UInt64.ofNat L.sliceStride)
  have hs7 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat L.slicesBase) (j := 7) rfl (c := c7) (fl := fl7)
  let c8 := c7.setReg .rcx (UInt64.ofNat L.slicesBase)
  obtain ⟨fl9, hs8⟩ := step_add_reg hv hfit hb .rax .rcx (j := 8) rfl (c := c8) (fl := fl7)
  have hc8_rax : c8.readReg .rax = tid * UInt64.ofNat L.sliceStride := by
    simp [c8, c7, readReg_setReg_ne, readReg_setReg_eq]
  have hc8_rcx : c8.readReg .rcx = UInt64.ofNat L.slicesBase := readReg_setReg_eq c7 .rcx _
  rw [hc8_rax, hc8_rcx] at hs8
  let c9 := c8.setReg .rax sliceBase
  refine ⟨c9, fl9,
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
      (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5
        (byteEval_run_succ hs6 (byteEval_run_succ hs7 (byteEval_run_succ hs8 rfl)))))))),
    rfl, readReg_setReg_eq c8 .rax _,
    by simp [c9, c8, c7, c6, c5, readReg_setReg_ne, hc4_rbp]; rfl,
    by simp [c9, c8, c7, c6, c5, readReg_setReg_ne, hc4_r12]; rfl,
    by simp [c9, c8, c7, c6, c5, readReg_setReg_ne, hc4_r13],
    by simp [c9, c8, c7, c6, c5, readReg_setReg_ne, hc4_r14]⟩

private theorem workerRun_part2 (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (c9 : Core) (fl9 : ByteEval.Flags) {m' : Memory}
    (hwBud :
      let L := s.layout
      let regionW := c9.readReg .rax + UInt64.ofNat (L.stackArea + guardGap)
      c9.memory.write64? (regionW + 16) (UInt64.ofNat L.budget) = .ok m') :
    let p := threadShell s
    let L := s.layout
    let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
    let stackTopW := c9.readReg .rax + UInt64.ofNat (L.stackArea - scratch)
    let regionW := c9.readReg .rax + UInt64.ofNat (L.stackArea + guardGap)
    ∃ c17 fl17,
      ByteEval.run image Process.fetchBase 8 ⟨c9, instrAddr p origin TB.workerRun blk 9, fl9⟩ =
        .ok ⟨c17, instrAddr p origin TB.workerRun blk 17, fl17⟩ ∧
      c17.memory = m' ∧
      c17.readReg .r15 = stackTopW ∧
      c17.readReg .rbx = regionW ∧
      c17.readReg .rbp = c9.readReg .rbp ∧
      c17.readReg .r12 = c9.readReg .r12 ∧
      c17.readReg .r13 = c9.readReg .r13 ∧
      c17.readReg .r14 = c9.readReg .r14 := by
  let p := threadShell s
  let L := s.layout
  let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerRun]? = some blk := by simp [blk, p]
  let sliceBase := c9.readReg .rax
  let stackTopW := sliceBase + UInt64.ofNat (L.stackArea - scratch)
  let regionW := sliceBase + UInt64.ofNat (L.stackArea + guardGap)
  have hs9 := step_mov_reg hv hfit hb .r15 .rax (j := 9) rfl (c := c9) (fl := fl9)
  let c10 := c9.setReg .r15 sliceBase
  have hs10 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (L.stackArea - scratch)) (j := 10) rfl
    (c := c10) (fl := fl9)
  let c11 := c10.setReg .rcx (UInt64.ofNat (L.stackArea - scratch))
  obtain ⟨fl12, hs11⟩ := step_add_reg hv hfit hb .r15 .rcx (j := 11) rfl (c := c11) (fl := fl9)
  have hc11_r15 : c11.readReg .r15 = sliceBase := by simp [c11, c10, readReg_setReg_ne, readReg_setReg_eq]
  have hc11_rcx : c11.readReg .rcx = UInt64.ofNat (L.stackArea - scratch) := readReg_setReg_eq c10 .rcx _
  rw [hc11_r15, hc11_rcx] at hs11
  let c12 := c11.setReg .r15 stackTopW
  have hc12_rax : c12.readReg .rax = sliceBase := by simp [c12, c11, c10, sliceBase, readReg_setReg_ne]
  have hc12_r15 : c12.readReg .r15 = stackTopW := readReg_setReg_eq c11 .r15 _
  have hs12 := step_mov_reg hv hfit hb .rbx .rax (j := 12) rfl (c := c12) (fl := fl12)
  rw [hc12_rax] at hs12
  let c13 := c12.setReg .rbx sliceBase
  have hs13 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (L.stackArea + guardGap)) (j := 13) rfl
    (c := c13) (fl := fl12)
  let c14 := c13.setReg .rcx (UInt64.ofNat (L.stackArea + guardGap))
  obtain ⟨fl15, hs14⟩ := step_add_reg hv hfit hb .rbx .rcx (j := 14) rfl (c := c14) (fl := fl12)
  have hc14_rbx : c14.readReg .rbx = sliceBase := by simp [c14, c13, readReg_setReg_ne, readReg_setReg_eq]
  have hc14_rcx : c14.readReg .rcx = UInt64.ofNat (L.stackArea + guardGap) := readReg_setReg_eq c13 .rcx _
  rw [hc14_rbx, hc14_rcx] at hs14
  let c15 := c14.setReg .rbx regionW
  have hs15 := step_mov_imm hv hfit hb .rax (UInt64.ofNat L.budget) (j := 15) rfl (c := c15) (fl := fl15)
  let c16 := c15.setReg .rax (UInt64.ofNat L.budget)
  have hc16_rbx : c16.readReg .rbx = regionW := by simp [c16, c15, readReg_setReg_ne, readReg_setReg_eq]
  have hc16_rax : c16.readReg .rax = UInt64.ofNat L.budget := readReg_setReg_eq c15 .rax _
  have hs16 := step_store64 hv hfit hb { base := some .rbx, displacement := 16 } .rax (j := 16) rfl
    (c := c16) (fl := fl15) (m' := m')
    (by simp only [eval_addr_disp, hc16_rbx, hc16_rax]; exact hwBud)
  let c17 := { c16 with memory := m' }
  have hc17_eq : ∀ r : GPR, c17.readReg r = c16.readReg r := fun _ => rfl
  refine ⟨c17, fl15,
    byteEval_run_succ hs9 (byteEval_run_succ hs10 (byteEval_run_succ hs11
      (byteEval_run_succ hs12 (byteEval_run_succ hs13 (byteEval_run_succ hs14
        (byteEval_run_succ hs15 (byteEval_run_succ hs16 rfl))))))),
    rfl,
    by rw [hc17_eq]; simp [c16, c15, c14, c13, readReg_setReg_ne, hc12_r15]; rfl,
    by rw [hc17_eq, hc16_rbx],
    by rw [hc17_eq]; simp [c16, c15, c14, c13, c12, c11, c10, readReg_setReg_ne],
    by rw [hc17_eq]; simp [c16, c15, c14, c13, c12, c11, c10, readReg_setReg_ne],
    by rw [hc17_eq]; simp [c16, c15, c14, c13, c12, c11, c10, readReg_setReg_ne],
    by rw [hc17_eq]; simp [c16, c15, c14, c13, c12, c11, c10, readReg_setReg_ne]⟩

private theorem workerRun_part3 (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (c17 : Core) (fl17 : ByteEval.Flags) :
    let p := threadShell s
    let L := s.layout
    let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
    ∃ st' initOff,
      ByteEval.run image Process.fetchBase 7 ⟨c17, instrAddr p origin TB.workerRun blk 17, fl17⟩ = .ok st' ∧
      st'.core.memory = c17.memory ∧
      st'.core.readReg .rdi = c17.readReg .rbx ∧
      st'.core.readReg .rsi = UInt64.ofNat L.region ∧
      st'.core.readReg .rdx = UInt64.ofNat L.budget ∧
      st'.core.readReg .rcx = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rsp = c17.readReg .r15 ∧
      st'.core.readReg .rbx = c17.readReg .rbx ∧
      st'.core.readReg .rbp = c17.readReg .rbp ∧
      st'.core.readReg .r12 = c17.readReg .r12 ∧
      st'.core.readReg .r13 = c17.readReg .r13 ∧
      st'.core.readReg .r14 = c17.readReg .r14 ∧
      st'.core.readReg .r15 = c17.readReg .r15 ∧
      ex initSymbol = some initOff ∧
      Process.CallsTo image st' (UInt64.ofNat (fileBase + initOff)) := by
  let p := threadShell s
  let L := s.layout
  let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerRun]? = some blk := by simp [blk, p]
  have hs17 := step_mov_reg hv hfit hb .rdi .rbx (j := 17) rfl (c := c17) (fl := fl17)
  let c18 := c17.setReg .rdi (c17.readReg .rbx)
  have hs18 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat L.region) (j := 18) rfl (c := c18) (fl := fl17)
  let c19 := c18.setReg .rsi (UInt64.ofNat L.region)
  have hs19 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat L.budget) (j := 19) rfl (c := c19) (fl := fl17)
  let c20 := c19.setReg .rdx (UInt64.ofNat L.budget)
  have hs20 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat 0) (j := 20) rfl (c := c20) (fl := fl17)
  let c21 := c20.setReg .rcx 0
  have hs21 := step_mov_imm hv hfit hb .r8 (UInt64.ofNat 0) (j := 21) rfl (c := c21) (fl := fl17)
  let c22 := c21.setReg .r8 0
  have hs22 := step_mov_imm hv hfit hb .r9 (UInt64.ofNat 0) (j := 22) rfl (c := c22) (fl := fl17)
  let c23 := c22.setReg .r9 0
  have hs23 := step_mov_reg hv hfit hb .rsp .r15 (j := 23) rfl (c := c23) (fl := fl17)
  have hc23_r15 : c23.readReg .r15 = c17.readReg .r15 := by
    simp [c23, c22, c21, c20, c19, c18, readReg_setReg_ne]
  rw [hc23_r15] at hs23
  let c24 := c23.setReg .rsp (c17.readReg .r15)
  let st' : ByteEval.State := ⟨c24, instrAddr p origin TB.workerRun blk 24, fl17⟩
  obtain ⟨initOff, hexInit, hcalls⟩ := hv.callsTo hfit hb (j := 24) (name := initSymbol) rfl (s := st') rfl
  refine ⟨st', initOff,
    byteEval_run_succ hs17 (byteEval_run_succ hs18 (byteEval_run_succ hs19
      (byteEval_run_succ hs20 (byteEval_run_succ hs21 (byteEval_run_succ hs22
        (byteEval_run_succ hs23 rfl)))))),
    rfl,
    by simp [st', c24, c23, c22, c21, c20, c19, c18, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c24, c23, c22, c21, c20, c19, readReg_setReg_ne, readReg_setReg_eq]; rfl,
    by simp [st', c24, c23, c22, c21, c20, readReg_setReg_ne, readReg_setReg_eq]; rfl,
    by simp [st', c24, c23, c22, c21, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c24, c23, c22, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c24, c23, readReg_setReg_ne, readReg_setReg_eq],
    readReg_setReg_eq c23 .rsp _,
    by simp [st', c24, c23, c22, c21, c20, c19, c18, readReg_setReg_ne],
    by simp [st', c24, c23, c22, c21, c20, c19, c18, readReg_setReg_ne],
    by simp [st', c24, c23, c22, c21, c20, c19, c18, readReg_setReg_ne],
    by simp [st', c24, c23, c22, c21, c20, c19, c18, readReg_setReg_ne],
    by simp [st', c24, c23, c22, c21, c20, c19, c18, readReg_setReg_ne],
    by simp [st', c24, readReg_setReg_ne, hc23_r15],
    hexInit, hcalls⟩

/-- **Worker Trampoline & Stack/TLS/Region Init (`TB.workerRun` = `blocks[16]`)**:
for ANY `ThreadSpec s` and ANY certified `Shell.Valid` image, executing all **24 real x86-64
instructions** of `TB.workerRun` from `tid = r12`:
1. Computes per-thread TLS/control slot `rbp = (tid <<< 6) + slotBase`;
2. Computes disjoint per-thread slice base `tid * L.sliceStride + L.slicesBase`;
3. Sets per-thread program stack top `r15 = rsp = sliceBase + (L.stackArea - scratch)`;
4. Sets per-thread heap region base `rbx = rdi = sliceBase + (L.stackArea + guardGap)`;
5. Stores `L.budget` into `[regionStart + 16]` (the `X86.Driver` budget word);
6. Populates the exact `cx_init(regionStart, L.region, L.budget, 0, 0, 0)` SysV ABI registers;
7. Preserves `r12` (`tid`), `r13` (`nThreads`), `r14` (`ctrlBase`);
8. Lands directly on `.callExport "cx_init"` (`CallsTo image st' (UInt64.ofNat (fileBase + initOff))`). -/
theorem workerRun_trampoline_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State) {m' : Memory}
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerRun)
    (hwBud :
      let L := s.layout
      let tid := st.core.readReg .r12
      let sliceBase := tid * UInt64.ofNat L.sliceStride + UInt64.ofNat L.slicesBase
      let regionW := sliceBase + UInt64.ofNat (L.stackArea + guardGap)
      st.core.memory.write64? (regionW + 16) (UInt64.ofNat L.budget) = .ok m') :
    let L := s.layout
    let tid := st.core.readReg .r12
    let slotW := (tid <<< 6) + UInt64.ofNat slotBase
    let sliceBase := tid * UInt64.ofNat L.sliceStride + UInt64.ofNat L.slicesBase
    let stackTopW := sliceBase + UInt64.ofNat (L.stackArea - scratch)
    let regionW := sliceBase + UInt64.ofNat (L.stackArea + guardGap)
    ∃ st' initOff,
      ByteEval.run image Process.fetchBase 24 st = .ok st' ∧
      st'.core.memory = m' ∧
      st'.core.readReg .rbp = slotW ∧
      st'.core.readReg .r15 = stackTopW ∧
      st'.core.readReg .rbx = regionW ∧
      st'.core.readReg .rsp = stackTopW ∧
      st'.core.readReg .rdi = regionW ∧
      st'.core.readReg .rsi = UInt64.ofNat L.region ∧
      st'.core.readReg .rdx = UInt64.ofNat L.budget ∧
      st'.core.readReg .rcx = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .r12 = tid ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      ex initSymbol = some initOff ∧
      Process.CallsTo image st' (UInt64.ofNat (fileBase + initOff)) := by
  let p := threadShell s
  let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.workerRun blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerRun blk)
    subst hrip0
    obtain ⟨c9, fl9, hr1, hm9, hrax9, hrbp9, hr12_9, hr13_9, hr14_9⟩ := workerRun_part1 s hv hfit c fl
    have hwBud9 :
        c9.memory.write64? (c9.readReg .rax + UInt64.ofNat (s.layout.stackArea + guardGap) + 16)
          (UInt64.ofNat s.layout.budget) = .ok m' := by
      rw [hm9, hrax9]; exact hwBud
    obtain ⟨c17, fl17, hr2, hm17, hr15_17, hrbx17, hrbp17, hr12_17, hr13_17, hr14_17⟩ :=
      workerRun_part2 s hv hfit c9 fl9 hwBud9
    obtain ⟨st', initOff, hr3, hm', hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrsp, hrbx, hrbp, hr12, hr13, hr14, hr15,
        hexInit, hcalls⟩ := workerRun_part3 s hv hfit c17 fl17
    have hrun : ByteEval.run image Process.fetchBase 24 ⟨c, instrAddr p origin TB.workerRun blk 0, fl⟩ = .ok st' :=
      byteEval_run_add (byteEval_run_add hr1 hr2) hr3
    refine ⟨st', initOff, hrun,
      hm'.trans hm17,
      hrbp.trans (hrbp17.trans hrbp9),
      hr15.trans (by rw [hr15_17, hrax9]),
      hrbx.trans (by rw [hrbx17, hrax9]),
      hrsp.trans (by rw [hr15_17, hrax9]),
      hrdi.trans (by rw [hrbx17, hrax9]),
      hrsi, hrdx, hrcx, hr8, hr9,
      hr12.trans (hr12_17.trans hr12_9),
      hr13.trans (hr13_17.trans hr13_9),
      hr14.trans (hr14_17.trans hr14_9),
      hexInit, hcalls⟩

/-- **Worker Post-`cx_init` Stack Restore & Status Check (`TB.workerInitBack` = `blocks[17]`)**:
restores shell stack `rsp' = r15 + scratch` (`= shellTop tid`), preserves memory and callee-saved
registers, and branches to `TB.workerCallRoot` iff `rax = 0` (else `TB.workerStatusErr`). -/
theorem workerInitBack_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerInitBack) :
    let nonzero := st.core.readReg .rax != 0
    ∃ st',
      ByteEval.run image Process.fetchBase (2 + if nonzero then 2 else 3) st = .ok st' ∧
      st'.rip = blockAddr (threadShell s) origin (if nonzero then TB.workerStatusErr else TB.workerCallRoot) ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsp = st.core.readReg .r15 + signExtend32 (UInt32.ofNat scratch) ∧
      st'.core.readReg .rbx = st.core.readReg .rbx ∧
      st'.core.readReg .rbp = st.core.readReg .rbp ∧
      st'.core.readReg .r12 = st.core.readReg .r12 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      st'.core.readReg .r15 = st.core.readReg .r15 := by
  let p := threadShell s
  let blk := p.blocks[TB.workerInitBack]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerInitBack]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.workerInitBack blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerInitBack blk)
    subst hrip0
    have hs0 := step_mov_reg hv hfit hb .rsp .r15 (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rsp (c.readReg .r15)
    obtain ⟨fl2, hs1⟩ := step_add_imm hv hfit hb .rsp (UInt32.ofNat scratch) (j := 1) rfl (c := c1) (fl := fl)
    have hc1_rsp : c1.readReg .rsp = c.readReg .r15 := readReg_setReg_eq c .rsp _
    rw [hc1_rsp] at hs1
    let c2 := c1.setReg .rsp (c.readReg .r15 + signExtend32 (UInt32.ofNat scratch))
    have hc2_rax : c2.readReg .rax = c.readReg .rax := by simp [c2, c1, readReg_setReg_ne]
    let st2 : ByteEval.State := ⟨c2, instrAddr p origin TB.workerInitBack blk 2, fl2⟩
    have hbr := hv.run_branch hfit hb (hterm := rfl) (s := st2) rfl
      (Process.exec_test st2 .rax .rax _) (Process.test_ne_self (c2.readReg .rax))
    rw [hc2_rax] at hbr
    cases hnz : (c.readReg .rax != 0)
    · rw [hnz] at hbr
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      refine ⟨⟨c2, blockAddr p origin TB.workerCallRoot, _⟩,
        byteEval_run_succ hs0 (byteEval_run_succ hs1 hbr), rfl, rfl,
        readReg_setReg_eq c1 .rsp _,
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne],
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne],
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne]⟩
    · rw [hnz] at hbr
      simp only [↓reduceIte] at hbr ⊢
      refine ⟨⟨c2, blockAddr p origin TB.workerStatusErr, _⟩,
        byteEval_run_succ hs0 (byteEval_run_succ hs1 hbr), rfl, rfl,
        readReg_setReg_eq c1 .rsp _,
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne],
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne],
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne]⟩

/-- **Worker Root Dispatch Trampoline (`TB.workerCallRoot` = `blocks[18]`)**:
loads immutable launch args `(arg1, arg2, arg3)` from `[r14 + 8/16/24]`, passes
`(regionStart = rbx, nThreads = r13, tid = r12, arg1, arg2, arg3)` in SysV ABI registers,
clears `r10`/`r11`, switches to program stack `rsp = r15`, preserves memory, and lands directly
on `.callExport s.root` (`CallsTo image st' (UInt64.ofNat (fileBase + rootOff))`). -/
theorem workerCallRoot_trampoline_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State) {a1 a2 a3 : Word}
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerCallRoot)
    (hr1 : st.core.memory.read64? (st.core.readReg .r14 + signExtend32 8) = .ok a1)
    (hr2 : st.core.memory.read64? (st.core.readReg .r14 + signExtend32 16) = .ok a2)
    (hr3 : st.core.memory.read64? (st.core.readReg .r14 + signExtend32 24) = .ok a3) :
    ∃ st' rootOff,
      ByteEval.run image Process.fetchBase 9 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = st.core.readReg .rbx ∧
      st'.core.readReg .rsi = st.core.readReg .r13 ∧
      st'.core.readReg .rdx = st.core.readReg .r12 ∧
      st'.core.readReg .rcx = a1 ∧
      st'.core.readReg .r8 = a2 ∧
      st'.core.readReg .r9 = a3 ∧
      st'.core.readReg .r10 = 0 ∧
      st'.core.readReg .r11 = 0 ∧
      st'.core.readReg .rsp = st.core.readReg .r15 ∧
      ex s.root = some rootOff ∧
      Process.CallsTo image st' (UInt64.ofNat (fileBase + rootOff)) := by
  let p := threadShell s
  let blk := p.blocks[TB.workerCallRoot]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerCallRoot]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.workerCallRoot blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerCallRoot blk)
    subst hrip0
    have hs0 := step_mov_reg hv hfit hb .rdi .rbx (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rdi (c.readReg .rbx)
    have hs1 := step_mov_reg hv hfit hb .rsi .r13 (j := 1) rfl (c := c1) (fl := fl)
    have hc1_r13 : c1.readReg .r13 = c.readReg .r13 := readReg_setReg_ne c (by decide) _
    rw [hc1_r13] at hs1
    let c2 := c1.setReg .rsi (c.readReg .r13)
    have hs2 := step_mov_reg hv hfit hb .rdx .r12 (j := 2) rfl (c := c2) (fl := fl)
    have hc2_r12 : c2.readReg .r12 = c.readReg .r12 := by simp [c2, c1, readReg_setReg_ne]
    rw [hc2_r12] at hs2
    let c3 := c2.setReg .rdx (c.readReg .r12)
    have hs3 := step_load64 hv hfit hb .rcx { base := some .r14, displacement := 8 } (j := 3) rfl
      (c := c3) (fl := fl) (v := a1)
      (by simp only [eval_addr_disp]; show c.memory.read64? (c3.readReg .r14 + signExtend32 8) = .ok a1
          have : c3.readReg .r14 = c.readReg .r14 := by simp [c3, c2, c1, readReg_setReg_ne]
          rw [this]; exact hr1)
    let c4 := c3.setReg .rcx a1
    have hs4 := step_load64 hv hfit hb .r8 { base := some .r14, displacement := 16 } (j := 4) rfl
      (c := c4) (fl := fl) (v := a2)
      (by simp only [eval_addr_disp]; show c.memory.read64? (c4.readReg .r14 + signExtend32 16) = .ok a2
          have : c4.readReg .r14 = c.readReg .r14 := by simp [c4, c3, c2, c1, readReg_setReg_ne]
          rw [this]; exact hr2)
    let c5 := c4.setReg .r8 a2
    have hs5 := step_load64 hv hfit hb .r9 { base := some .r14, displacement := 24 } (j := 5) rfl
      (c := c5) (fl := fl) (v := a3)
      (by simp only [eval_addr_disp]; show c.memory.read64? (c5.readReg .r14 + signExtend32 24) = .ok a3
          have : c5.readReg .r14 = c.readReg .r14 := by simp [c5, c4, c3, c2, c1, readReg_setReg_ne]
          rw [this]; exact hr3)
    let c6 := c5.setReg .r9 a3
    have hs6 := step_mov_imm hv hfit hb .r10 (UInt64.ofNat 0) (j := 6) rfl (c := c6) (fl := fl)
    let c7 := c6.setReg .r10 0
    have hs7 := step_mov_imm hv hfit hb .r11 (UInt64.ofNat 0) (j := 7) rfl (c := c7) (fl := fl)
    let c8 := c7.setReg .r11 0
    have hs8 := step_mov_reg hv hfit hb .rsp .r15 (j := 8) rfl (c := c8) (fl := fl)
    have hc8_r15 : c8.readReg .r15 = c.readReg .r15 := by
      simp [c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
    rw [hc8_r15] at hs8
    let c9 := c8.setReg .rsp (c.readReg .r15)
    let st' : ByteEval.State := ⟨c9, instrAddr p origin TB.workerCallRoot blk 9, fl⟩
    obtain ⟨rootOff, hexRoot, hcalls⟩ := hv.callsTo hfit hb (j := 9) (name := s.root) rfl (s := st') rfl
    refine ⟨st', rootOff,
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5
          (byteEval_run_succ hs6 (byteEval_run_succ hs7 (byteEval_run_succ hs8 rfl)))))))),
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexRoot, hcalls⟩
    · simp [st', c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, c7, c6, c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, c7, c6, c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, c7, c6, c5, c4, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, c7, c6, c5, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, c7, c6, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, c7, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, c8, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c9, readReg_setReg_eq]

/-- **Worker Post-Root Stack Restore & Status Check (`TB.workerRootBack` = `blocks[19]`)**:
restores shell stack `rsp' = r15 + scratch`, preserves memory and `rdx`, and branches to
`TB.workerResult` iff `rax = 0` (else `TB.workerStatusErr`). -/
theorem workerRootBack_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerRootBack) :
    let nonzero := st.core.readReg .rax != 0
    ∃ st',
      ByteEval.run image Process.fetchBase (2 + if nonzero then 2 else 3) st = .ok st' ∧
      st'.rip = blockAddr (threadShell s) origin (if nonzero then TB.workerStatusErr else TB.workerResult) ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsp = st.core.readReg .r15 + signExtend32 (UInt32.ofNat scratch) ∧
      st'.core.readReg .rdx = st.core.readReg .rdx ∧
      st'.core.readReg .rbp = st.core.readReg .rbp ∧
      st'.core.readReg .r12 = st.core.readReg .r12 := by
  let p := threadShell s
  let blk := p.blocks[TB.workerRootBack]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerRootBack]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.workerRootBack blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerRootBack blk)
    subst hrip0
    have hs0 := step_mov_reg hv hfit hb .rsp .r15 (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rsp (c.readReg .r15)
    obtain ⟨fl2, hs1⟩ := step_add_imm hv hfit hb .rsp (UInt32.ofNat scratch) (j := 1) rfl (c := c1) (fl := fl)
    have hc1_rsp : c1.readReg .rsp = c.readReg .r15 := readReg_setReg_eq c .rsp _
    rw [hc1_rsp] at hs1
    let c2 := c1.setReg .rsp (c.readReg .r15 + signExtend32 (UInt32.ofNat scratch))
    have hc2_rax : c2.readReg .rax = c.readReg .rax := by simp [c2, c1, readReg_setReg_ne]
    let st2 : ByteEval.State := ⟨c2, instrAddr p origin TB.workerRootBack blk 2, fl2⟩
    have hbr := hv.run_branch hfit hb (hterm := rfl) (s := st2) rfl
      (Process.exec_test st2 .rax .rax _) (Process.test_ne_self (c2.readReg .rax))
    rw [hc2_rax] at hbr
    cases hnz : (c.readReg .rax != 0)
    · rw [hnz] at hbr
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      refine ⟨⟨c2, blockAddr p origin TB.workerResult, _⟩,
        byteEval_run_succ hs0 (byteEval_run_succ hs1 hbr), rfl, rfl,
        readReg_setReg_eq c1 .rsp _,
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne],
        by simp [c2, c1, readReg_setReg_ne]⟩
    · rw [hnz] at hbr
      simp only [↓reduceIte] at hbr ⊢
      refine ⟨⟨c2, blockAddr p origin TB.workerStatusErr, _⟩,
        byteEval_run_succ hs0 (byteEval_run_succ hs1 hbr), rfl, rfl,
        readReg_setReg_eq c1 .rsp _,
        by simp [c2, c1, readReg_setReg_ne], by simp [c2, c1, readReg_setReg_ne],
        by simp [c2, c1, readReg_setReg_ne]⟩

/-- **Worker Nat Untag & Slot Store (`TB.workerStore` = `blocks[21]`)**:
untags `rax >>> 1`, writes `statusSlot[tid] = 0` at `[rbp + 8]` and `resultSlot[tid] = rax >>> 1`
at `[rbp + 16]`, preserves `r12`/`r13`/`r14`/`rbp`, and jumps to `TB.workerDone`. -/
theorem workerStore_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State) {m1 m2 : Memory}
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerStore)
    (hwStatus : st.core.memory.write64? (st.core.readReg .rbp + signExtend32 8) 0 = .ok m1)
    (hwResult : m1.write64? (st.core.readReg .rbp + signExtend32 16) (st.core.readReg .rax >>> 1) = .ok m2) :
    ∃ st',
      ByteEval.run image Process.fetchBase 5 st = .ok st' ∧
      st'.rip = blockAddr (threadShell s) origin TB.workerDone ∧
      st'.core.memory = m2 ∧
      st'.core.readReg .rax = st.core.readReg .rax >>> 1 ∧
      st'.core.readReg .r12 = st.core.readReg .r12 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      st'.core.readReg .rbp = st.core.readReg .rbp := by
  let p := threadShell s
  let blk := p.blocks[TB.workerStore]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerStore]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.workerStore blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerStore blk)
    subst hrip0
    obtain ⟨fl1, hs0⟩ := step_shr64_1 hv hfit hb .rax (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rax (c.readReg .rax >>> 1)
    have hs1 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat 0) (j := 1) rfl (c := c1) (fl := fl1)
    let c2 := c1.setReg .rcx 0
    have hc2_rbp : c2.readReg .rbp = c.readReg .rbp := by simp [c2, c1, readReg_setReg_ne]
    have hc2_rcx : c2.readReg .rcx = 0 := readReg_setReg_eq c1 .rcx 0
    have hc2_rax : c2.readReg .rax = c.readReg .rax >>> 1 := by simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    have hs2 := step_store64 hv hfit hb { base := some .rbp, displacement := 8 } .rcx (j := 2) rfl
      (c := c2) (fl := fl1) (m' := m1)
      (by simp only [eval_addr_disp, hc2_rbp, hc2_rcx]; exact hwStatus)
    let c3 := { c2 with memory := m1 }
    have hs3 := step_store64 hv hfit hb { base := some .rbp, displacement := 16 } .rax (j := 3) rfl
      (c := c3) (fl := fl1) (m' := m2)
      (by simp only [eval_addr_disp]; show m1.write64? (c2.readReg .rbp + signExtend32 16) (c2.readReg .rax) = .ok m2
          rw [hc2_rbp, hc2_rax]; exact hwResult)
    let c4 := { c3 with memory := m2 }
    have hs4 := hv.step_jump hfit hb (t := UInt32.ofNat TB.workerDone) rfl
      (s := ⟨c4, instrAddr p origin TB.workerStore blk 4, fl1⟩) rfl
    refine ⟨⟨c4, blockAddr p origin TB.workerDone, fl1⟩,
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 rfl)))),
      rfl, rfl, hc2_rax,
      by show c2.readReg .r12 = c.readReg .r12; simp [c2, c1, readReg_setReg_ne],
      by show c2.readReg .r13 = c.readReg .r13; simp [c2, c1, readReg_setReg_ne],
      by show c2.readReg .r14 = c.readReg .r14; simp [c2, c1, readReg_setReg_ne],
      hc2_rbp⟩

/-- **Worker vs. Parent Exit Dispatch (`TB.workerDone` = `blocks[25]`)**:
routes parent (`r12 == 0`) to `TB.joinInit` and every cloned worker (`r12 ≠ 0`) to `TB.threadExit`. -/
theorem workerDone_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerDone) :
    let isParent := st.core.readReg .r12 == 0
    ∃ fl', ByteEval.run image Process.fetchBase (if isParent then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if isParent then TB.joinInit else TB.threadExit), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerDone]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerDone]? = some blk := by simp [blk, p]
  let cmp : Compare := { width := .w64, left := .r12, right := .imm 0 }
  have hrip0 : st.rip = instrAddr p origin TB.workerDone blk 0 :=
    hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerDone blk)
  have htest : (cmp.flags st.core).test .eq = some (st.core.readReg .r12 == 0) := by
    rw [Process.compare_test]
    simp [cmp, Condition.holds, AluSource.eval, signExtend32, Encode.truncate64]
  have hbr := hv.run_branch hfit hb (hterm := rfl) (s := st) hrip0
    (Process.exec_compare cmp st _) htest
  dsimp only
  cases hp : (st.core.readReg .r12 == 0)
  · rw [hp] at hbr
    exact ⟨_, by simpa [blockAddr, p, TB.threadExit] using hbr⟩
  · rw [hp] at hbr
    exact ⟨_, by simpa [blockAddr, p, TB.joinInit] using hbr⟩

/-! ### 5b.3 Thread & Process Exit Blocks (`TB.threadExit`, `TB.exitGroup`) -/

/-- **Single-Thread Worker Exit (`TB.threadExit` = `blocks[26]`)**:
executes 2 x86-64 instructions setting `rdi = 0`, `rax = nrExit (60)`, preserves memory,
satisfies `ThreadDocumented`, lands directly on `.syscall` (`0F 05`), and is immediately followed
by a fail-closed `.ud2` (`0F 0B`) trap at `rip + 2`. -/
theorem threadExit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.threadExit) :
    ∃ st',
      ByteEval.run image Process.fetchBase 2 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrExit ∧
      ThreadDocumented st' ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip ∧
      ud2At image (st'.rip + 2) := by
  let p := threadShell s
  let blk := p.blocks[TB.threadExit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.threadExit]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.threadExit blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.threadExit blk)
    subst hrip0
    have hs0 := step_mov_imm hv hfit hb .rdi (UInt64.ofNat 0) (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rdi 0
    have hs1 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrExit) (j := 1) rfl (c := c1) (fl := fl)
    let st' : ByteEval.State :=
      ⟨c1.setReg .rax (UInt64.ofNat nrExit), instrAddr p origin TB.threadExit blk 2, fl⟩
    have hsys := hv.syscall_at hfit hb (j := 2) rfl (s := st') rfl
    have hud2 := valid_ud2_at hv hfit hb (j := 3) rfl (rip := st'.rip + 2) hsys.2.2
    refine ⟨st', byteEval_run_succ hs0 (byteEval_run_succ hs1 rfl), rfl, ?_, ?_, ?_,
      hsys.1, hsys.2.1, hud2.2⟩
    · simp [st', c1, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', readReg_setReg_eq]
    · right; right; right; right; right; left
      simp [st', readReg_setReg_eq]

/-- **Process Exit (`TB.exitGroup` = `blocks[42]`)**:
executes `mov rax, nrExitGroup (231)`, preserves `rdi` (exit status) and memory, satisfies
`ThreadDocumented`, lands directly on `.syscall` (`0F 05`), and is immediately followed by
fail-closed `.ud2` (`0F 0B`) at `rip + 2`. -/
theorem exitGroup_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.exitGroup) :
    ∃ st',
      ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = st.core.readReg .rdi ∧
      st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
      ThreadDocumented st' ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip ∧
      ud2At image (st'.rip + 2) := by
  let p := threadShell s
  let blk := p.blocks[TB.exitGroup]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.exitGroup]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.exitGroup blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.exitGroup blk)
    subst hrip0
    have hs0 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrExitGroup) (j := 0) rfl (c := c) (fl := fl)
    let st' : ByteEval.State :=
      ⟨c.setReg .rax (UInt64.ofNat nrExitGroup), instrAddr p origin TB.exitGroup blk 1, fl⟩
    have hsys := hv.syscall_at hfit hb (j := 1) rfl (s := st') rfl
    have hud2 := valid_ud2_at hv hfit hb (j := 2) rfl (rip := st'.rip + 2) hsys.2.2
    refine ⟨st', byteEval_run_succ hs0 rfl, rfl, ?_, ?_, ?_, hsys.1, hsys.2.1, hud2.2⟩
    · simp [st', readReg_setReg_ne]
    · simp [st', readReg_setReg_eq]
    · right; right; right; right; right; right
      simp [st', readReg_setReg_eq]

/-! ### 5b.4 Join Futex Syscall Setup (`TB.joinFutex`) -/

/-- **Parent Join Futex Setup (`TB.joinFutex` = `blocks[31]`)**:
executes 6 x86-64 instructions setting `rdi = rbp (&tidSlot)`, `rsi = FUTEX_WAIT (0)`,
`r10 = 0 (timeout = NULL)`, `r8 = 0`, `r9 = 0`, `rax = nrFutex (202)`, preserves `rdx`
(expected tid word) and memory, satisfies `ThreadDocumented`, and lands on `.syscall` (`0F 05`). -/
theorem joinFutex_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinFutex) :
    ∃ st',
      ByteEval.run image Process.fetchBase 6 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = st.core.readReg .rbp ∧
      st'.core.readReg .rsi = UInt64.ofNat futexWait ∧
      st'.core.readReg .rdx = st.core.readReg .rdx ∧
      st'.core.readReg .r10 = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrFutex ∧
      ThreadDocumented st' ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.joinFutex]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinFutex]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.joinFutex blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinFutex blk)
    subst hrip0
    have hs0 := step_mov_reg hv hfit hb .rdi .rbp (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rdi (c.readReg .rbp)
    have hs1 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat futexWait) (j := 1) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .rsi (UInt64.ofNat futexWait)
    have hs2 := step_mov_imm hv hfit hb .r10 (UInt64.ofNat 0) (j := 2) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .r10 0
    have hs3 := step_mov_imm hv hfit hb .r8 (UInt64.ofNat 0) (j := 3) rfl (c := c3) (fl := fl)
    let c4 := c3.setReg .r8 0
    have hs4 := step_mov_imm hv hfit hb .r9 (UInt64.ofNat 0) (j := 4) rfl (c := c4) (fl := fl)
    let c5 := c4.setReg .r9 0
    have hs5 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrFutex) (j := 5) rfl (c := c5) (fl := fl)
    let st' : ByteEval.State :=
      ⟨c5.setReg .rax (UInt64.ofNat nrFutex), instrAddr p origin TB.joinFutex blk 6, fl⟩
    have hsys := hv.syscall_at hfit hb (j := 6) rfl (s := st') rfl
    refine ⟨st',
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl))))),
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsys.1, hsys.2.1⟩
    · simp [st', c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, c4, c3, c2, c1, readReg_setReg_ne]
    · simp [st', c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, c4, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', c5, readReg_setReg_ne, readReg_setReg_eq]
    · simp [st', readReg_setReg_eq]
    · right; right; right; right; left
      exact ⟨by simp [st', readReg_setReg_eq],
             .inl (by simp [st', c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq]),
             by simp [st', c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq]⟩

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

/-- **C2 Shared Input Immutability Under Any Parallel Schedule (`runSchedule_preserves_sharedInput`)**:
every byte of the frozen read-only shared input segment `[sharedInputBase, sharedInputBase + shSize)`
is preserved byte-for-byte across ANY parallel interleaving schedule `sched`. -/
theorem runSchedule_preserves_sharedInput (L : ThreadLayout) {n : Nat} (hn : n ≤ L.maxThreads)
    {σ : Type} (workers : (i : Fin n) → LocalThread roMem (workerRegion L i.val) σ)
    (initMem : Mem) (sched : Schedule n) {shSize a : Nat}
    (hSh : sharedInputBase + shSize ≤ dataBase)
    (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + shSize) :
    ((toParSystem L hn workers).runSchedule ((toParSystem L hn workers).initState initMem) sched).mem a =
      initMem a :=
  (toParSystem L hn workers).runSchedule_preserves_ro
    ((toParSystem L hn workers).initState initMem) sched (sharedInput_in_roMem hSh ha)

end IxCC.X86.Exe.Thread.Proof
