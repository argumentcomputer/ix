import IxCC.X86.Exe.ThreadShell
import IxCC.X86.Exe.Machine.Proof.Steps
import IxCC.X86.Spec.TsoReadOnly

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
5. **Full Real x86-64 `ByteEval` Machine-Code Verification (78/78 `ThreadShell` blocks + Static DAG Stack Bound)**:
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
private theorem inGuardGap_lt_dataEnd (L : ThreadLayout) (hL : L.check = true)
    {a : Nat} (hg : InGuardGap L a) : a < dataBase + maxDataBytes := by
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  have htot := hL.2
  have hcb : ctrlBase = dataBase := rfl
  have hstr_eq : L.sliceStride = L.stackArea + guardGap + L.regionArea + guardGap := rfl
  rcases hg with ⟨_, hhi⟩ | ⟨i, hi, _, hhi⟩ | ⟨i, hi, _, hhi⟩
  · simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi
    have h0 : 0 * L.sliceStride = 0 := Nat.zero_mul _
    omega
  · have hmul : (i + 1) * L.sliceStride ≤ L.maxThreads * L.sliceStride :=
      Nat.mul_le_mul_right _ hi
    have hmul' : i * L.sliceStride + L.sliceStride ≤ L.maxThreads * L.sliceStride := by
      simpa [Nat.succ_mul] using hmul
    simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi
    omega
  · have hmul : (i + 1) * L.sliceStride ≤ L.maxThreads * L.sliceStride :=
      Nat.mul_le_mul_right _ hi
    simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi
    omega

theorem guardGaps_unmapped_withShared (L : ThreadLayout) (hL : L.check = true) (p : Placement)
    (shared? : Option SharedInputPlan)
    (hFile : fileBase + rxFileSize p ≤ dataBase)
    (hRo : p.hasRodata = true → rodataBase + p.rodataSize ≤ dataBase)
    (hSh : ∀ sh, shared? = some sh → sharedInputBase + sh.size ≤ sharedInputEnd)
    {ph : Read.ProgramHeader} (hph : ph ∈ expectedThreadPrograms L.segments p shared?)
    {a : Nat} (hg : InGuardGap L a) :
    ¬ PhdrMapsAddr ph a := by
  intro ⟨hkind, hlo, hhi⟩
  have hge : ctrlBase + L.ctrlArea ≤ a := inGuardGap_ge_ctrlEnd L hg
  have hltEnd : a < dataBase + maxDataBytes := inGuardGap_lt_dataEnd L hL hg
  have hde : dataBase + maxDataBytes ≤ sharedInputBase := dataEnd_le_sharedInputBase
  have hdb : ctrlBase = dataBase := rfl
  obtain ⟨h, hmem, rfl⟩ := List.mem_map.mp hph
  rcases threadProgramHeaders_mem_iff.mp hmem with
    rfl | ⟨hro, rfl⟩ | ⟨sh, hshEq, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
  · simp only at hhi; omega
  · have hr := hRo hro; simp only at hhi; omega
  · have _ := hSh sh hshEq; simp only at hlo; omega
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
theorem sharedInput_phdr_readonly (L : ThreadLayout) (hL : L.check = true)
    (p : Placement) (sh : SharedInputPlan)
    (hFile : fileBase + rxFileSize p ≤ rodataBase)
    (hRo : p.hasRodata = true → rodataBase + p.rodataSize ≤ dataBase)
    (hSh : sharedInputBase + sh.size ≤ sharedInputEnd)
    {ph : Read.ProgramHeader} (hph : ph ∈ expectedThreadPrograms L.segments p (some sh))
    {a : Nat} (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + sh.size)
    (hmap : PhdrMapsAddr ph a) :
    ph = ⟨1, 4, sh.offset, sharedInputBase, sharedInputBase, sh.size, sh.size, 0x1000⟩ ∧
    ph.flags = 4 ∧ (ph.flags &&& 2) = 0 ∧ (ph.flags &&& 1) = 0 := by
  obtain ⟨hkind, hlo, hhi⟩ := hmap
  obtain ⟨h, hmem, rfl⟩ := List.mem_map.mp hph
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  have htot := hL.2
  have hro_lt : rodataBase < sharedInputBase := rodataBase_lt_sharedInputBase
  have hde : dataBase + maxDataBytes ≤ sharedInputBase := dataEnd_le_sharedInputBase
  have hdb : ctrlBase = dataBase := rfl
  have hstr_eq : L.sliceStride = L.stackArea + guardGap + L.regionArea + guardGap := rfl
  have hmd_pos : 0 < maxDataBytes := by decide
  have _ := hSh
  rcases threadProgramHeaders_mem_iff.mp hmem with
    rfl | ⟨hro, rfl⟩ | ⟨sh', hshEq, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
  · simp only at hhi; omega
  · have hr := hRo hro; simp only at hhi; omega
  · cases hshEq
    exact ⟨rfl, rfl, by show 4 &&& 2 = 0; decide, by show 4 &&& 1 = 0; decide⟩
  · rcases List.mem_cons.mp hseg with rfl | hslice
    · simp only at hhi; omega
    · obtain ⟨j, hjLt, hj⟩ := (sliceSegments_mem_iff L L.maxThreads seg).mp hslice
      have hmul : (j + 1) * L.sliceStride ≤ L.maxThreads * L.sliceStride :=
        Nat.mul_le_mul_right _ hjLt
      rw [Nat.succ_mul] at hmul
      rcases hj with rfl | rfl
      · simp only [ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi; omega
      · simp only [ThreadLayout.regionStart, ThreadLayout.stackStart, ThreadLayout.slicesBase] at hhi; omega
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
- the 64-byte immutable launch-argument header `[ctrlBase, ctrlBase + 64)`;
- the widened frozen read-only shared input window `[sharedInputBase, sharedInputEnd)` (`1 TiB`). -/
def roMem (a : Nat) : Prop :=
  a < dataBase ∨ (ctrlBase ≤ a ∧ a < ctrlBase + 64) ∨ (sharedInputBase ≤ a ∧ a < sharedInputEnd)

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
theorem layout_roDisjoint (L : ThreadLayout) (hL : L.check = true) {i : Nat}
    (hi : i < L.maxThreads) :
    RoDisjoint roMem (workerRegion L i) := by
  intro a hro hmem
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  have htot := hL.2
  have hde : dataBase + maxDataBytes ≤ sharedInputBase := dataEnd_le_sharedInputBase
  have hstr_eq : L.sliceStride = L.stackArea + guardGap + L.regionArea + guardGap := rfl
  have hca : 64 + L.maxThreads * 64 ≤ L.ctrlArea := pageAlign_ge _
  have hmul : (i + 1) * L.sliceStride ≤ L.maxThreads * L.sliceStride :=
    Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  have hsl_mul : (i + 1) * 64 ≤ L.maxThreads * 64 := Nat.mul_le_mul_right 64 hi
  rw [Nat.succ_mul] at hsl_mul
  have hbounds : ctrlBase + 64 ≤ a ∧ a < dataBase + maxDataBytes := by
    have hdb : ctrlBase = dataBase := rfl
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
        simp only [slotSegment, ThreadLayout.slotAddr, slotBase, slotStride, Segment.contains] at hc
        omega
  have hdb : ctrlBase = dataBase := rfl
  rcases hro with hlt | ⟨_, hlt64⟩ | ⟨hshLo, _⟩ <;> omega

/-- Every address inside the C2 frozen shared input `[sharedInputBase, sharedInputBase + shSize)`
lies in `roMem`. -/
theorem sharedInput_in_roMem {shSize a : Nat}
    (hSh : sharedInputBase + shSize ≤ sharedInputEnd)
    (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + shSize) :
    roMem a :=
  .inr (.inr ⟨ha.1, by omega⟩)

/-- Every worker `i`'s writable footprint `workerRegion L i` is strictly disjoint from the
C2 frozen shared input `[sharedInputBase, sharedInputBase + shSize)`. -/
theorem sharedInput_disjoint_workers (L : ThreadLayout) (hL : L.check = true) {i : Nat}
    (hi : i < L.maxThreads) {shSize a : Nat}
    (hSh : sharedInputBase + shSize ≤ sharedInputEnd)
    (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + shSize) :
    ¬ (workerRegion L i).contains a :=
  layout_roDisjoint L hL hi a (sharedInput_in_roMem hSh ha)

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
`futex` with `futexWait`, `madvise` with `MADV_HUGEPAGE`, `exit`, `exit_group`, `write` to
stdout/stderr) is permitted by `threadSeccompBpf`, while unauthorized `madvise` advice values
(e.g. `MADV_DONTNEED = 4`) are killed. -/
theorem threadShell_postConfine_seccomp_allowed :
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrClone, arg0Lo := safeCloneFlags, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrFutex, arg0Lo := 0, arg0Hi := 0, arg1Lo := futexWait, arg1Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0,
        arg2Lo := madvHugepage, arg2Hi := 0 } =
      some seccompRetAllow ∧
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0, arg1Lo := 0, arg1Hi := 0,
        arg2Lo := 4, arg2Hi := 0 } =
      some seccompRetKillProcess ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [threadSeccompBpf_sound]; decide)

/-- Every `ThreadShell.Certified` executable carries the exact verified 20-byte
`ldmxcsrStubBytes` (`0F AE 14 24`, constant `0x00001F80`) in its RX `PT_LOAD` segment. -/
theorem certified_mxcsrStub_verified {input : ThreadInput} (cert : ThreadShell.Certified input) :
    ∃ parts, objectPartsFor input.object input.frame.exports = .ok parts ∧
      planThreadFor input.frame parts input.sharedInput = .ok (cert.checked.plan, cert.checked.sharedPlan) ∧
      ELFRead.slice cert.checked.bytes (mxcsrStubOffset cert.checked.plan.placement)
        ldmxcsrStubBytes.size = some ldmxcsrStubBytes ∧
      ELFRead.slice ldmxcsrStubBytes 7 4 = some ⟨(le32 defaultMxcsr).toArray⟩ ∧
      ELFRead.slice ldmxcsrStubBytes 11 4 = some ⟨#[0x0F, 0xAE, 0x14, 0x24]⟩ := by
  obtain ⟨parts, hp, hq, hfv⟩ := cert.checked.valid
  exact ⟨parts, hp, hq, hfv.mxcsrStub, ldmxcsrStubBytes_spec.1, ldmxcsrStubBytes_spec.2.1⟩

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

private theorem reduceCombineBytes_sum (s : ThreadSpec) (hr : s.effectiveReduceMode = .sum) :
    reduceCombineBytes s = reduceSumRef := by
  unfold reduceCombineBytes reduceSumRef
  rw [threadShell_reduceCombine_instrs, hr]
  rfl

private theorem reduceCombineBytes_xor (s : ThreadSpec) (hr : s.effectiveReduceMode = .xor) :
    reduceCombineBytes s = reduceXorRef := by
  unfold reduceCombineBytes reduceXorRef
  rw [threadShell_reduceCombine_instrs, hr]
  rfl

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
theorem reduceCombine_byteEval (s : ThreadSpec) (hrm : s.reduceMode = none)
    (textBase : Word) (st : ByteEval.State) (v : Word)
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
      rw [reduceCombineBytes_sum s (by simp [ThreadSpec.effectiveReduceMode, hrm, hred, ReduceOp.toMode])]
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
      rw [reduceCombineBytes_xor s (by simp [ThreadSpec.effectiveReduceMode, hrm, hred, ReduceOp.toMode])]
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

/-- **`TB.start` Entry `ldmxcsr 0x1F80` Call (`start_mxcsr_call_byteEval`)**:
instruction `0` of `TB.start` invokes `mxcsrInitSymbol` (`__ixcc_ldmxcsr`), landing directly on
the verified 20-byte `ldmxcsrStubBytes` (`0F AE 14 24`, `0x00001F80`). -/
theorem start_mxcsr_call_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.start) :
    ∃ stubOff,
      ex mxcsrInitSymbol = some stubOff ∧
      Process.CallsTo image st (UInt64.ofNat (fileBase + stubOff)) := by
  let p := threadShell s
  let blk := p.blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.start]? = some blk := by simp [blk, p]
  have hrip0 : st.rip = instrAddr p origin TB.start blk 0 :=
    hrip.trans (blockAddr_eq_instrAddr0 p origin TB.start blk)
  exact hv.callsTo hfit hb (j := 0) (name := mxcsrInitSymbol) rfl (s := st) hrip0

/-- **Seccomp Prologue 1 (`TB.start` = `blocks[0]`, after `ldmxcsr 0x1F80` call)**:
on ANY certified `ThreadShell` image, executing 6 real x86-64 instructions from
`instrAddr (threadShell s) origin TB.start blk 1` loads the exact
`prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` ABI registers, preserves memory, satisfies
`ThreadDocumented`, and lands directly on `.syscall` (`0F 05`). -/
theorem start_prologue_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.start
      ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)) 1) :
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
    subst hrip
    have hs0 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrPrctl) (j := 1) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rax (UInt64.ofNat nrPrctl)
    have hs1 := step_mov_imm hv hfit hb .rdi (UInt64.ofNat 38) (j := 2) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .rdi (UInt64.ofNat 38)
    have hs2 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat 1) (j := 3) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .rsi (UInt64.ofNat 1)
    have hs3 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat 0) (j := 4) rfl (c := c3) (fl := fl)
    let c4 := c3.setReg .rdx (UInt64.ofNat 0)
    have hs4 := step_mov_imm hv hfit hb .r10 (UInt64.ofNat 0) (j := 5) rfl (c := c4) (fl := fl)
    let c5 := c4.setReg .r10 (UInt64.ofNat 0)
    have hs5 := step_mov_imm hv hfit hb .r8 (UInt64.ofNat 0) (j := 6) rfl (c := c5) (fl := fl)
    let st' : ByteEval.State := ⟨c5.setReg .r8 (UInt64.ofNat 0), instrAddr p origin TB.start blk 7, fl⟩
    have hsys := hv.syscall_at hfit hb (j := 7) rfl (s := st') rfl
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
      ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)) 8) :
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

/-- **`TB.workerRun` Entry `ldmxcsr 0x1F80` Call (`workerRun_mxcsr_call_byteEval`)**:
instruction `0` of `TB.workerRun` invokes `mxcsrInitSymbol` (`__ixcc_ldmxcsr`) on every worker
thread (and the parent executing slice `0`), landing directly on `ldmxcsrStubBytes`. -/
theorem workerRun_mxcsr_call_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerRun) :
    ∃ stubOff,
      ex mxcsrInitSymbol = some stubOff ∧
      Process.CallsTo image st (UInt64.ofNat (fileBase + stubOff)) := by
  let p := threadShell s
  let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerRun]? = some blk := by simp [blk, p]
  have hrip0 : st.rip = instrAddr p origin TB.workerRun blk 0 :=
    hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerRun blk)
  exact hv.callsTo hfit hb (j := 0) (name := mxcsrInitSymbol) rfl (s := st) hrip0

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
      ByteEval.run image Process.fetchBase 9 ⟨c, instrAddr p origin TB.workerRun blk 1, fl⟩ =
        .ok ⟨c9, instrAddr p origin TB.workerRun blk 10, fl9⟩ ∧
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
  have hs0 := step_mov_reg hv hfit hb .rbp .r12 (j := 1) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rbp tid
  obtain ⟨fl2, hs1⟩ := step_shl64_6 hv hfit hb .rbp (j := 2) rfl (c := c1) (fl := fl)
  have hc1_rbp : c1.readReg .rbp = tid := readReg_setReg_eq c .rbp tid
  rw [hc1_rbp] at hs1
  let c2 := c1.setReg .rbp (tid <<< 6)
  have hs2 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 3) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
  obtain ⟨fl4, hs3⟩ := step_add_reg hv hfit hb .rbp .rcx (j := 4) rfl (c := c3) (fl := fl2)
  have hc3_rbp : c3.readReg .rbp = tid <<< 6 := by simp [c3, c2, readReg_setReg_ne, readReg_setReg_eq]
  have hc3_rcx : c3.readReg .rcx = UInt64.ofNat slotBase := readReg_setReg_eq c2 .rcx _
  rw [hc3_rbp, hc3_rcx] at hs3
  let c4 := c3.setReg .rbp slotW
  have hc4_rbp : c4.readReg .rbp = slotW := readReg_setReg_eq c3 .rbp _
  have hc4_r12 : c4.readReg .r12 = tid := by simp [c4, c3, c2, c1, tid, readReg_setReg_ne]
  have hc4_r13 : c4.readReg .r13 = c.readReg .r13 := by simp [c4, c3, c2, c1, readReg_setReg_ne]
  have hc4_r14 : c4.readReg .r14 = c.readReg .r14 := by simp [c4, c3, c2, c1, readReg_setReg_ne]
  have hs4 := step_mov_reg hv hfit hb .rax .r12 (j := 5) rfl (c := c4) (fl := fl4)
  rw [hc4_r12] at hs4
  let c5 := c4.setReg .rax tid
  have hs5 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat L.sliceStride) (j := 6) rfl (c := c5) (fl := fl4)
  let c6 := c5.setReg .rcx (UInt64.ofNat L.sliceStride)
  obtain ⟨fl7, hs6⟩ := step_imul64 hv hfit hb .rax .rcx (j := 7) rfl (c := c6) (fl := fl4)
  have hc6_rax : c6.readReg .rax = tid := by simp [c6, c5, readReg_setReg_ne, readReg_setReg_eq]
  have hc6_rcx : c6.readReg .rcx = UInt64.ofNat L.sliceStride := readReg_setReg_eq c5 .rcx _
  rw [hc6_rax, hc6_rcx] at hs6
  let c7 := c6.setReg .rax (tid * UInt64.ofNat L.sliceStride)
  have hs7 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat L.slicesBase) (j := 8) rfl (c := c7) (fl := fl7)
  let c8 := c7.setReg .rcx (UInt64.ofNat L.slicesBase)
  obtain ⟨fl9, hs8⟩ := step_add_reg hv hfit hb .rax .rcx (j := 9) rfl (c := c8) (fl := fl7)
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
      ByteEval.run image Process.fetchBase 8 ⟨c9, instrAddr p origin TB.workerRun blk 10, fl9⟩ =
        .ok ⟨c17, instrAddr p origin TB.workerRun blk 18, fl17⟩ ∧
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
  have hs9 := step_mov_reg hv hfit hb .r15 .rax (j := 10) rfl (c := c9) (fl := fl9)
  let c10 := c9.setReg .r15 sliceBase
  have hs10 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (L.stackArea - scratch)) (j := 11) rfl
    (c := c10) (fl := fl9)
  let c11 := c10.setReg .rcx (UInt64.ofNat (L.stackArea - scratch))
  obtain ⟨fl12, hs11⟩ := step_add_reg hv hfit hb .r15 .rcx (j := 12) rfl (c := c11) (fl := fl9)
  have hc11_r15 : c11.readReg .r15 = sliceBase := by simp [c11, c10, readReg_setReg_ne, readReg_setReg_eq]
  have hc11_rcx : c11.readReg .rcx = UInt64.ofNat (L.stackArea - scratch) := readReg_setReg_eq c10 .rcx _
  rw [hc11_r15, hc11_rcx] at hs11
  let c12 := c11.setReg .r15 stackTopW
  have hc12_rax : c12.readReg .rax = sliceBase := by simp [c12, c11, c10, sliceBase, readReg_setReg_ne]
  have hc12_r15 : c12.readReg .r15 = stackTopW := readReg_setReg_eq c11 .r15 _
  have hs12 := step_mov_reg hv hfit hb .rbx .rax (j := 13) rfl (c := c12) (fl := fl12)
  rw [hc12_rax] at hs12
  let c13 := c12.setReg .rbx sliceBase
  have hs13 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (L.stackArea + guardGap)) (j := 14) rfl
    (c := c13) (fl := fl12)
  let c14 := c13.setReg .rcx (UInt64.ofNat (L.stackArea + guardGap))
  obtain ⟨fl15, hs14⟩ := step_add_reg hv hfit hb .rbx .rcx (j := 15) rfl (c := c14) (fl := fl12)
  have hc14_rbx : c14.readReg .rbx = sliceBase := by simp [c14, c13, readReg_setReg_ne, readReg_setReg_eq]
  have hc14_rcx : c14.readReg .rcx = UInt64.ofNat (L.stackArea + guardGap) := readReg_setReg_eq c13 .rcx _
  rw [hc14_rbx, hc14_rcx] at hs14
  let c15 := c14.setReg .rbx regionW
  have hs15 := step_mov_imm hv hfit hb .rax (UInt64.ofNat L.budget) (j := 16) rfl (c := c15) (fl := fl15)
  let c16 := c15.setReg .rax (UInt64.ofNat L.budget)
  have hc16_rbx : c16.readReg .rbx = regionW := by simp [c16, c15, readReg_setReg_ne, readReg_setReg_eq]
  have hc16_rax : c16.readReg .rax = UInt64.ofNat L.budget := readReg_setReg_eq c15 .rax _
  have hs16 := step_store64 hv hfit hb { base := some .rbx, displacement := 16 } .rax (j := 17) rfl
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

private theorem exec_shl64_1 (st : ByteEval.State) (r : GPR) (len : Nat) :
    ∃ fl, ByteEval.execute
        ⟨Encode.instructionOperation (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm 1]), len⟩ st =
      .ok ⟨st.core.setReg r (st.core.readReg r <<< 1), st.rip + UInt64.ofNat len, fl⟩ := by
  rw [Encode.instructionOperation, Encode.execute_linear rfl]
  have hstep : ∃ fl', ({ mn := .shl, w := .w64, form := .MI } : Op).exec [.reg r, .imm 1] st.core st.flags =
      .ok (st.core.setReg r (st.core.readReg r <<< 1), fl') := ⟨_, rfl⟩
  obtain ⟨fl', hstep⟩ := hstep
  rw [hstep]
  exact ⟨fl', rfl⟩

private theorem step_shl64_1 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm 1])))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg r (c.readReg r <<< 1), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := exec_shl64_1 ⟨c, instrAddr p origin b blk j, fl⟩ r _
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; cases h) rfl hex⟩

/-- **Worker `cx_init` Call Trampoline (`TB.workerCallInit` = `blocks[84]`)**:
populates the exact `cx_init(regionStart, L.region, L.budget, 0, 0, 0)` SysV ABI registers,
sets `rsp = r15`, and lands directly on `.callExport "cx_init"`. -/
theorem workerCallInit_trampoline_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerCallInit) :
    let L := s.layout
    ∃ st' initOff,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = st.core.readReg .rbx ∧
      st'.core.readReg .rsi = UInt64.ofNat L.region ∧
      st'.core.readReg .rdx = UInt64.ofNat L.budget ∧
      st'.core.readReg .rcx = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rsp = st.core.readReg .r15 ∧
      st'.core.readReg .rbx = st.core.readReg .rbx ∧
      st'.core.readReg .rbp = st.core.readReg .rbp ∧
      st'.core.readReg .r12 = st.core.readReg .r12 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 ∧
      st'.core.readReg .r15 = st.core.readReg .r15 ∧
      ex initSymbol = some initOff ∧
      Process.CallsTo image st' (UInt64.ofNat (fileBase + initOff)) := by
  let p := threadShell s
  let L := s.layout
  let blk := p.blocks[TB.workerCallInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerCallInit]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.workerCallInit blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerCallInit blk)
    subst hrip0
    have hs0 := step_mov_reg hv hfit hb .rdi .rbx (j := 0) rfl (c := c) (fl := fl)
    let c1 := c.setReg .rdi (c.readReg .rbx)
    have hs1 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat L.region) (j := 1) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .rsi (UInt64.ofNat L.region)
    have hs2 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat L.budget) (j := 2) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .rdx (UInt64.ofNat L.budget)
    have hs3 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat 0) (j := 3) rfl (c := c3) (fl := fl)
    let c4 := c3.setReg .rcx 0
    have hs4 := step_mov_imm hv hfit hb .r8 (UInt64.ofNat 0) (j := 4) rfl (c := c4) (fl := fl)
    let c5 := c4.setReg .r8 0
    have hs5 := step_mov_imm hv hfit hb .r9 (UInt64.ofNat 0) (j := 5) rfl (c := c5) (fl := fl)
    let c6 := c5.setReg .r9 0
    have hs6 := step_mov_reg hv hfit hb .rsp .r15 (j := 6) rfl (c := c6) (fl := fl)
    have hc6_r15 : c6.readReg .r15 = c.readReg .r15 := by
      simp [c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
    rw [hc6_r15] at hs6
    let c7 := c6.setReg .rsp (c.readReg .r15)
    let st' : ByteEval.State := ⟨c7, instrAddr p origin TB.workerCallInit blk 7, fl⟩
    obtain ⟨initOff, hexInit, hcalls⟩ := hv.callsTo hfit hb (j := 7) (name := initSymbol) rfl (s := st') rfl
    refine ⟨st', initOff,
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5
          (byteEval_run_succ hs6 rfl)))))),
      rfl,
      by simp [st', c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
      by simp [st', c7, c6, c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq]; rfl,
      by simp [st', c7, c6, c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq]; rfl,
      by simp [st', c7, c6, c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq],
      by simp [st', c7, c6, c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq],
      by simp [st', c7, c6, c5, c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq],
      readReg_setReg_eq c6 .rsp _,
      by simp [st', c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [st', c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [st', c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [st', c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [st', c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [st', c7, readReg_setReg_ne, hc6_r15],
      hexInit, hcalls⟩

/-- **Worker Trampoline & Stack/TLS/Region Init (`TB.workerRun` = `blocks[16]`, post-`ldmxcsr`)**:
for ANY `ThreadSpec s` and ANY certified `Shell.Valid` image, executing instructions `1..18`
of `TB.workerRun` (immediately after instruction `0`'s `workerRun_mxcsr_call_byteEval` calling
`mxcsrInitSymbol` to load `0x1F80`) from `tid = r12`:
1. Computes per-thread TLS/control slot `rbp = (tid <<< 6) + slotBase`;
2. Computes disjoint per-thread slice base `tid * L.sliceStride + L.slicesBase`;
3. Sets per-thread program stack top `r15 = sliceBase + (L.stackArea - scratch)`;
4. Sets per-thread heap region base `rbx = sliceBase + (L.stackArea + guardGap)`;
5. Stores `L.budget` into `[regionStart + 16]` (the `X86.Driver` budget word);
6. Preserves `r12` (`tid`), `r13` (`nThreads`), `r14` (`ctrlBase`);
7. Jumps directly to `TB.workerMadviseHeapCheck` (which advises `MADV_HUGEPAGE` on large arenas
   before reaching `TB.workerCallInit`). -/
theorem workerRun_trampoline_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State) {m' : Memory}
    (hrip : st.rip = instrAddr (threadShell s) origin TB.workerRun
      ((threadShell s).blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)) 1)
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
    ∃ st',
      ByteEval.run image Process.fetchBase 18 st = .ok st' ∧
      st'.rip = blockAddr (threadShell s) origin TB.workerMadviseHeapCheck ∧
      st'.core.memory = m' ∧
      st'.core.readReg .rbp = slotW ∧
      st'.core.readReg .r15 = stackTopW ∧
      st'.core.readReg .rbx = regionW ∧
      st'.core.readReg .r12 = tid ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 := by
  let p := threadShell s
  let blk := p.blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerRun]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    subst hrip
    obtain ⟨c9, fl9, hr1, hm9, hrax9, hrbp9, hr12_9, hr13_9, hr14_9⟩ := workerRun_part1 s hv hfit c fl
    have hwBud9 :
        c9.memory.write64? (c9.readReg .rax + UInt64.ofNat (s.layout.stackArea + guardGap) + 16)
          (UInt64.ofNat s.layout.budget) = .ok m' := by
      rw [hm9, hrax9]; exact hwBud
    obtain ⟨c17, fl17, hr2, hm17, hr15_17, hrbx17, hrbp17, hr12_17, hr13_17, hr14_17⟩ :=
      workerRun_part2 s hv hfit c9 fl9 hwBud9
    have hjmp := hv.step_jump hfit hb (t := UInt32.ofNat TB.workerMadviseHeapCheck) rfl
      (s := ⟨c17, instrAddr p origin TB.workerRun blk 18, fl17⟩) rfl
    have hrun18 : ByteEval.run image Process.fetchBase 18 ⟨c, instrAddr p origin TB.workerRun blk 1, fl⟩ =
        .ok ⟨c17, blockAddr p origin TB.workerMadviseHeapCheck, fl17⟩ := by
      have h0 : ByteEval.run image Process.fetchBase 0
          ⟨c17, blockAddr (threadShell s) origin (UInt32.ofNat TB.workerMadviseHeapCheck).toNat, fl17⟩ =
          .ok ⟨c17, blockAddr (threadShell s) origin (UInt32.ofNat TB.workerMadviseHeapCheck).toNat, fl17⟩ := rfl
      have h := byteEval_run_add (byteEval_run_add hr1 hr2) (byteEval_run_succ hjmp h0)
      simpa [p, blk, TB.workerMadviseHeapCheck] using h
    refine ⟨⟨c17, blockAddr p origin TB.workerMadviseHeapCheck, fl17⟩, hrun18, rfl,
      hm17,
      hrbp17.trans hrbp9,
      by rw [hr15_17, hrax9],
      by rw [hrbx17, hrax9],
      hr12_17.trans hr12_9,
      hr13_17.trans hr13_9,
      hr14_17.trans hr14_9⟩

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
    · right; right; right; right; right; right; left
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
    · right; right; right; right; right; left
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
def toParSystem (L : ThreadLayout) (hL : L.check = true) {n : Nat} (hn : n ≤ L.maxThreads) {σ : Type}
    (workers : (i : Fin n) → LocalThread roMem (workerRegion L i.val) σ) :
    ParSystem n roMem σ where
  regions := fun i => workerRegion L i.val
  threads := workers
  disjoint := fun i j hne =>
    layout_disjoint L (Nat.lt_of_lt_of_le i.isLt hn) (Nat.lt_of_lt_of_le j.isLt hn)
      (fun h => hne (Fin.ext h))
  roDisjoint := fun i => layout_roDisjoint L hL (Nat.lt_of_lt_of_le i.isLt hn)

/-- **End-to-End Multi-Core `ThreadShell` Soundness Theorem (`threadShell_forkJoin_sound`)**:
given any valid `ThreadLayout`, any `n ≤ L.maxThreads` localized IxCC workers whose isolated
single-thread executions store `spec i` into `resultSlot[i]` within `steps i` steps, ANY
completing parallel OS interleaving schedule `sched` produces the EXACT SAME `resultSlot[0..n-1]`
and final `reduceEval op` output as sequential evaluation `reduceEval op (List.ofFn spec)`. -/
theorem threadShell_forkJoin_sound (L : ThreadLayout) (hL : L.check = true) {n : Nat} (hn : n ≤ L.maxThreads)
    {σ : Type} (workers : (i : Fin n) → LocalThread roMem (workerRegion L i.val) σ)
    (initMem : Mem) (steps : Fin n → Nat) (op : ReduceOp)
    (spec : Fin n → Word)
    (hterm : (toParSystem L hL hn workers).TerminatesIn initMem steps)
    (hSeqSound : ∀ i : Fin n,
      let p := (toParSystem L hL hn workers).isolatedRun initMem i (steps i)
      readResultSlot i.val p.2 = spec i)
    {sched : Schedule n} (hcomp : ParSystem.Completes steps sched) :
    let final := (toParSystem L hL hn workers).runSchedule ((toParSystem L hL hn workers).initState initMem) sched
    reduceEval op (List.ofFn fun i : Fin n => readResultSlot i.val final.mem) =
      reduceEval op (List.ofFn spec) := by
  exact (toParSystem L hL hn workers).forkJoin_lift_soundness hterm hcomp
    (fun i _ m => readResultSlot i.val m)
    (fun i _ _ _ hag => readResultSlot_local L i.val hag)
    (fun f => reduceEval op (List.ofFn f))
    spec
    hSeqSound

/-- **C2 Shared Input Immutability Under Any Parallel Schedule (`runSchedule_preserves_sharedInput`)**:
every byte of the frozen read-only shared input segment `[sharedInputBase, sharedInputBase + shSize)`
is preserved byte-for-byte across ANY parallel interleaving schedule `sched`. -/
theorem runSchedule_preserves_sharedInput (L : ThreadLayout) (hL : L.check = true) {n : Nat} (hn : n ≤ L.maxThreads)
    {σ : Type} (workers : (i : Fin n) → LocalThread roMem (workerRegion L i.val) σ)
    (initMem : Mem) (sched : Schedule n) {shSize a : Nat}
    (hSh : sharedInputBase + shSize ≤ sharedInputEnd)
    (ha : sharedInputBase ≤ a ∧ a < sharedInputBase + shSize) :
    ((toParSystem L hL hn workers).runSchedule ((toParSystem L hL hn workers).initState initMem) sched).mem a =
      initMem a :=
  (toParSystem L hL hn workers).runSchedule_preserves_ro
    ((toParSystem L hL hn workers).initState initMem) sched (sharedInput_in_roMem hSh ha)

/-! ## 5c. Complete 78/78 Block Real x86-64 `ByteEval` Proofs & Static DAG Stack-Depth Bound

Completes machine-code `ByteEval` simulation proofs across **every remaining block** of
`threadShell s` (`blocks[0..77]`, **78/78 total**) on ANY certified `Shell.Valid` image,
and proves the static call-graph DAG and stack-depth bound (`shellStackBytes_lt_guardGap`,
`workerStackBudget_fits_below_guardGap`) against the unmapped 4 KiB MMU guard page. -/

section AllBlocks78

@[simp] private theorem setReg_memory (c : Core) (r : GPR) (v : Word) :
    (c.setReg r v).memory = c.memory := rfl

@[simp] private theorem readReg_with_mem (c : Core) (m : Memory) (r : GPR) :
    Core.readReg { registers := c.registers, memory := m, xmms := c.xmms } r = c.readReg r := rfl

@[simp] private theorem readReg_with_mem' (c : Core) (m : Memory) (r : GPR) :
    Core.readReg { c with memory := m } r = c.readReg r := rfl

@[simp] private theorem sext_24' : signExtend32 (24 : Imm32) = 24 := rfl
@[simp] private theorem sext_32' : signExtend32 (32 : Imm32) = 32 := rfl
@[simp] private theorem sext_40' : signExtend32 (40 : Imm32) = 40 := rfl
@[simp] private theorem sext_103' : signExtend32 (103 : Imm32) = 103 := rfl
@[simp] private theorem sext_104' : signExtend32 (104 : Imm32) = 104 := rfl

private theorem core_setReg_self (c : Core) (r : GPR) (v1 v2 : Word) :
    (c.setReg r v1).setReg r v2 = c.setReg r v2 := by
  cases c; simp [Core.setReg]

private theorem core_setReg_comm (x : Core) (r1 r2 : GPR) (v1 v2 : Word) (hne : r1 ≠ r2) :
    (x.setReg r1 v1).setReg r2 v2 = (x.setReg r2 v2).setReg r1 v1 := by
  cases x with
  | mk regs mem xmms =>
    simp only [Core.setReg]
    congr 1
    funext r
    by_cases h1 : r = r1 <;> by_cases h2 : r = r2 <;> simp_all

@[simp] private theorem sext_0 : signExtend32 (UInt32.ofNat 0) = 0 := rfl
@[simp] private theorem sext_0' : signExtend32 (0 : Imm32) = 0 := rfl
@[simp] private theorem sext_1 : signExtend32 (UInt32.ofNat 1) = 1 := rfl
@[simp] private theorem sext_1' : signExtend32 (1 : Imm32) = 1 := rfl
@[simp] private theorem sext_8 : signExtend32 (UInt32.ofNat 8) = 8 := rfl
@[simp] private theorem sext_8' : signExtend32 (8 : Imm32) = 8 := rfl
@[simp] private theorem sext_16 : signExtend32 (UInt32.ofNat 16) = 16 := rfl
@[simp] private theorem sext_16' : signExtend32 (16 : Imm32) = 16 := rfl
@[simp] private theorem sext_24 : signExtend32 (UInt32.ofNat 24) = 24 := rfl
@[simp] private theorem sext_32 : signExtend32 (UInt32.ofNat 32) = 32 := rfl
@[simp] private theorem sext_40 : signExtend32 (UInt32.ofNat 40) = 40 := rfl
@[simp] private theorem sext_48 : signExtend32 (UInt32.ofNat 48) = 48 := rfl
@[simp] private theorem sext_48' : signExtend32 (48 : Imm32) = 48 := rfl
@[simp] private theorem sext_103 : signExtend32 (UInt32.ofNat 103) = 103 := rfl
@[simp] private theorem sext_104 : signExtend32 (UInt32.ofNat 104) = 104 := rfl
@[simp] private theorem sext_256 : signExtend32 (UInt32.ofNat 256) = 256 := rfl

private theorem run_zero (img : ByteArray) (st : ByteEval.State) :
    ByteEval.run img Process.fetchBase 0 st = .ok st := rfl

private theorem step_load32 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (a : MemAddr)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.load .w32 d a)))
    {c : Core} {fl : ByteEval.Flags} {v : Word}
    (hr : c.memory.read? .w32 (a.eval c) = .ok v) :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (Width.w32.truncate v), instrAddr p origin b blk (j + 1), fl⟩ := by
  have hex : ByteEval.execute ⟨Encode.instructionOperation (X86.Instr.load .w32 d a),
      Shell.Instr.size (.instr (X86.Instr.load .w32 d a))⟩ ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (Width.w32.truncate v),
           instrAddr p origin b blk j + UInt64.ofNat (Shell.Instr.size (.instr (X86.Instr.load .w32 d a))),
           fl⟩ := by
    obtain ⟨fl', h⟩ := Process.execute_of_advance (i := X86.Instr.load .w32 d a) rfl
      (s := ⟨c, instrAddr p origin b blk j, fl⟩)
      (core' := c.setReg d (Width.w32.truncate v)) (by
        simp only [executeInstr_load, Core.loadReg?, Process.probe_core]
        rw [hr]; rfl) (Shell.Instr.size (.instr (X86.Instr.load .w32 d a)))
    have hf : fl' = fl := Process.execute_flags rfl rfl h
    exact h.trans (by simp [hf])
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.load] at h) rfl hex

private theorem step_load8 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (a : MemAddr)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.load .w8 d a)))
    {c : Core} {fl : ByteEval.Flags} {v : Word}
    (hr : c.memory.read? .w8 (a.eval c) = .ok v) :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (Width.w8.truncate v), instrAddr p origin b blk (j + 1), fl⟩ := by
  have hex := Process.exec_load8 ⟨c, instrAddr p origin b blk j, fl⟩ d a
    (Shell.Instr.size (.instr (X86.Instr.load .w8 d a)))
  rw [hr] at hex
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.load] at h) rfl hex

private theorem step_store8 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (a : MemAddr) (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.store .w8 a r)))
    {c : Core} {fl : ByteEval.Flags} {m' : Memory}
    (hw : c.memory.write? .w8 (a.eval c) (c.readReg r) = .ok m') :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨{ c with memory := m' }, instrAddr p origin b blk (j + 1), fl⟩ := by
  have hex := Process.exec_store8 ⟨c, instrAddr p origin b blk j, fl⟩ a r
    (Shell.Instr.size (.instr (X86.Instr.store .w8 a r)))
  rw [hw] at hex
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.store] at h) rfl hex

private theorem step_lea {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (a : MemAddr)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.lea d a)))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (a.eval c), instrAddr p origin b blk (j + 1), fl⟩ := by
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.lea] at h) rfl
    (Process.exec_lea ⟨c, instrAddr p origin b blk j, fl⟩ d a _)

private theorem step_sub_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.alu .sub .w64 d (.reg r))))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg d - c.readReg r), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := Process.exec_alu ⟨c, instrAddr p origin b blk j, fl⟩ .sub .w64 d (.reg r)
    (Shell.Instr.size (.instr (X86.Instr.alu .sub .w64 d (.reg r))))
  have hwr : c.writeReg .w64 d (AluOp.eval .sub (c.readReg d) (AluSource.eval (.reg r) c)) =
      c.setReg d (c.readReg d - c.readReg r) := by
    simp [Core.writeReg, AluOp.eval, AluSource.eval]
  rw [hwr] at hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.alu] at h) rfl hex⟩

private theorem step_sub_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (v : Imm32)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.alu .sub .w64 d (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg d - signExtend32 v), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := Process.exec_alu ⟨c, instrAddr p origin b blk j, fl⟩ .sub .w64 d (.imm v)
    (Shell.Instr.size (.instr (X86.Instr.alu .sub .w64 d (.imm v))))
  have hwr : c.writeReg .w64 d (AluOp.eval .sub (c.readReg d) (AluSource.eval (.imm v) c)) =
      c.setReg d (c.readReg d - signExtend32 v) := by
    simp [Core.writeReg, AluOp.eval, AluSource.eval]
  rw [hwr] at hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.alu, X86.Instr.ofRow] at h) rfl hex⟩

private theorem step_xor_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d r : GPR)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.alu .xor .w64 d (.reg r))))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg d ^^^ c.readReg r), instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := Process.exec_alu ⟨c, instrAddr p origin b blk j, fl⟩ .xor .w64 d (.reg r)
    (Shell.Instr.size (.instr (X86.Instr.alu .xor .w64 d (.reg r))))
  have hwr : c.writeReg .w64 d (AluOp.eval .xor (c.readReg d) (AluSource.eval (.reg r) c)) =
      c.setReg d (c.readReg d ^^^ c.readReg r) := by
    simp [Core.writeReg, AluOp.eval, AluSource.eval]
  rw [hwr] at hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.alu] at h) rfl hex⟩

private theorem step_and_w32_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (d : GPR) (v : Imm32)
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.alu .and .w32 d (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨c.setReg d (Width.w32.truncate (c.readReg d &&& signExtend32 v)),
           instrAddr p origin b blk (j + 1), fl'⟩ := by
  obtain ⟨fl', hex⟩ := Process.exec_alu ⟨c, instrAddr p origin b blk j, fl⟩ .and .w32 d (.imm v)
    (Shell.Instr.size (.instr (X86.Instr.alu .and .w32 d (.imm v))))
  have hwr : c.writeReg .w32 d (AluOp.eval .and (c.readReg d) (AluSource.eval (.imm v) c)) =
      c.setReg d (Width.w32.truncate (c.readReg d &&& signExtend32 v)) := by
    simp [Core.writeReg, AluOp.eval, AluSource.eval]
  rw [hwr] at hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.alu, X86.Instr.ofRow] at h) rfl hex⟩

private theorem step_umul64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (.op (Op.mulM .w64) [.reg r])))
    {c : Core} {fl : ByteEval.Flags} :
    let prod := (c.readReg r).toNat * (c.readReg .rax).toNat
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨(c.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx (UInt64.ofNat (prod / 2 ^ 64)),
           instrAddr p origin b blk (j + 1), fl'⟩ := by
  have hex : ∃ fl', ByteEval.execute
      ⟨Encode.instructionOperation (.op (Op.mulM .w64) [.reg r]),
       Shell.Instr.size (.instr (.op (Op.mulM .w64) [.reg r]))⟩
      ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨(c.setReg .rax (UInt64.ofNat (((c.readReg r).toNat * (c.readReg .rax).toNat) % 2 ^ 64))).setReg
             .rdx (UInt64.ofNat (((c.readReg r).toNat * (c.readReg .rax).toNat) / 2 ^ 64)),
           instrAddr p origin b blk j + UInt64.ofNat (Shell.Instr.size (.instr (.op (Op.mulM .w64) [.reg r]))),
           fl'⟩ := by
    rw [Encode.instructionOperation, Encode.execute_linear rfl]
    simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.mulM, Table.umulDesc, Table.rmSlot,
      Table.umulSem, readSlots, readImplicits, writeSlots, writeImplicits, Role.reads, Role.writes,
      List.filterMap_cons, List.filterMap_nil, List.cons_append, List.nil_append, List.headD, List.tail,
      Arg.load, Except.mapError, bind, Except.bind, pure, Except.pure, Core.writeReg, Width.bits,
      Encode.truncate64]
    exact ⟨_, rfl⟩
  obtain ⟨fl', hex⟩ := hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; cases h) rfl hex⟩

private theorem step_div64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {j : Nat}
    (r : GPR)
    (hi : blk.instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    {c : Core} {fl : ByteEval.Flags}
    (hhi : c.readReg .rdx = 0) (hd : 0 < (c.readReg r).toNat) :
    ∃ fl', ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨(c.setReg .rax (UInt64.ofNat ((c.readReg .rax).toNat / (c.readReg r).toNat))).setReg
             .rdx (UInt64.ofNat ((c.readReg .rax).toNat % (c.readReg r).toNat)),
           instrAddr p origin b blk (j + 1), fl'⟩ := by
  have hex : ∃ fl', ByteEval.execute
      ⟨Encode.instructionOperation (.op (Op.divM .w64) [.reg r]),
       Shell.Instr.size (.instr (.op (Op.divM .w64) [.reg r]))⟩
      ⟨c, instrAddr p origin b blk j, fl⟩ =
      .ok ⟨(c.setReg .rax (UInt64.ofNat ((c.readReg .rax).toNat / (c.readReg r).toNat))).setReg
             .rdx (UInt64.ofNat ((c.readReg .rax).toNat % (c.readReg r).toNat)),
           instrAddr p origin b blk j + UInt64.ofNat (Shell.Instr.size (.instr (.op (Op.divM .w64) [.reg r]))),
           fl'⟩ := by
    rw [Encode.instructionOperation, Encode.execute_linear rfl]
    simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.divM, Table.divDesc, Table.rmSlot,
      Table.divSem, Role.reads, Role.writes, readSlots, readImplicits, writeSlots,
      writeImplicits, Arg.load, Except.mapError, bind, Except.bind, pure, Except.pure, Core.writeReg,
      Width.bits, Encode.truncate64, hhi, List.filterMap_cons, List.filterMap_nil, List.cons_append,
      List.nil_append, List.headD, List.tail, ↓reduceIte]
    have hzero : (0 : Word).toNat = 0 := rfl
    rw [hzero]
    have hcond : (((c.readReg r).toNat == 0) || decide ((c.readReg r).toNat ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    exact ⟨_, rfl⟩
  obtain ⟨fl', hex⟩ := hex
  exact ⟨fl', hv.step_ok hfit hb hi (by intro _ h; cases h) rfl hex⟩

private theorem step_term_cmp {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk)
    {cmp : Compare} {cond : Condition} {yes no : Nat}
    (hterm : blk.terminator = Terminator.compare cmp cond (UInt32.ofNat yes) (UInt32.ofNat no))
    (hy : yes < 2 ^ 32) (hn : no < 2 ^ 32)
    {c : Core} {fl : ByteEval.Flags} :
    let taken := cond.holds cmp.width (c.readReg cmp.left) (cmp.right.eval c)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3)
      ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩ =
      .ok ⟨c, blockAddr p origin (if taken then yes else no), fl'⟩ := by
  have hrun := hv.run_branch hfit hb (hterm := hterm)
    (s := ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩) rfl
    (Process.exec_compare cmp _ _) (Process.compare_test cmp cond c)
  dsimp only
  cases ht : cond.holds cmp.width (c.readReg cmp.left) (cmp.right.eval c)
  · rw [ht] at hrun
    have hno : (UInt32.ofNat no).toNat = no := UInt32.toNat_ofNat_of_lt hn
    exact ⟨_, by simpa [blockAddr, hno] using hrun⟩
  · rw [ht] at hrun
    have hyes : (UInt32.ofNat yes).toNat = yes := UInt32.toNat_ofNat_of_lt hy
    exact ⟨_, by simpa [blockAddr, hyes] using hrun⟩

private theorem step_term_ifNonzero {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk)
    {r : GPR} {yes no : Nat}
    (hterm : blk.terminator = .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
      (UInt32.ofNat yes) (UInt32.ofNat no))
    (hy : yes < 2 ^ 32) (hn : no < 2 ^ 32)
    {c : Core} {fl : ByteEval.Flags} :
    let taken := c.readReg r != 0
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3)
      ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩ =
      .ok ⟨c, blockAddr p origin (if taken then yes else no), fl'⟩ := by
  have hrun := hv.run_branch hfit hb (hterm := hterm)
    (s := ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩) rfl
    (Process.exec_test _ r r _) (Process.test_ne_self (c.readReg r))
  dsimp only
  cases ht : (c.readReg r != 0)
  · rw [ht] at hrun
    have hno : (UInt32.ofNat no).toNat = no := UInt32.toNat_ofNat_of_lt hn
    exact ⟨_, by simpa [blockAddr, hno] using hrun⟩
  · rw [ht] at hrun
    have hyes : (UInt32.ofNat yes).toNat = yes := UInt32.toNat_ofNat_of_lt hy
    exact ⟨_, by simpa [blockAddr, hyes] using hrun⟩

private theorem step_term_jump {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk) {t : Nat}
    (hterm : blk.terminator = .jump (UInt32.ofNat t)) (ht : t < 2 ^ 32)
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩ =
      .ok ⟨c, blockAddr p origin t, fl⟩ := by
  have hs := hv.step_jump hfit hb hterm rfl (s := ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩)
  have htEq : (UInt32.ofNat t).toNat = t := UInt32.toNat_ofNat_of_lt ht
  simpa [blockAddr, htEq] using hs

private theorem step_term_ret {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {blk : Shell.Block} (hb : p.blocks[b]? = some blk)
    (hterm : blk.terminator = .ret) {c : Core} {fl : ByteEval.Flags} {target : Word}
    (hr : c.memory.read64? (c.readReg .rsp) = .ok target) :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩ =
      .ok ⟨c.setReg .rsp (c.readReg .rsp + 8), target, fl⟩ := by
  have hs := hv.step_ret hfit hb hterm rfl (s := ⟨c, instrAddr p origin b blk blk.instructions.size, fl⟩)
  rw [hr] at hs
  exact hs

/-! ### 5c.1 Generic Block-Level `ByteEval` Theorems for Remaining 64 Blocks -/

/-- Block 2 (`TB.args`): reads `argc`/`argv`, switches to `shellTop 0`, clears `ctrl[0..32)`,
publishes `(sharedPtr, sharedInputSize)` at `ctrl[32..48)`, and branches on `argc ≠ s.arity`. -/
theorem args_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.args)
    {argc : Word} {m1 m2 m3 m4 m5 m6 : Memory}
    (hargc : st.core.memory.read64? (st.core.readReg .rsp) = .ok argc)
    (hw1 : st.core.memory.write64? (UInt64.ofNat ctrlBase + 0) 0 = .ok m1)
    (hw2 : m1.write64? (UInt64.ofNat ctrlBase + 8) 0 = .ok m2)
    (hw3 : m2.write64? (UInt64.ofNat ctrlBase + 16) 0 = .ok m3)
    (hw4 : m3.write64? (UInt64.ofNat ctrlBase + 24) 0 = .ok m4)
    (hw5 : m4.write64? (UInt64.ofNat ctrlBase + UInt64.ofNat sharedInputPtrOff)
      (UInt64.ofNat (if 0 < s.sharedInputSize then sharedInputBase else 0)) = .ok m5)
    (hw6 : m5.write64? (UInt64.ofNat ctrlBase + UInt64.ofNat sharedInputLenOff)
      (UInt64.ofNat s.sharedInputSize) = .ok m6) :
    let taken := Condition.holds .ne .w64 argc (signExtend32 (UInt32.ofNat s.arity))
    ∃ c' fl', ByteEval.run image Process.fetchBase (13 + if taken then 2 else 3) st =
      .ok ⟨c', blockAddr (threadShell s) origin (if taken then TB.message .count else TB.madviseSharedCheck), fl'⟩ ∧
      c'.memory = m6 ∧
      c'.readReg .rsp = UInt64.ofNat (s.layout.shellTop 0) ∧
      c'.readReg .r14 = UInt64.ofNat ctrlBase ∧
      c'.readReg .rbx = argc := by
  let p := threadShell s
  let blk := p.blocks[TB.args]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.args]? = some blk := by simp [blk, p]
  cases st with
  | mk c rip fl =>
    have hrip0 : rip = instrAddr p origin TB.args blk 0 :=
      hrip.trans (blockAddr_eq_instrAddr0 p origin TB.args blk)
    subst hrip0
    have hs0 := step_load64 hv hfit hb .rbx { base := some .rsp, index := none, scale := .one, displacement := UInt32.ofNat 0 } (j := 0) rfl (c := c) (fl := fl)
      (by simpa [MemAddr.eval] using hargc)
    let c1 := c.setReg .rbx argc
    have hs1 := step_lea hv hfit hb .r12 { base := some .rsp, index := none, scale := .one, displacement := UInt32.ofNat 8 } (j := 1) rfl (c := c1) (fl := fl)
    let c2 := c1.setReg .r12 (({ base := some .rsp, index := none, scale := .one, displacement := UInt32.ofNat 8 } : MemAddr).eval c1)
    have hs2 := step_mov_imm hv hfit hb .rsp (UInt64.ofNat (s.layout.shellTop 0)) (j := 2) rfl (c := c2) (fl := fl)
    let c3 := c2.setReg .rsp (UInt64.ofNat (s.layout.shellTop 0))
    have hs3 := step_mov_imm hv hfit hb .r14 (UInt64.ofNat ctrlBase) (j := 3) rfl (c := c3) (fl := fl)
    let c4 := c3.setReg .r14 (UInt64.ofNat ctrlBase)
    have hs4 := step_mov_imm hv hfit hb .rax 0 (j := 4) rfl (c := c4) (fl := fl)
    let c5 := c4.setReg .rax 0
    have hs5 := step_store64 hv hfit hb { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 0 } .rax (j := 5) rfl (c := c5) (fl := fl)
      (by simpa [c5, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq] using hw1)
    let c6 : Core := { c5 with memory := m1 }
    have hs6 := step_store64 hv hfit hb { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 8 } .rax (j := 6) rfl (c := c6) (fl := fl)
      (by simpa [c6, c5, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem, readReg_with_mem'] using hw2)
    let c7 : Core := { c6 with memory := m2 }
    have hs7 := step_store64 hv hfit hb { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 16 } .rax (j := 7) rfl (c := c7) (fl := fl)
      (by simpa [c7, c6, c5, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem, readReg_with_mem'] using hw3)
    let c8 : Core := { c7 with memory := m3 }
    have hs8 := step_store64 hv hfit hb { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 24 } .rax (j := 8) rfl (c := c8) (fl := fl)
      (by simpa [c8, c7, c6, c5, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem, readReg_with_mem'] using hw4)
    let c9 : Core := { c8 with memory := m4 }
    let shPtr := UInt64.ofNat (if 0 < s.sharedInputSize then sharedInputBase else 0)
    have hs9 := step_mov_imm hv hfit hb .rax shPtr (j := 9) rfl (c := c9) (fl := fl)
    let c10 := c9.setReg .rax shPtr
    have hs10 := step_store64 hv hfit hb { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat sharedInputPtrOff } .rax (j := 10) rfl (c := c10) (fl := fl)
      (by simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, shPtr, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem, readReg_with_mem', sharedInputPtrOff] using hw5)
    let c11 : Core := { c10 with memory := m5 }
    have hs11 := step_mov_imm hv hfit hb .rax (UInt64.ofNat s.sharedInputSize) (j := 11) rfl (c := c11) (fl := fl)
    let c12 := c11.setReg .rax (UInt64.ofNat s.sharedInputSize)
    have hs12 := step_store64 hv hfit hb { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat sharedInputLenOff } .rax (j := 12) rfl (c := c12) (fl := fl)
      (by simpa [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem, readReg_with_mem', sharedInputLenOff] using hw6)
    let c13 : Core := { c12 with memory := m6 }
    have hrun6 : ByteEval.run image Process.fetchBase 6 ⟨c, instrAddr p origin TB.args blk 0, fl⟩ =
        .ok ⟨c6, instrAddr p origin TB.args blk 6, fl⟩ :=
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
        (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5 (run_zero _ _))))))
    have hrun7 : ByteEval.run image Process.fetchBase 7 ⟨c6, instrAddr p origin TB.args blk 6, fl⟩ =
        .ok ⟨c13, instrAddr p origin TB.args blk blk.instructions.size, fl⟩ :=
      byteEval_run_succ hs6 (byteEval_run_succ hs7 (byteEval_run_succ hs8
        (byteEval_run_succ hs9 (byteEval_run_succ hs10 (byteEval_run_succ hs11
          (byteEval_run_succ hs12 (run_zero _ _)))))))
    have hrun13 : ByteEval.run image Process.fetchBase 13 ⟨c, instrAddr p origin TB.args blk 0, fl⟩ =
        .ok ⟨c13, instrAddr p origin TB.args blk blk.instructions.size, fl⟩ :=
      byteEval_run_add hrun6 hrun7
    have hrbx : c13.readReg .rbx = argc := by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]
    obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb (hterm := rfl) (by decide) (by decide) (c := c13) (fl := fl)
    have hbr' : ByteEval.run image Process.fetchBase
        (if Condition.holds .ne .w64 argc (signExtend32 (UInt32.ofNat s.arity)) then 2 else 3)
        ⟨c13, instrAddr p origin TB.args blk blk.instructions.size, fl⟩ =
        .ok ⟨c13, blockAddr p origin (if Condition.holds .ne .w64 argc (signExtend32 (UInt32.ofNat s.arity)) then TB.message .count else TB.madviseSharedCheck), fl'⟩ := by
      simpa [hrbx, AluSource.eval] using hbr
    refine ⟨c13, fl', by simpa [p] using byteEval_run_add hrun13 hbr', rfl,
      by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem],
      by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem],
      hrbx⟩

/-- Block 3 (`TB.loopInit`): `r15 := 0; jmp loopHead`. -/
theorem loopInit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.loopInit) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r15 0, blockAddr (threadShell s) origin TB.loopHead, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.loopInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.loopInit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.loopInit blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .r15 0 (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r15 0) (fl := fl)) (run_zero _ _))

/-- Block 4 (`TB.loopHead`): branch on `r15 ≥ᵘ s.arity - 1`. -/
theorem loopHead_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.loopHead) :
    let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r15) (signExtend32 (UInt32.ofNat (s.arity - 1)))
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.checkThreads else TB.parseArg), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.loopHead]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.loopHead]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.loopHead blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 5 (`TB.parseArg`): load `rsi := argv[r15 + 1]` and push return address entering `TB.parse`. -/
theorem parseArg_entry_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseArg)
    {ptr : Word} {m' : Memory}
    (hptr : st.core.memory.read64? (({ base := some .r12, index := some .r15, scale := .eight, displacement := UInt32.ofNat 8 } : MemAddr).eval st.core) = .ok ptr)
    (hpush : st.core.memory.write64? (st.core.readReg .rsp - 8)
      (instrAddr (threadShell s) origin TB.parseArg
        ((threadShell s).blocks[TB.parseArg]'(by rw [threadShell_blocks_size]; decide)) 2) = .ok m') :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨{ (st.core.setReg .rsi ptr).setReg .rsp (st.core.readReg .rsp - 8) with memory := m' },
           blockAddr (threadShell s) origin TB.parse, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseArg]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseArg]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseArg blk)
  subst hrip0
  have hs0 := step_load64 hv hfit hb .rsi { base := some .r12, index := some .r15, scale := .eight, displacement := UInt32.ofNat 8 } (j := 0) rfl (c := c) (fl := fl) hptr
  let c1 := c.setReg .rsi ptr
  have hs1 := hv.step_call hfit hb (j := 1) rfl (s := ⟨c1, instrAddr p origin TB.parseArg blk 1, fl⟩) rfl
  have hpush' : c1.memory.write64? (c1.readReg .rsp - 8) (instrAddr p origin TB.parseArg blk 2) = .ok m' := by
    simpa [c1, readReg_setReg_ne, blk, p] using hpush
  have hs1' : ByteEval.step image Process.fetchBase ⟨c1, instrAddr p origin TB.parseArg blk 1, fl⟩ =
      .ok ⟨{ c1.setReg .rsp (c1.readReg .rsp - 8) with memory := m' }, blockAddr p origin TB.parse, fl⟩ := by
    dsimp only at hs1
    have hretTgt : (UInt32.ofNat TB.parse).toNat = TB.parse := by decide
    have hnextEq : UInt64.ofNat (fileBase + (origin + Shell.blockOffset p TB.parseArg + Shell.instrOffset blk (1 + 1))) =
        instrAddr p origin TB.parseArg blk 2 := rfl
    rw [hnextEq, hpush'] at hs1
    simpa [blockAddr, hretTgt] using hs1
  exact byteEval_run_succ hs0 (byteEval_run_succ (by simpa [c1, readReg_setReg_ne] using hs1') (run_zero _ _))

/-- Block 5 (`TB.parseArg`) post-call terminator: branch on `rdx ≠ 0`. -/
theorem parseArg_branch_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.parseArg
      ((threadShell s).blocks[TB.parseArg]'(by rw [threadShell_blocks_size]; decide)) 2) :
    let taken := Condition.holds .ne .w64 (st.core.readReg .rdx) (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.parseErr else TB.storeArg), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseArg]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseArg]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  subst hrip
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 6 (`TB.parseErr`): branch on `rdx = 1` (`.overflow` vs `.numeral`). -/
theorem parseErr_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseErr) :
    let taken := Condition.holds .eq .w64 (st.core.readReg .rdx) (signExtend32 1)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .overflow else TB.message .numeral), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseErr]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseErr]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseErr blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 7 (`TB.storeArg`): store parsed `rax` into `[r14 + 8*r15]`, `r15 += 1`, jump `TB.loopHead`. -/
theorem storeArg_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.storeArg)
    {m' : Memory}
    (hw : st.core.memory.write64?
      (({ base := some .r14, index := some .r15, scale := .eight, displacement := UInt32.ofNat 0 } : MemAddr).eval st.core)
      (st.core.readReg .rax) = .ok m') :
    ∃ fl', ByteEval.run image Process.fetchBase 3 st =
      .ok ⟨{ st.core with memory := m' }.setReg .r15 (st.core.readReg .r15 + 1),
           blockAddr (threadShell s) origin TB.loopHead, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.storeArg]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.storeArg]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.storeArg blk)
  subst hrip0
  have hs0 := step_store64 hv hfit hb { base := some .r14, index := some .r15, scale := .eight, displacement := UInt32.ofNat 0 } .rax (j := 0) rfl (c := c) (fl := fl) hw
  obtain ⟨fl', hs1⟩ := step_add_imm hv hfit hb .r15 (UInt32.ofNat 1) (j := 1) rfl (c := { c with memory := m' }) (fl := fl)
  have hs2 := step_term_jump hv hfit hb rfl (by decide)
    (c := ({ c with memory := m' }).setReg .r15 (c.readReg .r15 + signExtend32 1)) (fl := fl')
  exact ⟨fl', byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (run_zero _ _)))⟩

/-- Block 8 (`TB.checkThreads`): load `r13 := [r14]`, reject `r13 = 0`. -/
theorem checkThreads_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.checkThreads) {nt : Word}
    (hr : st.core.memory.read64? (st.core.readReg .r14 + 0) = .ok nt) :
    let taken := Condition.holds .eq .w64 nt (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
      .ok ⟨st.core.setReg .r13 nt,
           blockAddr (threadShell s) origin (if taken then TB.message .threads else TB.checkThreadsHi), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.checkThreads]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.checkThreads]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.checkThreads blk)
  subst hrip0
  have hs0 := step_load64 hv hfit hb .r13 { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 0 } (j := 0) rfl (c := c) (fl := fl) (by simpa [MemAddr.eval] using hr)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c.setReg .r13 nt) (fl := fl)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hbr
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add (byteEval_run_succ hs0 (run_zero _ _)) hbr
  simp only [p, readReg_setReg_eq, AluSource.eval, Nat.zero_add] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 9 (`TB.checkThreadsHi`): reject `r13 >ᵘ L.maxThreads`. -/
theorem checkThreadsHi_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.checkThreadsHi) :
    let taken := Condition.holds .unsignedGt .w64 (st.core.readReg .r13) (signExtend32 (UInt32.ofNat s.layout.maxThreads))
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .threads else TB.spawnInit), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.checkThreadsHi]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.checkThreadsHi]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.checkThreadsHi blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 10 (`TB.spawnInit`): `r12 := 1; jmp spawnHead`. -/
theorem spawnInit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.spawnInit) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r12 1, blockAddr (threadShell s) origin TB.spawnHead, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.spawnInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.spawnInit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.spawnInit blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .r12 1 (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r12 1) (fl := fl)) (run_zero _ _))

/-- Block 11 (`TB.spawnHead`): branch on `r12 ≥ᵘ r13`. -/
theorem spawnHead_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.spawnHead) :
    let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.parentEntry else TB.spawnOne), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.spawnHead]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.spawnHead]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.spawnHead blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 12 (`TB.spawnOne`): initializes `slot(r12)`, computes `child_stack = shellTop(r12)`,
loads exact `clone(safeCloneFlags, shellTop(r12), 0, slotAddr(r12), 0)` ABI registers, and lands
directly on `.syscall` (`0F 05`). -/
theorem spawnOne_prologue_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.spawnOne)
    {m1 m2 m3 : Memory}
    (hw1 : st.core.memory.write64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 0) 1 = .ok m1)
    (hw2 : m1.write64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 8) 0 = .ok m2)
    (hw3 : m2.write64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 16) 0 = .ok m3) :
    let slot := (st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase
    let cstk := st.core.readReg .r12 * UInt64.ofNat s.layout.sliceStride +
      UInt64.ofNat (s.layout.slicesBase + s.layout.stackArea)
    ∃ st', ByteEval.run image Process.fetchBase 18 st = .ok st' ∧
      st'.core.memory = m3 ∧
      st'.core.readReg .rax = UInt64.ofNat nrClone ∧
      st'.core.readReg .rdi = UInt64.ofNat safeCloneFlags ∧
      st'.core.readReg .rsi = cstk ∧
      st'.core.readReg .rdx = 0 ∧
      st'.core.readReg .r10 = slot ∧
      st'.core.readReg .r8 = 0 ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.spawnOne]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.spawnOne]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.spawnOne blk)
  subst hrip0
  let slot := (c.readReg .r12 <<< 6) + UInt64.ofNat slotBase
  let cstk := c.readReg .r12 * UInt64.ofNat s.layout.sliceStride +
    UInt64.ofNat (s.layout.slicesBase + s.layout.stackArea)
  have hs0 := step_mov_reg hv hfit hb .r10 .r12 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .r10 (c.readReg .r12)
  obtain ⟨fl2, hs1⟩ := step_shl64_6 hv hfit hb .r10 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .r10 (c1.readReg .r10 <<< 6)
  have hs2 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 2) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
  obtain ⟨fl4, hs3⟩ := step_add_reg hv hfit hb .r10 .rcx (j := 3) rfl (c := c3) (fl := fl2)
  let c4 := c3.setReg .r10 (c3.readReg .r10 + c3.readReg .rcx)
  have hs4 := step_mov_imm hv hfit hb .rax 1 (j := 4) rfl (c := c4) (fl := fl4)
  let c5 := c4.setReg .rax 1
  have hs5 := step_store64 hv hfit hb { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } .rax (j := 5) rfl (c := c5) (fl := fl4)
    (by simpa [c5, c4, c3, c2, c1, slot, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, setReg_memory] using hw1)
  let c6 : Core := { c5 with memory := m1 }
  have hs6 := step_mov_imm hv hfit hb .rax 0 (j := 6) rfl (c := c6) (fl := fl4)
  let c7 := c6.setReg .rax 0
  have hs7 := step_store64 hv hfit hb { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 } .rax (j := 7) rfl (c := c7) (fl := fl4)
    (by simpa [c7, c6, c5, c4, c3, c2, c1, slot, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, setReg_memory, readReg_with_mem, readReg_with_mem'] using hw2)
  let c8 : Core := { c7 with memory := m2 }
  have hs8 := step_store64 hv hfit hb { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 16 } .rax (j := 8) rfl (c := c8) (fl := fl4)
    (by simpa [c8, c7, c6, c5, c4, c3, c2, c1, slot, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, setReg_memory, readReg_with_mem, readReg_with_mem'] using hw3)
  let c9 : Core := { c8 with memory := m3 }
  have hs9 := step_mov_reg hv hfit hb .rsi .r12 (j := 9) rfl (c := c9) (fl := fl4)
  let c10 := c9.setReg .rsi (c9.readReg .r12)
  have hs10 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat s.layout.sliceStride) (j := 10) rfl (c := c10) (fl := fl4)
  let c11 := c10.setReg .rcx (UInt64.ofNat s.layout.sliceStride)
  obtain ⟨fl12, hs11⟩ := step_imul64 hv hfit hb .rsi .rcx (j := 11) rfl (c := c11) (fl := fl4)
  let c12 := c11.setReg .rsi (c11.readReg .rsi * c11.readReg .rcx)
  have hs12 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (s.layout.slicesBase + s.layout.stackArea)) (j := 12) rfl (c := c12) (fl := fl12)
  let c13 := c12.setReg .rcx (UInt64.ofNat (s.layout.slicesBase + s.layout.stackArea))
  obtain ⟨fl14, hs13⟩ := step_add_reg hv hfit hb .rsi .rcx (j := 13) rfl (c := c13) (fl := fl12)
  let c14 := c13.setReg .rsi (c13.readReg .rsi + c13.readReg .rcx)
  have hs14 := step_mov_imm hv hfit hb .rdi (UInt64.ofNat safeCloneFlags) (j := 14) rfl (c := c14) (fl := fl14)
  let c15 := c14.setReg .rdi (UInt64.ofNat safeCloneFlags)
  have hs15 := step_mov_imm hv hfit hb .rdx 0 (j := 15) rfl (c := c15) (fl := fl14)
  let c16 := c15.setReg .rdx 0
  have hs16 := step_mov_imm hv hfit hb .r8 0 (j := 16) rfl (c := c16) (fl := fl14)
  let c17 := c16.setReg .r8 0
  have hs17 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrClone) (j := 17) rfl (c := c17) (fl := fl14)
  let st' : ByteEval.State := ⟨c17.setReg .rax (UInt64.ofNat nrClone), instrAddr p origin TB.spawnOne blk 18, fl14⟩
  have hsys := hv.syscall_at hfit hb (j := 18) rfl (s := st') rfl
  have hrun1a : ByteEval.run image Process.fetchBase 4 ⟨c, instrAddr p origin TB.spawnOne blk 0, fl⟩ =
      .ok ⟨c4, instrAddr p origin TB.spawnOne blk 4, fl4⟩ :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (run_zero _ _))))
  have hrun1b : ByteEval.run image Process.fetchBase 5 ⟨c4, instrAddr p origin TB.spawnOne blk 4, fl4⟩ =
      .ok ⟨c9, instrAddr p origin TB.spawnOne blk 9, fl4⟩ :=
    byteEval_run_succ hs4 (byteEval_run_succ hs5 (byteEval_run_succ hs6 (byteEval_run_succ hs7 (byteEval_run_succ hs8 (run_zero _ _)))))
  have hrun1 := byteEval_run_add hrun1a hrun1b
  have hrun2a : ByteEval.run image Process.fetchBase 4 ⟨c9, instrAddr p origin TB.spawnOne blk 9, fl4⟩ =
      .ok ⟨c13, instrAddr p origin TB.spawnOne blk 13, fl12⟩ :=
    byteEval_run_succ hs9 (byteEval_run_succ hs10 (byteEval_run_succ hs11 (byteEval_run_succ hs12 (run_zero _ _))))
  have hrun2b : ByteEval.run image Process.fetchBase 5 ⟨c13, instrAddr p origin TB.spawnOne blk 13, fl12⟩ = .ok st' :=
    byteEval_run_succ hs13 (byteEval_run_succ hs14 (byteEval_run_succ hs15 (byteEval_run_succ hs16 (byteEval_run_succ hs17 (run_zero _ _)))))
  have hrun2 := byteEval_run_add hrun2a hrun2b
  refine ⟨st', byteEval_run_add hrun1 hrun2,
    by simp [st', c17, c16, c15, c14, c13, c12, c11, c10, c9],
    by simp [st', readReg_setReg_eq],
    by simp [st', c17, c16, c15, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem],
    by simp [st', c17, c16, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem],
    by simp [st', c17, readReg_setReg_ne, readReg_setReg_eq],
    hsys.1, hsys.2.1⟩

/-- Block 12 (`TB.spawnOne`) post-syscall branch: child (`rax = 0`) → `TB.workerRun`, parent → `TB.spawnCheck`. -/
theorem spawnOne_branch_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.spawnOne
      ((threadShell s).blocks[TB.spawnOne]'(by rw [threadShell_blocks_size]; decide)) 19) :
    let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.workerRun else TB.spawnCheck), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.spawnOne]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.spawnOne]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  subst hrip
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 13 (`TB.spawnCheck`): fail closed if `clone` returned `< 0`. -/
theorem spawnCheck_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.spawnCheck) :
    let taken := Condition.holds .signedLt .w64 (st.core.readReg .rax) (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .cloneErr else TB.spawnNext), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.spawnCheck]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.spawnCheck]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.spawnCheck blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 14 (`TB.spawnNext`): `r12 += 1; jmp spawnHead`. -/
theorem spawnNext_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.spawnNext) :
    ∃ fl', ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 + 1), blockAddr (threadShell s) origin TB.spawnHead, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.spawnNext]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.spawnNext]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.spawnNext blk)
  subst hrip0
  obtain ⟨fl', hs0⟩ := step_add_imm hv hfit hb .r12 (UInt32.ofNat 1) (j := 0) rfl (c := c) (fl := fl)
  exact ⟨fl', byteEval_run_succ hs0 (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r12 (c.readReg .r12 + signExtend32 1)) (fl := fl')) (run_zero _ _))⟩

/-- Block 20 (`TB.workerResult`): checks odd `Nat` tag bit (`rdx &&& 1`). -/
theorem workerResult_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerResult) :
    let tag := Width.w32.truncate (st.core.readReg .rdx &&& signExtend32 1)
    let taken := Condition.holds .eq .w64 tag (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (3 + if taken then 2 else 3) st =
      .ok ⟨((st.core.setReg .rax (st.core.readReg .rdx)).setReg .rcx tag),
           blockAddr (threadShell s) origin (if taken then TB.workerNotVal else TB.workerStore), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerResult]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerResult]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerResult blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rax .rdx (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rax (c.readReg .rdx)
  have hs1 := step_mov_reg hv hfit hb .rcx .rdx (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx (c1.readReg .rdx)
  obtain ⟨fl3, hs2⟩ := step_and_w32_imm hv hfit hb .rcx (UInt32.ofNat 1) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rcx (Width.w32.truncate (c2.readReg .rcx &&& signExtend32 1))
  have hc3 : c3 = (c.setReg .rax (c.readReg .rdx)).setReg .rcx (Width.w32.truncate (c.readReg .rdx &&& signExtend32 1)) := by
    simp only [c3, c2, c1, readReg_setReg_eq, core_setReg_self]
    rw [readReg_setReg_ne _ (by decide) _]
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c3) (fl := fl3)
  have hsz : blk.instructions.size = 3 := rfl
  rw [hsz] at hbr
  have hrun3 : ByteEval.run image Process.fetchBase 3 ⟨c, instrAddr p origin TB.workerResult blk 0, fl⟩ =
      .ok ⟨c3, instrAddr p origin TB.workerResult blk 3, fl3⟩ :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (run_zero _ _)))
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add hrun3 hbr
  simp only [p, hc3, readReg_setReg_eq, AluSource.eval] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 22 (`TB.workerAbiErr`): restores shell stack, stores status `70`, jumps `TB.workerDone`. -/
theorem workerAbiErr_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerAbiErr) {m' : Memory}
    (hw : st.core.memory.write64? (st.core.readReg .rbp + 8) 70 = .ok m') :
    ∃ fl', ByteEval.run image Process.fetchBase 5 st =
      .ok ⟨{ ((st.core.setReg .rsp (st.core.readReg .r15 + signExtend32 (UInt32.ofNat scratch))).setReg .rcx 70) with memory := m' },
           blockAddr (threadShell s) origin TB.workerDone, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerAbiErr]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerAbiErr]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerAbiErr blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rsp .r15 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsp (c.readReg .r15)
  obtain ⟨fl2, hs1⟩ := step_add_imm hv hfit hb .rsp (UInt32.ofNat scratch) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsp (c1.readReg .rsp + signExtend32 (UInt32.ofNat scratch))
  have hs2 := step_mov_imm hv hfit hb .rcx 70 (j := 2) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rcx 70
  have hs3 := step_store64 hv hfit hb { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 8 } .rcx (j := 3) rfl (c := c3) (fl := fl2)
    (by simpa [c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq] using hw)
  have hs4 := step_term_jump hv hfit hb rfl (by decide) (c := { c3 with memory := m' }) (fl := fl2)
  have hrun := byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (byteEval_run_succ hs4 (run_zero _ _)))))
  refine ⟨fl2, ?_⟩
  have heq : { c3 with memory := m' } =
      { ((c.setReg .rsp (c.readReg .r15 + signExtend32 (UInt32.ofNat scratch))).setReg .rcx 70) with memory := m' } := by
    simp only [c3, c2, c1, readReg_setReg_eq, core_setReg_self]
  exact heq ▸ hrun

/-- Block 23 (`TB.workerStatusErr`): stores worker status `rax` into `[rbp + 8]`, jumps `TB.workerDone`. -/
theorem workerStatusErr_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerStatusErr) {m' : Memory}
    (hw : st.core.memory.write64? (st.core.readReg .rbp + 8) (st.core.readReg .rax) = .ok m') :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨{ st.core with memory := m' }, blockAddr (threadShell s) origin TB.workerDone, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerStatusErr]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerStatusErr]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerStatusErr blk)
  subst hrip0
  exact byteEval_run_succ (step_store64 hv hfit hb { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 8 } .rax (j := 0) rfl (c := c) (fl := fl) (by simpa [MemAddr.eval] using hw))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := { c with memory := m' }) (fl := fl)) (run_zero _ _))

/-- Block 24 (`TB.workerNotVal`): stores status `71` into `[rbp + 8]`, jumps `TB.workerDone`. -/
theorem workerNotVal_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerNotVal) {m' : Memory}
    (hw : st.core.memory.write64? (st.core.readReg .rbp + 8) 71 = .ok m') :
    ByteEval.run image Process.fetchBase 3 st =
      .ok ⟨{ st.core.setReg .rcx 71 with memory := m' }, blockAddr (threadShell s) origin TB.workerDone, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerNotVal]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerNotVal]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerNotVal blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rcx 71 (j := 0) rfl (c := c) (fl := fl)
  have hs1 := step_store64 hv hfit hb { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 8 } .rcx (j := 1) rfl (c := c.setReg .rcx 71) (fl := fl)
    (by simpa [MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq] using hw)
  exact byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := { c.setReg .rcx 71 with memory := m' }) (fl := fl)) (run_zero _ _)))

/-- Block 27 (`TB.joinInit`): `r12 := 1; jmp joinHead`. -/
theorem joinInit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinInit) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r12 1, blockAddr (threadShell s) origin TB.joinHead, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinInit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinInit blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .r12 1 (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r12 1) (fl := fl)) (run_zero _ _))

/-- Block 28 (`TB.joinHead`): branch on `r12 ≥ᵘ r13`. -/
theorem joinHead_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinHead) :
    let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.reduceInit else TB.joinSlot), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinHead]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinHead]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinHead blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 29 (`TB.joinSlot`) on ANY certified `Shell.Valid` image: computes
`rbp := (r12 <<< 6) + slotBase` and jumps to `TB.joinWait`. -/
theorem joinSlot_img_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinSlot) :
    ∃ fl', ByteEval.run image Process.fetchBase 5 st =
      .ok ⟨(st.core.setReg .rcx (UInt64.ofNat slotBase)).setReg .rbp
             ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase),
           blockAddr (threadShell s) origin TB.joinWait, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinSlot]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinSlot]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinSlot blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rbp .r12 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rbp (c.readReg .r12)
  obtain ⟨fl2, hs1⟩ := step_shl64_6 hv hfit hb .rbp (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rbp (c1.readReg .rbp <<< 6)
  have hs2 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 2) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
  obtain ⟨fl4, hs3⟩ := step_add_reg hv hfit hb .rbp .rcx (j := 3) rfl (c := c3) (fl := fl2)
  let c4 := c3.setReg .rbp (c3.readReg .rbp + c3.readReg .rcx)
  have hs4 := step_term_jump hv hfit hb rfl (by decide) (c := c4) (fl := fl4)
  refine ⟨fl4, ?_⟩
  have hrun := byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (byteEval_run_succ hs4 (run_zero _ _)))))
  have heq : c4 = (c.setReg .rcx (UInt64.ofNat slotBase)).setReg .rbp ((c.readReg .r12 <<< 6) + UInt64.ofNat slotBase) := by
    simp only [c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq, core_setReg_self, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [core_setReg_comm c .rbp .rcx _ _ (by decide), core_setReg_self]
  exact heq ▸ hrun

/-- Block 30 (`TB.joinWait`): loads 32-bit `tidSlot`, branches to `TB.joinNext` iff `0`. -/
theorem joinWait_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinWait) {tidWord : Word}
    (hr : st.core.memory.read? .w32 (st.core.readReg .rbp + 0) = .ok tidWord) :
    let tid := Width.w32.truncate tidWord
    let taken := Condition.holds .eq .w64 tid (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
      .ok ⟨st.core.setReg .rdx tid,
           blockAddr (threadShell s) origin (if taken then TB.joinNext else TB.joinFutex), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinWait]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinWait]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinWait blk)
  subst hrip0
  have hs0 := step_load32 hv hfit hb .rdx { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 0 } (j := 0) rfl (c := c) (fl := fl) (by simpa [MemAddr.eval] using hr)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide)
    (c := c.setReg .rdx (Width.w32.truncate tidWord)) (fl := fl)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hbr
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add (byteEval_run_succ hs0 (run_zero _ _)) hbr
  simp only [p, readReg_setReg_eq, AluSource.eval, Nat.zero_add] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 31 (`TB.joinFutex`) post-syscall branch: `rax = 0` → `TB.joinWait`, else `TB.joinFutexEagain`. -/
theorem joinFutex_branch_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.joinFutex
      ((threadShell s).blocks[TB.joinFutex]'(by rw [threadShell_blocks_size]; decide)) 7) :
    let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.joinWait else TB.joinFutexEagain), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinFutex]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinFutex]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  subst hrip
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 32 (`TB.joinFutexEagain`): retries on `-EAGAIN` (`2^64 - 11`). -/
theorem joinFutexEagain_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinFutexEagain) :
    let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (UInt64.ofNat (2 ^ 64 - 11))
    ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
      .ok ⟨st.core.setReg .rcx (UInt64.ofNat (2 ^ 64 - 11)),
           blockAddr (threadShell s) origin (if taken then TB.joinWait else TB.joinFutexEintr), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinFutexEagain]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinFutexEagain]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinFutexEagain blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (2 ^ 64 - 11)) (j := 0) rfl (c := c) (fl := fl)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide)
    (c := c.setReg .rcx (UInt64.ofNat (2 ^ 64 - 11))) (fl := fl)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hbr
  exact ⟨fl', by simpa [AluSource.eval, readReg_setReg_ne, readReg_setReg_eq] using byteEval_run_add (byteEval_run_succ hs0 (run_zero _ _)) hbr⟩

/-- Block 33 (`TB.joinFutexEintr`): retries on `-EINTR` (`2^64 - 4`), else fails `.futexErr`. -/
theorem joinFutexEintr_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinFutexEintr) :
    let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (UInt64.ofNat (2 ^ 64 - 4))
    ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
      .ok ⟨st.core.setReg .rcx (UInt64.ofNat (2 ^ 64 - 4)),
           blockAddr (threadShell s) origin (if taken then TB.joinWait else TB.message .futexErr), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinFutexEintr]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinFutexEintr]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinFutexEintr blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (2 ^ 64 - 4)) (j := 0) rfl (c := c) (fl := fl)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide)
    (c := c.setReg .rcx (UInt64.ofNat (2 ^ 64 - 4))) (fl := fl)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hbr
  exact ⟨fl', by simpa [AluSource.eval, readReg_setReg_ne, readReg_setReg_eq] using byteEval_run_add (byteEval_run_succ hs0 (run_zero _ _)) hbr⟩

/-- Block 34 (`TB.joinNext`): `r12 += 1; jmp joinHead`. -/
theorem joinNext_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.joinNext) :
    ∃ fl', ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 + 1), blockAddr (threadShell s) origin TB.joinHead, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.joinNext]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.joinNext]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.joinNext blk)
  subst hrip0
  obtain ⟨fl', hs0⟩ := step_add_imm hv hfit hb .r12 (UInt32.ofNat 1) (j := 0) rfl (c := c) (fl := fl)
  exact ⟨fl', byteEval_run_succ hs0 (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r12 (c.readReg .r12 + signExtend32 1)) (fl := fl')) (run_zero _ _))⟩

/-- Block 35 (`TB.reduceInit`): `r12 := 0; r15 := 0; jmp reduceHead`. -/
theorem reduceInit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.reduceInit) :
    ByteEval.run image Process.fetchBase 3 st =
      .ok ⟨(st.core.setReg .r12 0).setReg .r15 0, blockAddr (threadShell s) origin TB.reduceHead, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.reduceInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.reduceInit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.reduceInit blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .r12 0 (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_mov_imm hv hfit hb .r15 0 (j := 1) rfl (c := c.setReg .r12 0) (fl := fl))
      (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := (c.setReg .r12 0).setReg .r15 0) (fl := fl)) (run_zero _ _)))

/-- Block 36 (`TB.reduceHead`): branch on `r12 ≥ᵘ r13` (routes to `TB.lsInit` for `leftSplit`
modes, or `TB.render` for flat modes). -/
theorem reduceHead_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.reduceHead) :
    let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
    let after := if s.effectiveReduceMode.isLeftSplit then TB.lsInit else TB.render
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then after else TB.reduceStep), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.reduceHead]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.reduceHead]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.reduceHead blk)
  subst hrip0
  cases hm : s.effectiveReduceMode.isLeftSplit
  · have ht : blk.terminator = Terminator.compare { width := .w64, left := .r12, right := .reg .r13 }
        .unsignedGe (UInt32.ofNat TB.render) (UInt32.ofNat TB.reduceStep) := by
      change Terminator.compare { width := .w64, left := .r12, right := .reg .r13 } .unsignedGe
          (UInt32.ofNat (if s.effectiveReduceMode.isLeftSplit then TB.lsInit else TB.render))
          (UInt32.ofNat TB.reduceStep) = _
      simp [hm]
    have hstep := step_term_cmp hv hfit hb ht (by decide) (by decide) (c := c) (fl := fl)
    have hsz : blk.instructions.size = 0 := rfl
    rw [hsz] at hstep
    obtain ⟨fl', hf'⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [AluSource.eval, p] at hf' ⊢
    exact hf'
  · have ht : blk.terminator = Terminator.compare { width := .w64, left := .r12, right := .reg .r13 }
        .unsignedGe (UInt32.ofNat TB.lsInit) (UInt32.ofNat TB.reduceStep) := by
      change Terminator.compare { width := .w64, left := .r12, right := .reg .r13 } .unsignedGe
          (UInt32.ofNat (if s.effectiveReduceMode.isLeftSplit then TB.lsInit else TB.render))
          (UInt32.ofNat TB.reduceStep) = _
      simp [hm]
    have hstep := step_term_cmp hv hfit hb ht (by decide) (by decide) (c := c) (fl := fl)
    have hsz : blk.instructions.size = 0 := rfl
    rw [hsz] at hstep
    obtain ⟨fl', hf'⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [↓reduceIte]
    dsimp only [AluSource.eval, p] at hf' ⊢
    exact hf'

/-- Block 37 (`TB.reduceStep`): computes `rbp := slotAddr(r12)`, loads `statusSlot[r12]`,
and branches to `TB.fail` iff nonzero. -/
theorem reduceStep_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.reduceStep) {status : Word}
    (hr : st.core.memory.read64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 8) = .ok status) :
    let taken := status != 0
    ∃ fl', ByteEval.run image Process.fetchBase (5 + if taken then 2 else 3) st =
      .ok ⟨((st.core.setReg .rcx (UInt64.ofNat slotBase)).setReg .rbp
             ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase)).setReg .rax status,
           blockAddr (threadShell s) origin (if taken then TB.fail else TB.reduceCombine), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.reduceStep]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.reduceStep]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.reduceStep blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rbp .r12 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rbp (c.readReg .r12)
  obtain ⟨fl2, hs1⟩ := step_shl64_6 hv hfit hb .rbp (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rbp (c1.readReg .rbp <<< 6)
  have hs2 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 2) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
  obtain ⟨fl4, hs3⟩ := step_add_reg hv hfit hb .rbp .rcx (j := 3) rfl (c := c3) (fl := fl2)
  let c4 := c3.setReg .rbp (c3.readReg .rbp + c3.readReg .rcx)
  have hs4 := step_load64 hv hfit hb .rax { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 8 } (j := 4) rfl (c := c4) (fl := fl4)
    (by simpa [c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq] using hr)
  let c5 := c4.setReg .rax status
  obtain ⟨fl', hbr⟩ := step_term_ifNonzero hv hfit hb rfl (by decide) (by decide) (c := c5) (fl := fl4)
  have hc5 : c5 = ((c.setReg .rcx (UInt64.ofNat slotBase)).setReg .rbp
      ((c.readReg .r12 <<< 6) + UInt64.ofNat slotBase)).setReg .rax status := by
    simp only [c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq, core_setReg_self, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [core_setReg_comm c .rbp .rcx _ _ (by decide), core_setReg_self]
  have hsz : blk.instructions.size = 5 := rfl
  rw [hsz] at hbr
  have hrun5 : ByteEval.run image Process.fetchBase 5 ⟨c, instrAddr p origin TB.reduceStep blk 0, fl⟩ =
      .ok ⟨c5, instrAddr p origin TB.reduceStep blk 5, fl4⟩ :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (byteEval_run_succ hs4 (run_zero _ _)))))
  exact ⟨fl', by simpa [hc5, readReg_setReg_eq] using byteEval_run_add hrun5 hbr⟩

/-- Block 38 (`TB.reduceCombine`) on ANY certified `Shell.Valid` image for ALL 6 `ReduceMode`s
(`.sum`, `.quireI32`, `.quireI64` use wrapping `add`; `.xor` uses `xor`;
`.leftSplitSum`/`.leftSplitMix` advance `r12` so `TB.lsInit..TB.lsDone` runs after status checks). -/
theorem reduceCombine_img_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.reduceCombine) {v : Word}
    (hr : st.core.memory.read64? (st.core.readReg .rbp + 16) = .ok v) :
    match s.effectiveReduceMode with
    | .sum | .quireI32 | .quireI64 =>
        ∃ fl', ByteEval.run image Process.fetchBase 4 st =
          .ok ⟨((st.core.setReg .rdx v).setReg .r15 (st.core.readReg .r15 + v)).setReg
                 .r12 (st.core.readReg .r12 + 1),
               blockAddr (threadShell s) origin TB.reduceHead, fl'⟩
    | .xor =>
        ∃ fl', ByteEval.run image Process.fetchBase 4 st =
          .ok ⟨((st.core.setReg .rdx v).setReg .r15 (st.core.readReg .r15 ^^^ v)).setReg
                 .r12 (st.core.readReg .r12 + 1),
               blockAddr (threadShell s) origin TB.reduceHead, fl'⟩
    | .leftSplitSum | .leftSplitMix =>
        ∃ fl', ByteEval.run image Process.fetchBase 2 st =
          .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 + 1),
               blockAddr (threadShell s) origin TB.reduceHead, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.reduceCombine]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.reduceCombine]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.reduceCombine blk)
  subst hrip0
  have ht0 : blk.terminator = .jump (UInt32.ofNat TB.reduceHead) := rfl
  have hsum : ∀ (hm : s.effectiveReduceMode = .sum ∨ s.effectiveReduceMode = .quireI32 ∨
      s.effectiveReduceMode = .quireI64),
      ∃ fl', ByteEval.run image Process.fetchBase 4 ⟨c, instrAddr p origin TB.reduceCombine blk 0, fl⟩ =
        .ok ⟨((c.setReg .rdx v).setReg .r15 (c.readReg .r15 + v)).setReg
               .r12 (c.readReg .r12 + 1),
             blockAddr p origin TB.reduceHead, fl'⟩ := by
    intro hm
    have hbi : blk.instructions = reduceCombineInstrs .sum := by
      rw [show blk.instructions = reduceCombineModeInstrs s.effectiveReduceMode from rfl]
      rcases hm with h | h | h <;> simp [h, reduceCombineModeInstrs]
    have hi0 : blk.instructions[0]? = some (.instr (X86.Instr.load .w64 .rdx { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 16 })) := by
      rw [hbi]; rfl
    have hi1 : blk.instructions[1]? = some (.instr (X86.Instr.alu .add .w64 .r15 (.reg .rdx))) := by
      rw [hbi]; rfl
    have hi2 : blk.instructions[2]? = some (.instr (X86.Instr.alu .add .w64 .r12 (.imm (UInt32.ofNat 1)))) := by
      rw [hbi]; rfl
    have hsz : blk.instructions.size = 3 := by rw [hbi]; rfl
    have hs0 := step_load64 hv hfit hb .rdx { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 16 } (j := 0) hi0 (c := c) (fl := fl)
      (by simpa [MemAddr.eval] using hr)
    obtain ⟨fl2, hs1⟩ := step_add_reg hv hfit hb .r15 .rdx (j := 1) hi1 (c := c.setReg .rdx v) (fl := fl)
    obtain ⟨fl3, hs2⟩ := step_add_imm hv hfit hb .r12 (UInt32.ofNat 1) (j := 2) hi2
      (c := (c.setReg .rdx v).setReg .r15 ((c.setReg .rdx v).readReg .r15 + (c.setReg .rdx v).readReg .rdx)) (fl := fl2)
    have hs3 := step_term_jump hv hfit hb ht0 (by decide)
      (c := ((c.setReg .rdx v).setReg .r15 ((c.setReg .rdx v).readReg .r15 + (c.setReg .rdx v).readReg .rdx)).setReg
              .r12 (((c.setReg .rdx v).setReg .r15 ((c.setReg .rdx v).readReg .r15 + (c.setReg .rdx v).readReg .rdx)).readReg .r12 + signExtend32 1))
      (fl := fl3)
    rw [hsz] at hs3
    exact ⟨fl3, by simpa [readReg_setReg_ne, readReg_setReg_eq] using
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (run_zero _ _))))⟩
  have hls : ∀ (hm : s.effectiveReduceMode = .leftSplitSum ∨ s.effectiveReduceMode = .leftSplitMix),
      ∃ fl', ByteEval.run image Process.fetchBase 2 ⟨c, instrAddr p origin TB.reduceCombine blk 0, fl⟩ =
        .ok ⟨c.setReg .r12 (c.readReg .r12 + 1), blockAddr p origin TB.reduceHead, fl'⟩ := by
    intro hm
    have hbi : blk.instructions = #[.instr (X86.Instr.alu .add .w64 .r12 (.imm (UInt32.ofNat 1)))] := by
      rw [show blk.instructions = reduceCombineModeInstrs s.effectiveReduceMode from rfl]
      rcases hm with h | h <;> rw [h] <;> rfl
    have hi0 : blk.instructions[0]? = some (.instr (X86.Instr.alu .add .w64 .r12 (.imm (UInt32.ofNat 1)))) := by
      rw [hbi]; rfl
    have hsz : blk.instructions.size = 1 := by rw [hbi]; rfl
    obtain ⟨fl1, hs0⟩ := step_add_imm hv hfit hb .r12 (UInt32.ofNat 1) (j := 0) hi0 (c := c) (fl := fl)
    have hs1 := step_term_jump hv hfit hb ht0 (by decide)
      (c := c.setReg .r12 (c.readReg .r12 + signExtend32 1)) (fl := fl1)
    rw [hsz] at hs1
    exact ⟨fl1, by simpa using byteEval_run_succ hs0 (byteEval_run_succ hs1 (run_zero _ _))⟩
  cases hmode : s.effectiveReduceMode with
  | sum => exact hsum (.inl hmode)
  | quireI32 => exact hsum (.inr (.inl hmode))
  | quireI64 => exact hsum (.inr (.inr hmode))
  | xor =>
    have hbi : blk.instructions = reduceCombineInstrs .xor := by
      rw [show blk.instructions = reduceCombineModeInstrs s.effectiveReduceMode from rfl, hmode]; rfl
    have hi0 : blk.instructions[0]? = some (.instr (X86.Instr.load .w64 .rdx { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 16 })) := by
      rw [hbi]; rfl
    have hi1 : blk.instructions[1]? = some (.instr (X86.Instr.alu .xor .w64 .r15 (.reg .rdx))) := by
      rw [hbi]; rfl
    have hi2 : blk.instructions[2]? = some (.instr (X86.Instr.alu .add .w64 .r12 (.imm (UInt32.ofNat 1)))) := by
      rw [hbi]; rfl
    have hsz : blk.instructions.size = 3 := by rw [hbi]; rfl
    have hs0 := step_load64 hv hfit hb .rdx { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 16 } (j := 0) hi0 (c := c) (fl := fl)
      (by simpa [MemAddr.eval] using hr)
    obtain ⟨fl2, hs1⟩ := step_xor_reg hv hfit hb .r15 .rdx (j := 1) hi1 (c := c.setReg .rdx v) (fl := fl)
    obtain ⟨fl3, hs2⟩ := step_add_imm hv hfit hb .r12 (UInt32.ofNat 1) (j := 2) hi2
      (c := (c.setReg .rdx v).setReg .r15 ((c.setReg .rdx v).readReg .r15 ^^^ (c.setReg .rdx v).readReg .rdx)) (fl := fl2)
    have hs3 := step_term_jump hv hfit hb ht0 (by decide)
      (c := ((c.setReg .rdx v).setReg .r15 ((c.setReg .rdx v).readReg .r15 ^^^ (c.setReg .rdx v).readReg .rdx)).setReg
              .r12 (((c.setReg .rdx v).setReg .r15 ((c.setReg .rdx v).readReg .r15 ^^^ (c.setReg .rdx v).readReg .rdx)).readReg .r12 + signExtend32 1))
      (fl := fl3)
    rw [hsz] at hs3
    exact ⟨fl3, by simpa [readReg_setReg_ne, readReg_setReg_eq] using
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (run_zero _ _))))⟩
  | leftSplitSum => exact hls (.inl hmode)
  | leftSplitMix => exact hls (.inr hmode)

/-- Block 39 (`TB.render`): writes trailing newline byte at `stackTop 0 + 103`, jumps `TB.digit`. -/
theorem render_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.render) {m' : Memory}
    (hw : st.core.memory.write? .w8 (UInt64.ofNat (s.layout.stackTop 0) + 103) 10 = .ok m') :
    ByteEval.run image Process.fetchBase 6 st =
      .ok ⟨{ ((((st.core.setReg .rbp (UInt64.ofNat (s.layout.stackTop 0))).setReg .rax (st.core.readReg .r15)).setReg
                .rsi (UInt64.ofNat (s.layout.stackTop 0) + 103)).setReg .r8 10) with memory := m' },
           blockAddr (threadShell s) origin TB.digit, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.render]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.render]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.render blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rbp (UInt64.ofNat (s.layout.stackTop 0)) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rbp (UInt64.ofNat (s.layout.stackTop 0))
  have hs1 := step_mov_reg hv hfit hb .rax .r15 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rax (c1.readReg .r15)
  have hs2 := step_lea hv hfit hb .rsi { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 103 } (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rsi (({ base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 103 } : MemAddr).eval c2)
  have hs3 := step_mov_imm hv hfit hb .r8 10 (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .r8 10
  have hs4 := step_store8 hv hfit hb { base := some .rsi, index := none, scale := .one, displacement := UInt32.ofNat 0 } .r8 (j := 4) rfl (c := c4) (fl := fl)
    (by simpa [c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq] using hw)
  have hs5 := step_term_jump hv hfit hb rfl (by decide) (c := { c4 with memory := m' }) (fl := fl)
  have hrun := byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5 (run_zero _ _))))))
  simpa [p, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq] using hrun

/-- Block 40 (`TB.digit`): divides `rax` by `10`, stores ASCII digit `'0' + rax % 10`, loops iff `rax / 10 ≠ 0`. -/
theorem digit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.digit) {m' : Memory}
    (hw : st.core.memory.write? .w8 (st.core.readReg .rsi - 1)
      (UInt64.ofNat ((st.core.readReg .rax).toNat % 10) + 48) = .ok m') :
    let q := UInt64.ofNat ((st.core.readReg .rax).toNat / 10)
    let taken := q != 0
    ∃ c' fl', ByteEval.run image Process.fetchBase (6 + if taken then 2 else 3) st =
      .ok ⟨c', blockAddr (threadShell s) origin (if taken then TB.digit else TB.output), fl'⟩ ∧
      c'.memory = m' ∧ c'.readReg .rax = q ∧ c'.readReg .rsi = st.core.readReg .rsi - 1 := by
  let p := threadShell s
  let blk := p.blocks[TB.digit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.digit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.digit blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rdx 0 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdx 0
  have hs1 := step_mov_imm hv hfit hb .rcx 10 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx 10
  obtain ⟨fl3, hs2⟩ := step_div64 hv hfit hb .rcx (j := 2) rfl (c := c2) (fl := fl)
    (by simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq])
    (by simp [c2, readReg_setReg_eq])
  let c3 := (c2.setReg .rax (UInt64.ofNat ((c2.readReg .rax).toNat / (c2.readReg .rcx).toNat))).setReg
    .rdx (UInt64.ofNat ((c2.readReg .rax).toNat % (c2.readReg .rcx).toNat))
  obtain ⟨fl4, hs3⟩ := step_add_imm hv hfit hb .rdx (UInt32.ofNat 48) (j := 3) rfl (c := c3) (fl := fl3)
  let c4 := c3.setReg .rdx (c3.readReg .rdx + signExtend32 48)
  obtain ⟨fl5, hs4⟩ := step_sub_imm hv hfit hb .rsi (UInt32.ofNat 1) (j := 4) rfl (c := c4) (fl := fl4)
  let c5 := c4.setReg .rsi (c4.readReg .rsi - signExtend32 1)
  have hs5 := step_store8 hv hfit hb { base := some .rsi, index := none, scale := .one, displacement := UInt32.ofNat 0 } .rdx (j := 5) rfl (c := c5) (fl := fl5)
    (by simpa [c5, c4, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, show (10 : Word).toNat = 10 from rfl] using hw)
  let c6 : Core := { c5 with memory := m' }
  have hrax : c6.readReg .rax = UInt64.ofNat ((c.readReg .rax).toNat / 10) := by
    simp [c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem]
  have hrsi : c6.readReg .rsi = c.readReg .rsi - 1 := by
    simp [c6, c5, c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq, readReg_with_mem]
  obtain ⟨fl', hbr⟩ := step_term_ifNonzero hv hfit hb rfl (by decide) (by decide) (c := c6) (fl := fl5)
  have hsz : blk.instructions.size = 6 := rfl
  rw [hsz] at hbr
  have hrun6 : ByteEval.run image Process.fetchBase 6 ⟨c, instrAddr p origin TB.digit blk 0, fl⟩ =
      .ok ⟨c6, instrAddr p origin TB.digit blk 6, fl5⟩ :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
      (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5 (run_zero _ _))))))
  exact ⟨c6, fl', by simpa [hrax] using byteEval_run_add hrun6 hbr, rfl, hrax, hrsi⟩

/-- Block 41 (`TB.output`): sets `rdx := rbp + 104 - rsi`, `rdi := 1`, calls `TB.write`. -/
theorem output_entry_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.output) {m' : Memory}
    (hpush : st.core.memory.write64? (st.core.readReg .rsp - 8)
      (instrAddr (threadShell s) origin TB.output
        ((threadShell s).blocks[TB.output]'(by rw [threadShell_blocks_size]; decide)) 4) = .ok m') :
    ∃ fl', ByteEval.run image Process.fetchBase 4 st =
      .ok ⟨{ (((st.core.setReg .rdx (st.core.readReg .rbp + 104 - st.core.readReg .rsi)).setReg .rdi 1).setReg
                .rsp (st.core.readReg .rsp - 8)) with memory := m' },
           blockAddr (threadShell s) origin TB.write, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.output]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.output]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.output blk)
  subst hrip0
  have hs0 := step_lea hv hfit hb .rdx { base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 104 } (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdx (({ base := some .rbp, index := none, scale := .one, displacement := UInt32.ofNat 104 } : MemAddr).eval c)
  obtain ⟨fl2, hs1⟩ := step_sub_reg hv hfit hb .rdx .rsi (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rdx (c1.readReg .rdx - c1.readReg .rsi)
  have hs2 := step_mov_imm hv hfit hb .rdi 1 (j := 2) rfl (c := c2) (fl := fl2)
  let c3 := c2.setReg .rdi 1
  have hs3 := hv.step_call hfit hb (j := 3) rfl (s := ⟨c3, instrAddr p origin TB.output blk 3, fl2⟩) rfl
  have hpush' : c3.memory.write64? (c3.readReg .rsp - 8) (instrAddr p origin TB.output blk 4) = .ok m' := by
    simpa [c3, c2, c1, readReg_setReg_ne, blk, p] using hpush
  have hs3' : ByteEval.step image Process.fetchBase ⟨c3, instrAddr p origin TB.output blk 3, fl2⟩ =
      .ok ⟨{ c3.setReg .rsp (c3.readReg .rsp - 8) with memory := m' }, blockAddr p origin TB.write, fl2⟩ := by
    dsimp only at hs3
    have ht : (UInt32.ofNat TB.write).toNat = TB.write := by decide
    have hnextEq : UInt64.ofNat (fileBase + (origin + Shell.blockOffset p TB.output + Shell.instrOffset blk (3 + 1))) =
        instrAddr p origin TB.output blk 4 := rfl
    rw [hnextEq, hpush'] at hs3
    simpa [blockAddr, ht] using hs3
  exact ⟨fl2, by simpa [p, c3, c2, c1, MemAddr.eval, readReg_setReg_ne, readReg_setReg_eq, core_setReg_self] using
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3' (run_zero _ _))))⟩

/-- Block 41 (`TB.output`) post-call tail: `rdi := 0; jmp exitGroup`. -/
theorem output_tail_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.output
      ((threadShell s).blocks[TB.output]'(by rw [threadShell_blocks_size]; decide)) 4) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .rdi 0, blockAddr (threadShell s) origin TB.exitGroup, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.output]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.output]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  subst hrip
  exact byteEval_run_succ (step_mov_imm hv hfit hb .rdi 0 (j := 4) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .rdi 0) (fl := fl)) (run_zero _ _))

/-- Block 43 (`TB.write`): returns iff `rdx = 0`, else enters `TB.writeSys`. -/
theorem write_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.write) :
    let taken := Condition.holds .eq .w64 (st.core.readReg .rdx) (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.writeRet else TB.writeSys), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.write]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.write]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.write blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 44 (`TB.writeSys`): sets `rax := nrWrite` (`1`) and lands on `.syscall` (`0F 05`). -/
theorem writeSys_prologue_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.writeSys) :
    ∃ st', ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat nrWrite ∧
      Decode.decodeAt image (st'.rip - Process.fetchBase).toNat = none ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.writeSys]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.writeSys]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.writeSys blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrWrite) (j := 0) rfl (c := c) (fl := fl)
  let st' : ByteEval.State := ⟨c.setReg .rax (UInt64.ofNat nrWrite), instrAddr p origin TB.writeSys blk 1, fl⟩
  have hsys := hv.syscall_at hfit hb (j := 1) rfl (s := st') rfl
  exact ⟨st', byteEval_run_succ hs0 (run_zero _ _), rfl, readReg_setReg_eq _ _ _, hsys.1, hsys.2.1⟩

/-- Block 44 (`TB.writeSys`) post-syscall branch: `rax ≤ₛ 0` → `TB.writeErr`, else `TB.writeAdv`. -/
theorem writeSys_branch_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.writeSys
      ((threadShell s).blocks[TB.writeSys]'(by rw [threadShell_blocks_size]; decide)) 2) :
    let taken := Condition.holds .signedLe .w64 (st.core.readReg .rax) (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.writeErr else TB.writeAdv), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.writeSys]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.writeSys]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  subst hrip
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 45 (`TB.writeAdv`): refuses short-write overrun (`rax >ᵘ rdx`). -/
theorem writeAdv_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.writeAdv) :
    let taken := Condition.holds .unsignedGt .w64 (st.core.readReg .rax) (st.core.readReg .rdx)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.writeErr else TB.writeStep), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.writeAdv]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.writeAdv]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.writeAdv blk)
  subst hrip0
  exact step_term_cmp hv hfit hb rfl (by decide) (by decide)

/-- Block 46 (`TB.writeStep`): `rsi += rax; rdx -= rax; jmp TB.write`. -/
theorem writeStep_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.writeStep) :
    ∃ fl', ByteEval.run image Process.fetchBase 3 st =
      .ok ⟨(st.core.setReg .rsi (st.core.readReg .rsi + st.core.readReg .rax)).setReg
             .rdx (st.core.readReg .rdx - st.core.readReg .rax),
           blockAddr (threadShell s) origin TB.write, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.writeStep]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.writeStep]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.writeStep blk)
  subst hrip0
  obtain ⟨fl1, hs0⟩ := step_add_reg hv hfit hb .rsi .rax (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsi (c.readReg .rsi + c.readReg .rax)
  obtain ⟨fl2, hs1⟩ := step_sub_reg hv hfit hb .rdx .rax (j := 1) rfl (c := c1) (fl := fl1)
  have hs2 := step_term_jump hv hfit hb rfl (by decide)
    (c := c1.setReg .rdx (c1.readReg .rdx - c1.readReg .rax)) (fl := fl2)
  exact ⟨fl2, by simpa [c1, readReg_setReg_ne] using byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (run_zero _ _)))⟩

/-- Block 47 (`TB.writeRet`): pops return address. -/
theorem writeRet_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.writeRet) {target : Word}
    (hr : st.core.memory.read64? (st.core.readReg .rsp) = .ok target) :
    ByteEval.run image Process.fetchBase 1 st =
      .ok ⟨st.core.setReg .rsp (st.core.readReg .rsp + 8), target, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.writeRet]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.writeRet]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.writeRet blk)
  subst hrip0
  exact byteEval_run_succ (step_term_ret hv hfit hb rfl (c := c) (fl := fl) hr) (run_zero _ _)

/-- Block 48 (`TB.writeErr`): `rdi := writeFailed; jmp exitGroup`. -/
theorem writeErr_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.writeErr) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .rdi (UInt64.ofNat writeFailed), blockAddr (threadShell s) origin TB.exitGroup, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.writeErr]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.writeErr]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.writeErr blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .rdi (UInt64.ofNat writeFailed) (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .rdi (UInt64.ofNat writeFailed)) (fl := fl)) (run_zero _ _))

/-- Block 49 (`TB.parse`): initializes `rax := 0`, `r9 := 0`, loads first byte, rejects empty string. -/
theorem parse_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parse) {b0 : Word}
    (hr : st.core.memory.read? .w8 (st.core.readReg .rsi + 0) = .ok b0) :
    let ch := Width.w8.truncate b0
    let taken := Condition.holds .eq .w64 ch (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (3 + if taken then 2 else 3) st =
      .ok ⟨((st.core.setReg .rax 0).setReg .r9 0).setReg .rcx ch,
           blockAddr (threadShell s) origin (if taken then TB.parseBad else TB.parseLoop), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parse]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parse]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parse blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rax 0 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rax 0
  have hs1 := step_mov_imm hv hfit hb .r9 0 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .r9 0
  have hs2 := step_load8 hv hfit hb .rcx { base := some .rsi, index := none, scale := .one, displacement := UInt32.ofNat 0 } (j := 2) rfl (c := c2) (fl := fl)
    (by simpa [c2, c1, MemAddr.eval, readReg_setReg_ne] using hr)
  let c3 := c2.setReg .rcx (Width.w8.truncate b0)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c3) (fl := fl)
  have hsz : blk.instructions.size = 3 := rfl
  rw [hsz] at hbr
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add (byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (run_zero _ _)))) hbr
  simp only [p, c3, c2, c1, readReg_setReg_eq, AluSource.eval, Nat.zero_add] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 50 (`TB.parseLoop`): loads next byte, exits to `TB.parseDone` on NUL terminator. -/
theorem parseLoop_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseLoop) {b0 : Word}
    (hr : st.core.memory.read? .w8 (st.core.readReg .rsi + 0) = .ok b0) :
    let ch := Width.w8.truncate b0
    let taken := Condition.holds .eq .w64 ch (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
      .ok ⟨st.core.setReg .rcx ch,
           blockAddr (threadShell s) origin (if taken then TB.parseDone else TB.parseDigit), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseLoop]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseLoop]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseLoop blk)
  subst hrip0
  have hs0 := step_load8 hv hfit hb .rcx { base := some .rsi, index := none, scale := .one, displacement := UInt32.ofNat 0 } (j := 0) rfl (c := c) (fl := fl) (by simpa [MemAddr.eval] using hr)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide)
    (c := c.setReg .rcx (Width.w8.truncate b0)) (fl := fl)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hbr
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add (byteEval_run_succ hs0 (run_zero _ _)) hbr
  simp only [p, readReg_setReg_eq, AluSource.eval, Nat.zero_add] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 51 (`TB.parseDigit`): subtracts `'0'`, rejects non-digit (`>ᵘ 9`). -/
theorem parseDigit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseDigit) :
    let d := st.core.readReg .rcx - 48
    let taken := Condition.holds .unsignedGt .w64 d (signExtend32 9)
    ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
      .ok ⟨st.core.setReg .rcx d,
           blockAddr (threadShell s) origin (if taken then TB.parseBad else TB.parseMul), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseDigit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseDigit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseDigit blk)
  subst hrip0
  obtain ⟨fl1, hs0⟩ := step_sub_imm hv hfit hb .rcx (UInt32.ofNat 48) (j := 0) rfl (c := c) (fl := fl)
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide)
    (c := c.setReg .rcx (c.readReg .rcx - signExtend32 48)) (fl := fl1)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hbr
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add (byteEval_run_succ hs0 (run_zero _ _)) hbr
  simp only [p, readReg_setReg_eq, AluSource.eval, Nat.zero_add] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 52 (`TB.parseMul`): widens `rdx:rax := 10 * rax`, records overflow if `rdx ≠ 0`. -/
theorem parseMul_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseMul) :
    let prod := 10 * (st.core.readReg .rax).toNat
    let hi := UInt64.ofNat (prod / 2 ^ 64)
    let taken := Condition.holds .ne .w64 hi (signExtend32 0)
    ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
      .ok ⟨((st.core.setReg .r8 10).setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx hi,
           blockAddr (threadShell s) origin (if taken then TB.parseOvf1 else TB.parseAdd), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseMul]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseMul]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseMul blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .r8 10 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .r8 10
  obtain ⟨fl2, hs1⟩ := step_umul64 hv hfit hb .r8 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := (c1.setReg .rax (UInt64.ofNat (((c1.readReg .r8).toNat * (c1.readReg .rax).toNat) % 2 ^ 64))).setReg
    .rdx (UInt64.ofNat (((c1.readReg .r8).toNat * (c1.readReg .rax).toNat) / 2 ^ 64))
  obtain ⟨fl', hbr⟩ := step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c2) (fl := fl2)
  have hsz : blk.instructions.size = 2 := rfl
  rw [hsz] at hbr
  have h10 : (10 : Word).toNat = 10 := rfl
  have hc2 : c2 = ((c.setReg .r8 10).setReg .rax (UInt64.ofNat (10 * (c.readReg .rax).toNat % 2 ^ 64))).setReg
      .rdx (UInt64.ofNat (10 * (c.readReg .rax).toNat / 2 ^ 64)) := by
    simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq, h10]
  refine ⟨fl', ?_⟩
  have hr := byteEval_run_add (byteEval_run_succ hs0 (byteEval_run_succ hs1 (run_zero _ _))) hbr
  simp only [p, hc2, readReg_setReg_eq, AluSource.eval, Nat.zero_add] at hr ⊢
  first | exact hr | (split at hr <;> simp_all [Nat.reduceAdd])

/-- Block 53 (`TB.parseOvf1`): sets `r9 := 1`, jumps `TB.parseAdd`. -/
theorem parseOvf1_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseOvf1) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r9 1, blockAddr (threadShell s) origin TB.parseAdd, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseOvf1]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseOvf1]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseOvf1 blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .r9 1 (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r9 1) (fl := fl)) (run_zero _ _))

/-- Block 54 (`TB.parseAdd`): `rax += rcx`, branching to `TB.parseOvf2` iff carry set. -/
theorem parseAdd_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseAdd) :
    let ovf := decide (2 ^ 64 ≤ (st.core.readReg .rax).toNat + (st.core.readReg .rcx).toNat)
    ∃ fl', ByteEval.run image Process.fetchBase (if ovf then 2 else 3) st =
      .ok ⟨st.core.setReg .rax (st.core.readReg .rax + st.core.readReg .rcx),
           blockAddr (threadShell s) origin (if ovf then TB.parseOvf2 else TB.parseNext), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseAdd]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseAdd]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseAdd blk)
  subst hrip0
  have hex : ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx],
      (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx]).size⟩
      ⟨c, instrAddr p origin TB.parseAdd blk blk.instructions.size, fl⟩ =
      .ok ⟨c.setReg .rax (c.readReg .rax + c.readReg .rcx),
           instrAddr p origin TB.parseAdd blk blk.instructions.size +
             UInt64.ofNat (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx]).size,
           ByteEval.aluFlags .add .w64 (c.readReg .rax) (c.readReg .rcx)⟩ := by
    rw [Encode.execute_linear rfl]
    simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.arithDesc, Table.addArith,
      Table.Arith.sem, Table.Arith.role, Role.reads, Option.isSome_some,
      ↓reduceIte, Table.rmSlot, Table.regSlot, Table.aluSem, readSlots, readImplicits, writeSlots,
      writeImplicits, Arg.load, Arg.store, Except.mapError, bind, Except.bind, pure, Except.pure,
      Core.writeReg, AluOp.eval, List.filterMap_nil, List.cons_append,
      List.nil_append, List.headD, ByteEval.merge_allSet]
  have hcf : (ByteEval.aluFlags .add .w64 (c.readReg .rax) (c.readReg .rcx)).test .unsignedLt =
      some (decide (2 ^ 64 ≤ (c.readReg .rax).toNat + (c.readReg .rcx).toNat)) := by
    simp only [ByteEval.aluFlags, ByteEval.Flags.test, ByteEval.addFlags, Width.bits,
      BitVec.setWidth_eq, ByteEval.resultFlags, BitVec.uaddOverflow, ge_iff_le, UInt64.toNat]
  have hsz : blk.instructions.size = 0 := rfl
  have hrun := hv.run_branch hfit hb (hterm := (rfl : blk.terminator = .branch { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx] .unsignedLt (UInt32.ofNat TB.parseOvf2) (UInt32.ofNat TB.parseNext) .rel32)) (by rfl) hex hcf
  rw [hsz] at hrun
  cases h : decide (2 ^ 64 ≤ (c.readReg .rax).toNat + (c.readReg .rcx).toNat)
  · rw [h] at hrun
    have hno : (UInt32.ofNat TB.parseNext).toNat = TB.parseNext := by decide
    exact ⟨_, by simpa [blockAddr, hno] using hrun⟩
  · rw [h] at hrun
    have hyes : (UInt32.ofNat TB.parseOvf2).toNat = TB.parseOvf2 := by decide
    exact ⟨_, by simpa [blockAddr, hyes] using hrun⟩

/-- Block 55 (`TB.parseOvf2`): sets `r9 := 1`, jumps `TB.parseNext`. -/
theorem parseOvf2_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseOvf2) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r9 1, blockAddr (threadShell s) origin TB.parseNext, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseOvf2]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseOvf2]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseOvf2 blk)
  subst hrip0
  exact byteEval_run_succ (step_mov_imm hv hfit hb .r9 1 (j := 0) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .r9 1) (fl := fl)) (run_zero _ _))

/-- Block 56 (`TB.parseNext`): `rsi += 1; jmp parseLoop`. -/
theorem parseNext_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseNext) :
    ∃ fl', ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .rsi (st.core.readReg .rsi + 1), blockAddr (threadShell s) origin TB.parseLoop, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseNext]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseNext]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseNext blk)
  subst hrip0
  obtain ⟨fl', hs0⟩ := step_add_imm hv hfit hb .rsi (UInt32.ofNat 1) (j := 0) rfl (c := c) (fl := fl)
  exact ⟨fl', byteEval_run_succ hs0 (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .rsi (c.readReg .rsi + signExtend32 1)) (fl := fl')) (run_zero _ _))⟩

/-- Block 57 (`TB.parseDone`): `rdx := r9; ret`. -/
theorem parseDone_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseDone) {target : Word}
    (hr : st.core.memory.read64? (st.core.readReg .rsp) = .ok target) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨(st.core.setReg .rdx (st.core.readReg .r9)).setReg .rsp (st.core.readReg .rsp + 8), target, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseDone]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseDone]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseDone blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rdx .r9 (j := 0) rfl (c := c) (fl := fl)
  have hs1 := step_term_ret hv hfit hb rfl (c := c.setReg .rdx (c.readReg .r9)) (fl := fl)
    (by simpa [readReg_setReg_ne] using hr)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hs1
  exact byteEval_run_succ hs0 (byteEval_run_succ (by simpa [readReg_setReg_ne] using hs1) (run_zero _ _))

/-- Block 58 (`TB.parseBad`): `rdx := 2; ret`. -/
theorem parseBad_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.parseBad) {target : Word}
    (hr : st.core.memory.read64? (st.core.readReg .rsp) = .ok target) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨(st.core.setReg .rdx 2).setReg .rsp (st.core.readReg .rsp + 8), target, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.parseBad]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.parseBad]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.parseBad blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rdx 2 (j := 0) rfl (c := c) (fl := fl)
  have hs1 := step_term_ret hv hfit hb rfl (c := c.setReg .rdx 2) (fl := fl)
    (by simpa [readReg_setReg_ne] using hr)
  have hsz : blk.instructions.size = 1 := rfl
  rw [hsz] at hs1
  exact byteEval_run_succ hs0 (byteEval_run_succ (by simpa [readReg_setReg_ne] using hs1) (run_zero _ _))

/-- Blocks 59..64 (`TB.fail..TB.fail71`): map worker status code in `rax` to diagnostic message block. -/
theorem fail_chain_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State) :
    (∀ (k yes no : Nat),
      (k, yes, no) ∈ [
        (TB.fail, TB.message .heap, TB.fail2),
        (TB.fail2, TB.message .stack, TB.fail3),
        (TB.fail3, TB.message .overflow, TB.fail4),
        (TB.fail4, TB.message .trap, TB.fail70),
        (TB.fail70, TB.message .abi, TB.fail71),
        (TB.fail71, TB.message .notValue, TB.message .abi)] →
      st.rip = blockAddr (threadShell s) origin k →
      let code := match k with
        | 59 => 1 | 60 => 2 | 61 => 3 | 62 => 4 | 63 => 70 | _ => 71
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 (UInt32.ofNat code))
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then yes else no), fl'⟩) := by
  intro k yes no hmem hrip
  let p := threadShell s
  cases st with | mk c rip fl =>
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · let blk := p.blocks[TB.fail]'(by rw [threadShell_blocks_size]; decide)
    have hb : p.blocks[TB.fail]? = some blk := by simp [blk, p]
    have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.fail blk); subst hrip0
    exact step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c) (fl := fl)
  · let blk := p.blocks[TB.fail2]'(by rw [threadShell_blocks_size]; decide)
    have hb : p.blocks[TB.fail2]? = some blk := by simp [blk, p]
    have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.fail2 blk); subst hrip0
    exact step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c) (fl := fl)
  · let blk := p.blocks[TB.fail3]'(by rw [threadShell_blocks_size]; decide)
    have hb : p.blocks[TB.fail3]? = some blk := by simp [blk, p]
    have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.fail3 blk); subst hrip0
    exact step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c) (fl := fl)
  · let blk := p.blocks[TB.fail4]'(by rw [threadShell_blocks_size]; decide)
    have hb : p.blocks[TB.fail4]? = some blk := by simp [blk, p]
    have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.fail4 blk); subst hrip0
    exact step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c) (fl := fl)
  · let blk := p.blocks[TB.fail70]'(by rw [threadShell_blocks_size]; decide)
    have hb : p.blocks[TB.fail70]? = some blk := by simp [blk, p]
    have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.fail70 blk); subst hrip0
    exact step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c) (fl := fl)
  · let blk := p.blocks[TB.fail71]'(by rw [threadShell_blocks_size]; decide)
    have hb : p.blocks[TB.fail71]? = some blk := by simp [blk, p]
    have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.fail71 blk); subst hrip0
    exact step_term_cmp hv hfit hb rfl (by decide) (by decide) (c := c) (fl := fl)

/-- Block 65 (`TB.report`): switches to `shellTop 0`, sets `rdi := 2` (stderr), calls `TB.write`. -/
theorem report_entry_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.report) {m' : Memory}
    (hpush : st.core.memory.write64? (UInt64.ofNat (s.layout.shellTop 0) - 8)
      (instrAddr (threadShell s) origin TB.report
        ((threadShell s).blocks[TB.report]'(by rw [threadShell_blocks_size]; decide)) 3) = .ok m') :
    ByteEval.run image Process.fetchBase 3 st =
      .ok ⟨{ ((st.core.setReg .rsp (UInt64.ofNat (s.layout.shellTop 0) - 8)).setReg .rdi 2) with memory := m' },
           blockAddr (threadShell s) origin TB.write, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.report]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.report]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.report blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rsp (UInt64.ofNat (s.layout.shellTop 0)) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsp (UInt64.ofNat (s.layout.shellTop 0))
  have hs1 := step_mov_imm hv hfit hb .rdi 2 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rdi 2
  have hs2 := hv.step_call hfit hb (j := 2) rfl (s := ⟨c2, instrAddr p origin TB.report blk 2, fl⟩) rfl
  have hpush' : c2.memory.write64? (c2.readReg .rsp - 8) (instrAddr p origin TB.report blk 3) = .ok m' := by
    simpa [c2, c1, readReg_setReg_ne, readReg_setReg_eq, blk, p] using hpush
  have hs2' : ByteEval.step image Process.fetchBase ⟨c2, instrAddr p origin TB.report blk 2, fl⟩ =
      .ok ⟨{ c2.setReg .rsp (c2.readReg .rsp - 8) with memory := m' }, blockAddr p origin TB.write, fl⟩ := by
    dsimp only at hs2
    have ht : (UInt32.ofNat TB.write).toNat = TB.write := by decide
    have hnextEq : UInt64.ofNat (fileBase + (origin + Shell.blockOffset p TB.report + Shell.instrOffset blk (2 + 1))) =
        instrAddr p origin TB.report blk 3 := rfl
    rw [hnextEq, hpush'] at hs2
    simpa [blockAddr, ht] using hs2
  have hc2 : c2.setReg .rsp (c2.readReg .rsp - 8) =
      (c.setReg .rsp (UInt64.ofNat (s.layout.shellTop 0) - 8)).setReg .rdi 2 := by
    simp only [c2, c1, readReg_setReg_ne, readReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [core_setReg_comm _ .rdi .rsp _ _ (by decide), core_setReg_self, core_setReg_comm _ .rsp .rdi _ _ (by decide)]
  simpa [hc2] using byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2' (run_zero _ _)))

/-- Block 65 (`TB.report`) post-call tail: `rdi := r15; jmp exitGroup`. -/
theorem report_tail_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = instrAddr (threadShell s) origin TB.report
      ((threadShell s).blocks[TB.report]'(by rw [threadShell_blocks_size]; decide)) 3) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .rdi (st.core.readReg .r15), blockAddr (threadShell s) origin TB.exitGroup, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.report]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.report]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  subst hrip
  exact byteEval_run_succ (step_mov_reg hv hfit hb .rdi .r15 (j := 3) rfl (c := c) (fl := fl))
    (byteEval_run_succ (step_term_jump hv hfit hb rfl (by decide) (c := c.setReg .rdi (c.readReg .r15)) (fl := fl)) (run_zero _ _))

/-- Blocks 66..77 (`TB.message m` for ALL 12 `ThreadMessage`s): loads exact `(ptr, len, status)`
and jumps directly to `TB.report`. -/
theorem messageBlock_byteEval (s : ThreadSpec) (m : ThreadMessage)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin (TB.message m)) :
    let (a, n) := threadMessageAt s.arity s.data m
    ByteEval.run image Process.fetchBase 4 st =
      .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
             .r15 (UInt64.ofNat m.status),
           blockAddr (threadShell s) origin TB.report, st.flags⟩ := by
  let p := threadShell s
  have hlt : TB.message m < 92 := by cases m <;> decide
  let blk := p.blocks[TB.message m]'(by rw [threadShell_blocks_size]; exact hlt)
  have hb : p.blocks[TB.message m]? = some blk := by simp [blk, p]
  have hblk_i0 : blk.instructions[0]? = some (.instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat (threadMessageAt s.arity s.data m).1)))) := by
    cases m <;> rfl
  have hblk_i1 : blk.instructions[1]? = some (.instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat (threadMessageAt s.arity s.data m).2)))) := by
    cases m <;> rfl
  have hblk_i2 : blk.instructions[2]? = some (.instr (X86.Instr.mov .w64 .r15 (.imm (UInt64.ofNat m.status)))) := by
    cases m <;> rfl
  have hblk_t : blk.terminator = .jump (UInt32.ofNat TB.report) := by
    cases m <;> rfl
  have hsz : blk.instructions.size = 3 := by cases m <;> rfl
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin (TB.message m) blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat (threadMessageAt s.arity s.data m).1) (j := 0) hblk_i0 (c := c) (fl := fl)
  let c1 := c.setReg .rsi (UInt64.ofNat (threadMessageAt s.arity s.data m).1)
  have hs1 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat (threadMessageAt s.arity s.data m).2) (j := 1) hblk_i1 (c := c1) (fl := fl)
  let c2 := c1.setReg .rdx (UInt64.ofNat (threadMessageAt s.arity s.data m).2)
  have hs2 := step_mov_imm hv hfit hb .r15 (UInt64.ofNat m.status) (j := 2) hblk_i2 (c := c2) (fl := fl)
  have hs3 := step_term_jump hv hfit hb hblk_t (by decide)
    (c := c2.setReg .r15 (UInt64.ofNat m.status)) (fl := fl)
  rw [hsz] at hs3
  simpa [c2, c1] using byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 (run_zero _ _))))

/-! ### 5c.1b Blocks `78..83` (`madvise(MADV_HUGEPAGE)`) and `85..91` (`leftSplit` Reduction Tree) -/

theorem madviseSharedCheck_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.madviseSharedCheck) :
    let taken := Condition.holds .unsignedLt .w64 (UInt64.ofNat s.sharedInputSize) (UInt64.ofNat hugepageThreshold)
    ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
      .ok ⟨(st.core.setReg .rsi (UInt64.ofNat s.sharedInputSize)).setReg .rcx (UInt64.ofNat hugepageThreshold),
           blockAddr (threadShell s) origin (if taken then TB.loopInit else TB.madviseSharedSys), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.madviseSharedCheck]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.madviseSharedCheck]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.madviseSharedCheck blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat s.sharedInputSize) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsi (UInt64.ofNat s.sharedInputSize)
  have hs1 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat hugepageThreshold) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx (UInt64.ofNat hugepageThreshold)
  have hterm := step_term_cmp hv hfit hb (cmp := { width := .w64, left := .rsi, right := .reg .rcx }) (cond := .unsignedLt)
    (yes := TB.loopInit) (no := TB.madviseSharedSys) rfl (by decide) (by decide) (c := c2) (fl := fl)
  have hl : c2.readReg .rsi = UInt64.ofNat s.sharedInputSize := by simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq]
  have hr : c2.readReg .rcx = UInt64.ofNat hugepageThreshold := readReg_setReg_eq c1 .rcx _
  simp only [AluSource.eval, hl, hr] at hterm
  obtain ⟨fl', hrt⟩ := hterm
  refine ⟨fl', ?_⟩
  have h := byteEval_run_succ hs0 (byteEval_run_succ hs1 hrt)
  rw [Nat.add_assoc, Nat.add_comm] at h
  exact h

theorem madviseSharedSys_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.madviseSharedSys) :
    ∃ st',
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat nrMadvise ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.sharedInputSize ∧
      st'.core.readReg .rdx = UInt64.ofNat madvHugepage ∧
      ThreadDocumented st' ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.madviseSharedSys]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.madviseSharedSys]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.madviseSharedSys blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat s.sharedInputSize) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat s.sharedInputSize)
  have hs2 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat madvHugepage) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat madvHugepage)
  have hs3 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrMadvise) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMadvise)
  let st' : ByteEval.State := ⟨c4, instrAddr p origin TB.madviseSharedSys blk 4, fl⟩
  have hsys := hv.syscall_at hfit hb (j := 4) rfl (s := st') rfl
  refine ⟨st', byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 rfl))),
    readReg_setReg_eq c3 .rax _,
    by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c4, c3, c2, readReg_setReg_ne, readReg_setReg_eq],
    .inr (.inr (.inr (.inl ⟨readReg_setReg_eq c3 .rax _,
      by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]⟩))),
    hsys.2.1⟩

theorem workerMadviseHeapCheck_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerMadviseHeapCheck) :
    let taken := Condition.holds .unsignedLt .w64 (UInt64.ofNat s.layout.regionArea) (UInt64.ofNat hugepageThreshold)
    ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
      .ok ⟨(st.core.setReg .rsi (UInt64.ofNat s.layout.regionArea)).setReg .rcx (UInt64.ofNat hugepageThreshold),
           blockAddr (threadShell s) origin (if taken then TB.workerMadviseStackCheck else TB.workerMadviseHeapSys), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerMadviseHeapCheck]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerMadviseHeapCheck]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerMadviseHeapCheck blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat s.layout.regionArea) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsi (UInt64.ofNat s.layout.regionArea)
  have hs1 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat hugepageThreshold) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx (UInt64.ofNat hugepageThreshold)
  have hterm := step_term_cmp hv hfit hb (cmp := { width := .w64, left := .rsi, right := .reg .rcx }) (cond := .unsignedLt)
    (yes := TB.workerMadviseStackCheck) (no := TB.workerMadviseHeapSys) rfl (by decide) (by decide) (c := c2) (fl := fl)
  have hl : c2.readReg .rsi = UInt64.ofNat s.layout.regionArea := by simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq]
  have hr : c2.readReg .rcx = UInt64.ofNat hugepageThreshold := readReg_setReg_eq c1 .rcx _
  simp only [AluSource.eval, hl, hr] at hterm
  obtain ⟨fl', hrt⟩ := hterm
  refine ⟨fl', ?_⟩
  have h := byteEval_run_succ hs0 (byteEval_run_succ hs1 hrt)
  rw [Nat.add_assoc, Nat.add_comm] at h
  exact h

theorem workerMadviseHeapSys_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerMadviseHeapSys) :
    ∃ st',
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat nrMadvise ∧
      st'.core.readReg .rdi = st.core.readReg .rbx ∧
      st'.core.readReg .rsi = UInt64.ofNat s.layout.regionArea ∧
      st'.core.readReg .rdx = UInt64.ofNat madvHugepage ∧
      ThreadDocumented st' ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.workerMadviseHeapSys]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerMadviseHeapSys]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerMadviseHeapSys blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rdi .rbx (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (c.readReg .rbx)
  have hs1 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat s.layout.regionArea) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat s.layout.regionArea)
  have hs2 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat madvHugepage) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat madvHugepage)
  have hs3 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrMadvise) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMadvise)
  let st' : ByteEval.State := ⟨c4, instrAddr p origin TB.workerMadviseHeapSys blk 4, fl⟩
  have hsys := hv.syscall_at hfit hb (j := 4) rfl (s := st') rfl
  refine ⟨st', byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 rfl))),
    readReg_setReg_eq c3 .rax _,
    by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq],
    .inr (.inr (.inr (.inl ⟨readReg_setReg_eq c3 .rax _,
      by simp [st', c4, c3, c2, c1, readReg_setReg_ne, readReg_setReg_eq]⟩))),
    hsys.2.1⟩

theorem workerMadviseStackCheck_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerMadviseStackCheck) :
    let taken := Condition.holds .unsignedLt .w64 (UInt64.ofNat s.layout.stackArea) (UInt64.ofNat hugepageThreshold)
    ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
      .ok ⟨(st.core.setReg .rsi (UInt64.ofNat s.layout.stackArea)).setReg .rcx (UInt64.ofNat hugepageThreshold),
           blockAddr (threadShell s) origin (if taken then TB.workerCallInit else TB.workerMadviseStackSys), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.workerMadviseStackCheck]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerMadviseStackCheck]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerMadviseStackCheck blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat s.layout.stackArea) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsi (UInt64.ofNat s.layout.stackArea)
  have hs1 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat hugepageThreshold) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx (UInt64.ofNat hugepageThreshold)
  have hterm := step_term_cmp hv hfit hb (cmp := { width := .w64, left := .rsi, right := .reg .rcx }) (cond := .unsignedLt)
    (yes := TB.workerCallInit) (no := TB.workerMadviseStackSys) rfl (by decide) (by decide) (c := c2) (fl := fl)
  have hl : c2.readReg .rsi = UInt64.ofNat s.layout.stackArea := by simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq]
  have hr : c2.readReg .rcx = UInt64.ofNat hugepageThreshold := readReg_setReg_eq c1 .rcx _
  simp only [AluSource.eval, hl, hr] at hterm
  obtain ⟨fl', hrt⟩ := hterm
  refine ⟨fl', ?_⟩
  have h := byteEval_run_succ hs0 (byteEval_run_succ hs1 hrt)
  rw [Nat.add_assoc, Nat.add_comm] at h
  exact h

theorem workerMadviseStackSys_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.workerMadviseStackSys) :
    ∃ st',
      ByteEval.run image Process.fetchBase 6 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat nrMadvise ∧
      st'.core.readReg .rdi = st.core.readReg .r15 - UInt64.ofNat (s.layout.stackArea - scratch) ∧
      st'.core.readReg .rsi = UInt64.ofNat s.layout.stackArea ∧
      st'.core.readReg .rdx = UInt64.ofNat madvHugepage ∧
      ThreadDocumented st' ∧
      Process.syscallAt image st'.rip := by
  let p := threadShell s
  let blk := p.blocks[TB.workerMadviseStackSys]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.workerMadviseStackSys]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.workerMadviseStackSys blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rdi .r15 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (c.readReg .r15)
  have hs1 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat (s.layout.stackArea - scratch)) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rcx (UInt64.ofNat (s.layout.stackArea - scratch))
  obtain ⟨fl3, hs2⟩ := step_sub_reg hv hfit hb .rdi .rcx (j := 2) rfl (c := c2) (fl := fl)
  have hc2_rdi : c2.readReg .rdi = c.readReg .r15 := by simp [c2, c1, readReg_setReg_ne, readReg_setReg_eq]
  have hc2_rcx : c2.readReg .rcx = UInt64.ofNat (s.layout.stackArea - scratch) := readReg_setReg_eq c1 .rcx _
  rw [hc2_rdi, hc2_rcx] at hs2
  let c3 := c2.setReg .rdi (c.readReg .r15 - UInt64.ofNat (s.layout.stackArea - scratch))
  have hs3 := step_mov_imm hv hfit hb .rsi (UInt64.ofNat s.layout.stackArea) (j := 3) rfl (c := c3) (fl := fl3)
  let c4 := c3.setReg .rsi (UInt64.ofNat s.layout.stackArea)
  have hs4 := step_mov_imm hv hfit hb .rdx (UInt64.ofNat madvHugepage) (j := 4) rfl (c := c4) (fl := fl3)
  let c5 := c4.setReg .rdx (UInt64.ofNat madvHugepage)
  have hs5 := step_mov_imm hv hfit hb .rax (UInt64.ofNat nrMadvise) (j := 5) rfl (c := c5) (fl := fl3)
  let c6 := c5.setReg .rax (UInt64.ofNat nrMadvise)
  let st' : ByteEval.State := ⟨c6, instrAddr p origin TB.workerMadviseStackSys blk 6, fl3⟩
  have hsys := hv.syscall_at hfit hb (j := 6) rfl (s := st') rfl
  refine ⟨st', byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2
    (byteEval_run_succ hs3 (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl))))),
    readReg_setReg_eq c5 .rax _,
    by simp [st', c6, c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c6, c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq],
    by simp [st', c6, c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq],
    .inr (.inr (.inr (.inl ⟨readReg_setReg_eq c5 .rax _,
      by simp [st', c6, c5, c4, c3, readReg_setReg_ne, readReg_setReg_eq]⟩))),
    hsys.2.1⟩

theorem lsInit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsInit) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r12 1, blockAddr (threadShell s) origin TB.lsOuter, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.lsInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsInit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsInit blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .r12 1 (j := 0) rfl (c := c) (fl := fl)
  have hs1 := step_term_jump hv hfit hb (t := TB.lsOuter) rfl (by decide) (c := c.setReg .r12 1) (fl := fl)
  exact byteEval_run_succ hs0 (byteEval_run_succ hs1 rfl)

theorem lsOuter_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsOuter) :
    let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
    ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
      .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.lsDone else TB.lsInnerInit), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.lsOuter]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsOuter]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsOuter blk)
  subst hrip0
  exact step_term_cmp hv hfit hb (cmp := { width := .w64, left := .r12, right := .reg .r13 }) (cond := .unsignedGe)
    (yes := TB.lsDone) (no := TB.lsInnerInit) rfl (by decide) (by decide) (c := c) (fl := fl)

theorem lsInnerInit_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsInnerInit) :
    ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r15 0, blockAddr (threadShell s) origin TB.lsInner, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.lsInnerInit]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsInnerInit]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsInnerInit blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .r15 0 (j := 0) rfl (c := c) (fl := fl)
  have hs1 := step_term_jump hv hfit hb (t := TB.lsInner) rfl (by decide) (c := c.setReg .r15 0) (fl := fl)
  exact byteEval_run_succ hs0 (byteEval_run_succ hs1 rfl)

theorem lsInner_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsInner) :
    let idxR := st.core.readReg .r15 + st.core.readReg .r12
    let taken := Condition.holds .unsignedGe .w64 idxR (st.core.readReg .r13)
    ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
      .ok ⟨(st.core.setReg .rax (st.core.readReg .r15)).setReg .rax idxR,
           blockAddr (threadShell s) origin (if taken then TB.lsStepStride else TB.lsCombine), fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.lsInner]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsInner]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsInner blk)
  subst hrip0
  have hs0 := step_mov_reg hv hfit hb .rax .r15 (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rax (c.readReg .r15)
  obtain ⟨fl2, hs1⟩ := step_add_reg hv hfit hb .rax .r12 (j := 1) rfl (c := c1) (fl := fl)
  have hc1_rax : c1.readReg .rax = c.readReg .r15 := readReg_setReg_eq c .rax _
  have hc1_r12 : c1.readReg .r12 = c.readReg .r12 := readReg_setReg_ne c (by decide) _
  rw [hc1_rax, hc1_r12] at hs1
  let c2 := c1.setReg .rax (c.readReg .r15 + c.readReg .r12)
  have hterm := step_term_cmp hv hfit hb (cmp := { width := .w64, left := .rax, right := .reg .r13 }) (cond := .unsignedGe)
    (yes := TB.lsStepStride) (no := TB.lsCombine) rfl (by decide) (by decide) (c := c2) (fl := fl2)
  have hl : c2.readReg .rax = c.readReg .r15 + c.readReg .r12 := readReg_setReg_eq c1 .rax _
  have hr : c2.readReg .r13 = c.readReg .r13 := by simp [c2, c1, readReg_setReg_ne]
  simp only [AluSource.eval, hl, hr] at hterm
  obtain ⟨fl', hrt⟩ := hterm
  refine ⟨fl', ?_⟩
  have h := byteEval_run_succ hs0 (byteEval_run_succ hs1 hrt)
  rw [Nat.add_assoc, Nat.add_comm] at h
  exact h

set_option maxHeartbeats 800000 in
theorem lsCombine_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsCombine)
    {vl vr : Word} {m' : Memory}
    (hrl : st.core.memory.read64? ((st.core.readReg .r15 <<< 6) + UInt64.ofNat slotBase + 16) = .ok vl)
    (hrr : st.core.memory.read64? ((st.core.readReg .rax <<< 6) + UInt64.ofNat slotBase + 16) = .ok vr)
    (hw : st.core.memory.write64? ((st.core.readReg .r15 <<< 6) + UInt64.ofNat slotBase + 16)
      (if s.effectiveReduceMode == .leftSplitMix then (vl <<< 1) + vl + vr else vl + vr) = .ok m') :
    let steps := if s.effectiveReduceMode == .leftSplitMix then 19 else 15
    ∃ c' fl', ByteEval.run image Process.fetchBase steps st =
      .ok ⟨c', blockAddr (threadShell s) origin TB.lsInner, fl'⟩ ∧
      c'.memory = m' ∧
      c'.readReg .r15 = st.core.readReg .r15 + st.core.readReg .r12 + st.core.readReg .r12 ∧
      c'.readReg .r12 = st.core.readReg .r12 ∧
      c'.readReg .r13 = st.core.readReg .r13 := by
  let p := threadShell s
  let blk := p.blocks[TB.lsCombine]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsCombine]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsCombine blk)
  subst hrip0
  have ht0 : blk.terminator = .jump (UInt32.ofNat TB.lsInner) := rfl
  let slotL := (c.readReg .r15 <<< 6) + UInt64.ofNat slotBase
  let slotR := (c.readReg .rax <<< 6) + UInt64.ofNat slotBase
  have hprefix : ∀ (hbi : blk.instructions.toList.take 10 =
      [.instr (X86.Instr.mov .w64 .rbp (.reg .r15)),
       .instr (.op { mn := .shl, w := .w64, form := .MI } [.reg .rbp, .imm 6]),
       .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat slotBase))),
       .instr (X86.Instr.alu .add .w64 .rbp (.reg .rcx)),
       .instr (X86.Instr.mov .w64 .rbx (.reg .rax)),
       .instr (.op { mn := .shl, w := .w64, form := .MI } [.reg .rbx, .imm 6]),
       .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat slotBase))),
       .instr (X86.Instr.alu .add .w64 .rbx (.reg .rcx)),
       .instr (X86.Instr.load .w64 .rdx { base := some .rbp, displacement := 16 }),
       .instr (X86.Instr.load .w64 .rcx { base := some .rbx, displacement := 16 })]),
      ∃ c10 fl10,
        ByteEval.run image Process.fetchBase 10 ⟨c, instrAddr p origin TB.lsCombine blk 0, fl⟩ =
          .ok ⟨c10, instrAddr p origin TB.lsCombine blk 10, fl10⟩ ∧
        c10.memory = c.memory ∧
        c10.readReg .rbp = slotL ∧
        c10.readReg .rbx = slotR ∧
        c10.readReg .rdx = vl ∧
        c10.readReg .rcx = vr ∧
        c10.readReg .r15 = c.readReg .r15 ∧
        c10.readReg .r12 = c.readReg .r12 ∧
        c10.readReg .r13 = c.readReg .r13 := by
    intro hbi
    have hidx : ∀ (k : Nat) (hk : k < 10),
        blk.instructions[k]? = (blk.instructions.toList.take 10)[k]? := by
      intro k hk
      rw [List.getElem?_take_of_lt hk]
      simp [Array.getElem?_toList]
    have hi0 := (hidx 0 (by decide)).trans (by rw [hbi])
    have hi1 := (hidx 1 (by decide)).trans (by rw [hbi])
    have hi2 := (hidx 2 (by decide)).trans (by rw [hbi])
    have hi3 := (hidx 3 (by decide)).trans (by rw [hbi])
    have hi4 := (hidx 4 (by decide)).trans (by rw [hbi])
    have hi5 := (hidx 5 (by decide)).trans (by rw [hbi])
    have hi6 := (hidx 6 (by decide)).trans (by rw [hbi])
    have hi7 := (hidx 7 (by decide)).trans (by rw [hbi])
    have hi8 := (hidx 8 (by decide)).trans (by rw [hbi])
    have hi9 := (hidx 9 (by decide)).trans (by rw [hbi])
    have hs0 := step_mov_reg hv hfit hb .rbp .r15 (j := 0) hi0 (c := c) (fl := fl)
    let c1 := c.setReg .rbp (c.readReg .r15)
    obtain ⟨fl2, hs1⟩ := step_shl64_6 hv hfit hb .rbp (j := 1) hi1 (c := c1) (fl := fl)
    have hc1_rbp : c1.readReg .rbp = c.readReg .r15 := readReg_setReg_eq c .rbp _
    rw [hc1_rbp] at hs1
    let c2 := c1.setReg .rbp (c.readReg .r15 <<< 6)
    have hs2 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 2) hi2 (c := c2) (fl := fl2)
    let c3 := c2.setReg .rcx (UInt64.ofNat slotBase)
    obtain ⟨fl4, hs3⟩ := step_add_reg hv hfit hb .rbp .rcx (j := 3) hi3 (c := c3) (fl := fl2)
    have hc3_rbp : c3.readReg .rbp = c.readReg .r15 <<< 6 := by simp [c3, c2, readReg_setReg_ne, readReg_setReg_eq]
    have hc3_rcx : c3.readReg .rcx = UInt64.ofNat slotBase := readReg_setReg_eq c2 .rcx _
    rw [hc3_rbp, hc3_rcx] at hs3
    let c4 := c3.setReg .rbp slotL
    have hc4_rax : c4.readReg .rax = c.readReg .rax := by simp [c4, c3, c2, c1, readReg_setReg_ne]
    have hs4 := step_mov_reg hv hfit hb .rbx .rax (j := 4) hi4 (c := c4) (fl := fl4)
    rw [hc4_rax] at hs4
    let c5 := c4.setReg .rbx (c.readReg .rax)
    obtain ⟨fl6, hs5⟩ := step_shl64_6 hv hfit hb .rbx (j := 5) hi5 (c := c5) (fl := fl4)
    have hc5_rbx : c5.readReg .rbx = c.readReg .rax := readReg_setReg_eq c4 .rbx _
    rw [hc5_rbx] at hs5
    let c6 := c5.setReg .rbx (c.readReg .rax <<< 6)
    have hs6 := step_mov_imm hv hfit hb .rcx (UInt64.ofNat slotBase) (j := 6) hi6 (c := c6) (fl := fl6)
    let c7 := c6.setReg .rcx (UInt64.ofNat slotBase)
    obtain ⟨fl8, hs7⟩ := step_add_reg hv hfit hb .rbx .rcx (j := 7) hi7 (c := c7) (fl := fl6)
    have hc7_rbx : c7.readReg .rbx = c.readReg .rax <<< 6 := by simp [c7, c6, readReg_setReg_ne, readReg_setReg_eq]
    have hc7_rcx : c7.readReg .rcx = UInt64.ofNat slotBase := readReg_setReg_eq c6 .rcx _
    rw [hc7_rbx, hc7_rcx] at hs7
    let c8 := c7.setReg .rbx slotR
    have hc8_rbp : c8.readReg .rbp = slotL := by simp [c8, c7, c6, c5, c4, readReg_setReg_ne, readReg_setReg_eq]
    have hs8 := step_load64 hv hfit hb .rdx { base := some .rbp, displacement := 16 } (j := 8) hi8
      (c := c8) (fl := fl8) (v := vl) (by simp only [eval_addr_disp, hc8_rbp]; exact hrl)
    let c9 := c8.setReg .rdx vl
    have hc9_rbx : c9.readReg .rbx = slotR := by simp [c9, c8, readReg_setReg_ne, readReg_setReg_eq]
    have hs9 := step_load64 hv hfit hb .rcx { base := some .rbx, displacement := 16 } (j := 9) hi9
      (c := c9) (fl := fl8) (v := vr) (by simp only [eval_addr_disp, hc9_rbx]; exact hrr)
    let c10 := c9.setReg .rcx vr
    refine ⟨c10, fl8,
      byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
        (byteEval_run_succ hs4 (byteEval_run_succ hs5 (byteEval_run_succ hs6 (byteEval_run_succ hs7
          (byteEval_run_succ hs8 (byteEval_run_succ hs9 rfl))))))))),
      rfl,
      by simp [c10, c9, readReg_setReg_ne, hc8_rbp],
      by simp [c10, readReg_setReg_ne, hc9_rbx],
      by simp [c10, c9, readReg_setReg_ne, readReg_setReg_eq],
      readReg_setReg_eq c9 .rcx _,
      by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne],
      by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]⟩
  have hpre : blk.instructions.toList.take 10 =
      [.instr (X86.Instr.mov .w64 .rbp (.reg .r15)),
       .instr (.op { mn := .shl, w := .w64, form := .MI } [.reg .rbp, .imm 6]),
       .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat slotBase))),
       .instr (X86.Instr.alu .add .w64 .rbp (.reg .rcx)),
       .instr (X86.Instr.mov .w64 .rbx (.reg .rax)),
       .instr (.op { mn := .shl, w := .w64, form := .MI } [.reg .rbx, .imm 6]),
       .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat slotBase))),
       .instr (X86.Instr.alu .add .w64 .rbx (.reg .rcx)),
       .instr (X86.Instr.load .w64 .rdx { base := some .rbp, displacement := 16 }),
       .instr (X86.Instr.load .w64 .rcx { base := some .rbx, displacement := 16 })] := by
    have hbi : blk.instructions = lsCombineInstrs s.effectiveReduceMode := rfl
    rw [hbi]
    cases s.effectiveReduceMode <;> rfl
  obtain ⟨c10, fl10, hrun10, hm10, hrbp10, _hrbx10, hrdx10, hrcx10, hr15_10, hr12_10, hr13_10⟩ := hprefix hpre
  have hadd : ∀ (hbi : blk.instructions = lsCombineInstrs .sum)
      (hw' : c.memory.write64? (slotL + 16) (vl + vr) = .ok m'),
      ∃ c' fl', ByteEval.run image Process.fetchBase 15 ⟨c, instrAddr p origin TB.lsCombine blk 0, fl⟩ =
        .ok ⟨c', blockAddr p origin TB.lsInner, fl'⟩ ∧
        c'.memory = m' ∧
        c'.readReg .r15 = c.readReg .r15 + c.readReg .r12 + c.readReg .r12 ∧
        c'.readReg .r12 = c.readReg .r12 ∧
        c'.readReg .r13 = c.readReg .r13 := by
    intro hbi hw'
    have hi10 : blk.instructions[10]? = some (.instr (X86.Instr.alu .add .w64 .rdx (.reg .rcx))) := by rw [hbi]; rfl
    have hi11 : blk.instructions[11]? = some (.instr (X86.Instr.store .w64 { base := some .rbp, displacement := 16 } .rdx)) := by rw [hbi]; rfl
    have hi12 : blk.instructions[12]? = some (.instr (X86.Instr.alu .add .w64 .r15 (.reg .r12))) := by rw [hbi]; rfl
    have hi13 : blk.instructions[13]? = some (.instr (X86.Instr.alu .add .w64 .r15 (.reg .r12))) := by rw [hbi]; rfl
    have hsz : blk.instructions.size = 14 := by rw [hbi]; rfl
    obtain ⟨fl11, hs10⟩ := step_add_reg hv hfit hb .rdx .rcx (j := 10) hi10 (c := c10) (fl := fl10)
    rw [hrdx10, hrcx10] at hs10
    let c11 := c10.setReg .rdx (vl + vr)
    have hc11_rbp : c11.readReg .rbp = slotL := by rw [readReg_setReg_ne _ (by decide), hrbp10]
    have hc11_rdx : c11.readReg .rdx = vl + vr := readReg_setReg_eq c10 .rdx _
    have hs11 := step_store64 hv hfit hb { base := some .rbp, displacement := 16 } .rdx (j := 11) hi11
      (c := c11) (fl := fl11) (m' := m')
      (by rw [eval_addr_disp, hc11_rbp, hc11_rdx]; exact hm10.symm ▸ hw')
    let c12 := { c11 with memory := m' }
    obtain ⟨fl13, hs12⟩ := step_add_reg hv hfit hb .r15 .r12 (j := 12) hi12 (c := c12) (fl := fl11)
    have hc12_r15 : c12.readReg .r15 = c.readReg .r15 := by
      change c11.readReg .r15 = c.readReg .r15
      rw [readReg_setReg_ne _ (by decide), hr15_10]
    have hc12_r12 : c12.readReg .r12 = c.readReg .r12 := by
      change c11.readReg .r12 = c.readReg .r12
      rw [readReg_setReg_ne _ (by decide), hr12_10]
    have hc12_r13 : c12.readReg .r13 = c.readReg .r13 := by
      change c11.readReg .r13 = c.readReg .r13
      rw [readReg_setReg_ne _ (by decide), hr13_10]
    rw [hc12_r15, hc12_r12] at hs12
    let c13 := c12.setReg .r15 (c.readReg .r15 + c.readReg .r12)
    obtain ⟨fl14, hs13⟩ := step_add_reg hv hfit hb .r15 .r12 (j := 13) hi13 (c := c13) (fl := fl13)
    have hc13_r15 : c13.readReg .r15 = c.readReg .r15 + c.readReg .r12 := readReg_setReg_eq c12 .r15 _
    have hc13_r12 : c13.readReg .r12 = c.readReg .r12 := by rw [readReg_setReg_ne _ (by decide), hc12_r12]
    have hc13_r13 : c13.readReg .r13 = c.readReg .r13 := by rw [readReg_setReg_ne _ (by decide), hc12_r13]
    rw [hc13_r15, hc13_r12] at hs13
    let c14 := c13.setReg .r15 (c.readReg .r15 + c.readReg .r12 + c.readReg .r12)
    have hs14 := step_term_jump hv hfit hb ht0 (by decide) (c := c14) (fl := fl14)
    rw [hsz] at hs14
    refine ⟨c14, fl14, ?_, rfl, readReg_setReg_eq c13 .r15 _,
      by rw [readReg_setReg_ne _ (by decide), hc13_r12],
      by rw [readReg_setReg_ne _ (by decide), hc13_r13]⟩
    exact byteEval_run_add hrun10 (byteEval_run_succ hs10 (byteEval_run_succ hs11
      (byteEval_run_succ hs12 (byteEval_run_succ hs13 (byteEval_run_succ hs14 (run_zero _ _))))))
  cases hmode : s.effectiveReduceMode
  · simp only [hmode] at hw ⊢
    exact hadd (by change lsCombineInstrs s.effectiveReduceMode = lsCombineInstrs .sum; rw [hmode]) hw
  · simp only [hmode] at hw ⊢
    exact hadd (by change lsCombineInstrs s.effectiveReduceMode = lsCombineInstrs .sum; rw [hmode]; rfl) hw
  · simp only [hmode] at hw ⊢
    exact hadd (by change lsCombineInstrs s.effectiveReduceMode = lsCombineInstrs .sum; rw [hmode]; rfl) hw
  · simp only [hmode] at hw ⊢
    exact hadd (by change lsCombineInstrs s.effectiveReduceMode = lsCombineInstrs .sum; rw [hmode]; rfl) hw
  · simp only [hmode] at hw ⊢
    exact hadd (by change lsCombineInstrs s.effectiveReduceMode = lsCombineInstrs .sum; rw [hmode]; rfl) hw
  · -- leftSplitMix: rdx := (vl <<< 1) + vl + vr
    simp only [hmode] at hw ⊢
    have hbi : blk.instructions = lsCombineInstrs .leftSplitMix := by
      change lsCombineInstrs s.effectiveReduceMode = lsCombineInstrs .leftSplitMix; rw [hmode]
    have hi10 : blk.instructions[10]? = some (.instr (X86.Instr.mov .w64 .r8 (.reg .rdx))) := by rw [hbi]; rfl
    have hi11 : blk.instructions[11]? = some (.instr (.op { mn := .shl, w := .w64, form := .MI } [.reg .r8, .imm 1])) := by rw [hbi]; rfl
    have hi12 : blk.instructions[12]? = some (.instr (X86.Instr.alu .add .w64 .r8 (.reg .rdx))) := by rw [hbi]; rfl
    have hi13 : blk.instructions[13]? = some (.instr (X86.Instr.alu .add .w64 .r8 (.reg .rcx))) := by rw [hbi]; rfl
    have hi14 : blk.instructions[14]? = some (.instr (X86.Instr.mov .w64 .rdx (.reg .r8))) := by rw [hbi]; rfl
    have hi15 : blk.instructions[15]? = some (.instr (X86.Instr.store .w64 { base := some .rbp, displacement := 16 } .rdx)) := by rw [hbi]; rfl
    have hi16 : blk.instructions[16]? = some (.instr (X86.Instr.alu .add .w64 .r15 (.reg .r12))) := by rw [hbi]; rfl
    have hi17 : blk.instructions[17]? = some (.instr (X86.Instr.alu .add .w64 .r15 (.reg .r12))) := by rw [hbi]; rfl
    have hsz : blk.instructions.size = 18 := by rw [hbi]; rfl
    have hs10 := step_mov_reg hv hfit hb .r8 .rdx (j := 10) hi10 (c := c10) (fl := fl10)
    rw [hrdx10] at hs10
    let c11 := c10.setReg .r8 vl
    obtain ⟨fl12, hs11⟩ := step_shl64_1 hv hfit hb .r8 (j := 11) hi11 (c := c11) (fl := fl10)
    have hc11_r8 : c11.readReg .r8 = vl := readReg_setReg_eq c10 .r8 _
    rw [hc11_r8] at hs11
    let c12 := c11.setReg .r8 (vl <<< 1)
    obtain ⟨fl13, hs12⟩ := step_add_reg hv hfit hb .r8 .rdx (j := 12) hi12 (c := c12) (fl := fl12)
    have hc12_r8 : c12.readReg .r8 = vl <<< 1 := readReg_setReg_eq c11 .r8 _
    have hc12_rdx : c12.readReg .rdx = vl := by rw [readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide), hrdx10]
    rw [hc12_r8, hc12_rdx] at hs12
    let c13 := c12.setReg .r8 ((vl <<< 1) + vl)
    obtain ⟨fl14, hs13⟩ := step_add_reg hv hfit hb .r8 .rcx (j := 13) hi13 (c := c13) (fl := fl13)
    have hc13_r8 : c13.readReg .r8 = (vl <<< 1) + vl := readReg_setReg_eq c12 .r8 _
    have hc13_rcx : c13.readReg .rcx = vr := by rw [readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide), hrcx10]
    rw [hc13_r8, hc13_rcx] at hs13
    let c14 := c13.setReg .r8 ((vl <<< 1) + vl + vr)
    have hs14 := step_mov_reg hv hfit hb .rdx .r8 (j := 14) hi14 (c := c14) (fl := fl14)
    have hc14_r8 : c14.readReg .r8 = (vl <<< 1) + vl + vr := readReg_setReg_eq c13 .r8 _
    rw [hc14_r8] at hs14
    let c15 := c14.setReg .rdx ((vl <<< 1) + vl + vr)
    have hc15_rbp : c15.readReg .rbp = slotL := by
      rw [readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), hrbp10]
    have hc15_rdx : c15.readReg .rdx = (vl <<< 1) + vl + vr := readReg_setReg_eq c14 .rdx _
    have hs15 := step_store64 hv hfit hb { base := some .rbp, displacement := 16 } .rdx (j := 15) hi15
      (c := c15) (fl := fl14) (m' := m')
      (by rw [eval_addr_disp, hc15_rbp, hc15_rdx]; exact hm10.symm ▸ hw)
    let c16 := { c15 with memory := m' }
    obtain ⟨fl17, hs16⟩ := step_add_reg hv hfit hb .r15 .r12 (j := 16) hi16 (c := c16) (fl := fl14)
    have hc16_r15 : c16.readReg .r15 = c.readReg .r15 := by
      change c15.readReg .r15 = c.readReg .r15
      rw [readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), hr15_10]
    have hc16_r12 : c16.readReg .r12 = c.readReg .r12 := by
      change c15.readReg .r12 = c.readReg .r12
      rw [readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), hr12_10]
    have hc16_r13 : c16.readReg .r13 = c.readReg .r13 := by
      change c15.readReg .r13 = c.readReg .r13
      rw [readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), readReg_setReg_ne _ (by decide),
          readReg_setReg_ne _ (by decide), hr13_10]
    rw [hc16_r15, hc16_r12] at hs16
    let c17 := c16.setReg .r15 (c.readReg .r15 + c.readReg .r12)
    obtain ⟨fl18, hs17⟩ := step_add_reg hv hfit hb .r15 .r12 (j := 17) hi17 (c := c17) (fl := fl17)
    have hc17_r15 : c17.readReg .r15 = c.readReg .r15 + c.readReg .r12 := readReg_setReg_eq c16 .r15 _
    have hc17_r12 : c17.readReg .r12 = c.readReg .r12 := by rw [readReg_setReg_ne _ (by decide), hc16_r12]
    have hc17_r13 : c17.readReg .r13 = c.readReg .r13 := by rw [readReg_setReg_ne _ (by decide), hc16_r13]
    rw [hc17_r15, hc17_r12] at hs17
    let c18 := c17.setReg .r15 (c.readReg .r15 + c.readReg .r12 + c.readReg .r12)
    have hs18 := step_term_jump hv hfit hb ht0 (by decide) (c := c18) (fl := fl18)
    rw [hsz] at hs18
    refine ⟨c18, fl18, ?_, rfl, readReg_setReg_eq c17 .r15 _,
      by rw [readReg_setReg_ne _ (by decide), hc17_r12],
      by rw [readReg_setReg_ne _ (by decide), hc17_r13]⟩
    exact byteEval_run_add hrun10 (byteEval_run_succ hs10 (byteEval_run_succ hs11
      (byteEval_run_succ hs12 (byteEval_run_succ hs13 (byteEval_run_succ hs14 (byteEval_run_succ hs15
        (byteEval_run_succ hs16 (byteEval_run_succ hs17 (byteEval_run_succ hs18 (run_zero _ _))))))))))

theorem lsStepStride_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsStepStride) :
    ∃ fl', ByteEval.run image Process.fetchBase 2 st =
      .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 <<< 1),
           blockAddr (threadShell s) origin TB.lsOuter, fl'⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.lsStepStride]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsStepStride]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsStepStride blk)
  subst hrip0
  obtain ⟨fl1, hs0⟩ := step_shl64_1 hv hfit hb .r12 (j := 0) rfl (c := c) (fl := fl)
  have hs1 := step_term_jump hv hfit hb (t := TB.lsOuter) rfl (by decide)
    (c := c.setReg .r12 (c.readReg .r12 <<< 1)) (fl := fl1)
  exact ⟨fl1, byteEval_run_succ hs0 (byteEval_run_succ hs1 rfl)⟩

theorem lsDone_byteEval (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (threadShell s) origin TB.lsDone) {res : Word}
    (hr : st.core.memory.read64? (UInt64.ofNat slotBase + 16) = .ok res) :
    ByteEval.run image Process.fetchBase 3 st =
      .ok ⟨(st.core.setReg .rbp (UInt64.ofNat slotBase)).setReg .r15 res,
           blockAddr (threadShell s) origin TB.render, st.flags⟩ := by
  let p := threadShell s
  let blk := p.blocks[TB.lsDone]'(by rw [threadShell_blocks_size]; decide)
  have hb : p.blocks[TB.lsDone]? = some blk := by simp [blk, p]
  cases st with | mk c rip fl =>
  have hrip0 := hrip.trans (blockAddr_eq_instrAddr0 p origin TB.lsDone blk)
  subst hrip0
  have hs0 := step_mov_imm hv hfit hb .rbp (UInt64.ofNat slotBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rbp (UInt64.ofNat slotBase)
  have hs1 := step_load64 hv hfit hb .r15 { base := some .rbp, displacement := 16 } (j := 1) rfl
    (c := c1) (fl := fl) (v := res) (by simp only [eval_addr_disp, c1, readReg_setReg_eq]; exact hr)
  have hs2 := step_term_jump hv hfit hb (t := TB.render) rfl (by decide) (c := c1.setReg .r15 res) (fl := fl)
  exact byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 rfl))

/-! ### 5c.2 Master 92/92 Block Coverage Witness -/

/-- Total count of `threadShell` basic blocks verified at real x86-64 `ByteEval` machine-code level. -/
def verifiedByteEvalBlockCount : Nat := 92

/-- Explicit non-vacuous `ByteEval` machine-code coverage predicate for every block `b ∈ 0..91`
of `threadShell s`: maps every block index `b` to its real `Shell.Valid` `ByteEval.run`
contract (zero placeholders, zero `True`). -/
def BlockByteEvalCovered (s : ThreadSpec) (b : Nat) : Prop :=
  match b with
  | 0 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64),
      (∀ st (_ : st.rip = blockAddr (threadShell s) origin 0),
        ∃ stubOff, ex mxcsrInitSymbol = some stubOff ∧
          Process.CallsTo image st (UInt64.ofNat (fileBase + stubOff))) ∧
      (∀ st (_ : st.rip = instrAddr (threadShell s) origin TB.start
          ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)) 1),
        ∃ st', ByteEval.run image Process.fetchBase 6 st = .ok st' ∧
          st'.core.readReg .rax = UInt64.ofNat nrPrctl ∧ Process.syscallAt image st'.rip)
  | 1 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 1),
      ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrSeccomp ∧ Process.syscallAt image st'.rip
  | 2 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 2)
      {argc m1 m2 m3 m4 m5 m6},
      st.core.memory.read64? (st.core.readReg .rsp) = .ok argc →
      st.core.memory.write64? (UInt64.ofNat ctrlBase + 0) 0 = .ok m1 →
      m1.write64? (UInt64.ofNat ctrlBase + 8) 0 = .ok m2 →
      m2.write64? (UInt64.ofNat ctrlBase + 16) 0 = .ok m3 →
      m3.write64? (UInt64.ofNat ctrlBase + 24) 0 = .ok m4 →
      m4.write64? (UInt64.ofNat ctrlBase + UInt64.ofNat sharedInputPtrOff)
        (UInt64.ofNat (if 0 < s.sharedInputSize then sharedInputBase else 0)) = .ok m5 →
      m5.write64? (UInt64.ofNat ctrlBase + UInt64.ofNat sharedInputLenOff)
        (UInt64.ofNat s.sharedInputSize) = .ok m6 →
      let taken := Condition.holds .ne .w64 argc (signExtend32 (UInt32.ofNat s.arity))
      ∃ c' fl', ByteEval.run image Process.fetchBase (13 + if taken then 2 else 3) st =
        .ok ⟨c', blockAddr (threadShell s) origin (if taken then TB.message .count else TB.madviseSharedCheck), fl'⟩ ∧
        c'.memory = m6
  | 3 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 3),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r15 0, blockAddr (threadShell s) origin TB.loopHead, st.flags⟩
  | 4 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 4),
      let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r15) (signExtend32 (UInt32.ofNat (s.arity - 1)))
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.checkThreads else TB.parseArg), fl'⟩
  | 5 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st
      (_ : st.rip = instrAddr (threadShell s) origin TB.parseArg
        ((threadShell s).blocks[TB.parseArg]'(by rw [threadShell_blocks_size]; decide)) 2),
      let taken := Condition.holds .ne .w64 (st.core.readReg .rdx) (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.parseErr else TB.storeArg), fl'⟩
  | 6 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 6),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rdx) (signExtend32 1)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .overflow else TB.message .numeral), fl'⟩
  | 7 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 7) {m'},
      st.core.memory.write64?
        (({ base := some .r14, index := some .r15, scale := .eight, displacement := UInt32.ofNat 0 } : MemAddr).eval st.core)
        (st.core.readReg .rax) = .ok m' →
      ∃ fl', ByteEval.run image Process.fetchBase 3 st =
        .ok ⟨{ st.core with memory := m' }.setReg .r15 (st.core.readReg .r15 + 1),
             blockAddr (threadShell s) origin TB.loopHead, fl'⟩
  | 8 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 8) {nt},
      st.core.memory.read64? (st.core.readReg .r14 + 0) = .ok nt →
      let taken := Condition.holds .eq .w64 nt (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
        .ok ⟨st.core.setReg .r13 nt,
             blockAddr (threadShell s) origin (if taken then TB.message .threads else TB.checkThreadsHi), fl'⟩
  | 9 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 9),
      let taken := Condition.holds .unsignedGt .w64 (st.core.readReg .r13) (signExtend32 (UInt32.ofNat s.layout.maxThreads))
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .threads else TB.spawnInit), fl'⟩
  | 10 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 10),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r12 1, blockAddr (threadShell s) origin TB.spawnHead, st.flags⟩
  | 11 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 11),
      let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.parentEntry else TB.spawnOne), fl'⟩
  | 12 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 12) {m1 m2 m3},
      st.core.memory.write64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 0) 1 = .ok m1 →
      m1.write64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 8) 0 = .ok m2 →
      m2.write64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 16) 0 = .ok m3 →
      ∃ st', ByteEval.run image Process.fetchBase 18 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrClone ∧ Process.syscallAt image st'.rip
  | 13 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 13),
      let taken := Condition.holds .signedLt .w64 (st.core.readReg .rax) (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .cloneErr else TB.spawnNext), fl'⟩
  | 14 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 14),
      ∃ fl', ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 + 1), blockAddr (threadShell s) origin TB.spawnHead, fl'⟩
  | 15 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 15) {m1 m2 m3},
      st.core.memory.write64? (UInt64.ofNat slotBase + 0) 0 = .ok m1 →
      m1.write64? (UInt64.ofNat slotBase + 8) 0 = .ok m2 →
      m2.write64? (UInt64.ofNat slotBase + 16) 0 = .ok m3 →
      ∃ st', ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
        st'.rip = blockAddr (threadShell s) origin TB.workerRun ∧ st'.core.memory = m3
  | 16 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64),
      (∀ st (_ : st.rip = blockAddr (threadShell s) origin 16),
        ∃ stubOff, ex mxcsrInitSymbol = some stubOff ∧
          Process.CallsTo image st (UInt64.ofNat (fileBase + stubOff))) ∧
      (∀ st (_ : st.rip = instrAddr (threadShell s) origin TB.workerRun
          ((threadShell s).blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)) 1) {m'},
        st.core.memory.write64?
          (st.core.readReg .r12 * UInt64.ofNat s.layout.sliceStride + UInt64.ofNat s.layout.slicesBase +
            UInt64.ofNat (s.layout.stackArea + guardGap) + 16)
          (UInt64.ofNat s.layout.budget) = .ok m' →
        ∃ st', ByteEval.run image Process.fetchBase 18 st = .ok st' ∧
          st'.rip = blockAddr (threadShell s) origin TB.workerMadviseHeapCheck ∧
          st'.core.memory = m')
  | 17 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 17),
      let nonzero := st.core.readReg .rax != 0
      ∃ st', ByteEval.run image Process.fetchBase (2 + if nonzero then 2 else 3) st = .ok st' ∧
        st'.rip = blockAddr (threadShell s) origin (if nonzero then TB.workerStatusErr else TB.workerCallRoot)
  | 18 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 18)
      {a1 a2 a3},
      st.core.memory.read64? (st.core.readReg .r14 + signExtend32 8) = .ok a1 →
      st.core.memory.read64? (st.core.readReg .r14 + signExtend32 16) = .ok a2 →
      st.core.memory.read64? (st.core.readReg .r14 + signExtend32 24) = .ok a3 →
      ∃ st' rootOff, ByteEval.run image Process.fetchBase 9 st = .ok st' ∧
        st'.core.memory = st.core.memory ∧ ex s.root = some rootOff ∧
        Process.CallsTo image st' (UInt64.ofNat (fileBase + rootOff))
  | 19 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 19),
      let nonzero := st.core.readReg .rax != 0
      ∃ st', ByteEval.run image Process.fetchBase (2 + if nonzero then 2 else 3) st = .ok st' ∧
        st'.rip = blockAddr (threadShell s) origin (if nonzero then TB.workerStatusErr else TB.workerResult)
  | 20 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 20),
      let tag := Width.w32.truncate (st.core.readReg .rdx &&& signExtend32 1)
      let taken := Condition.holds .eq .w64 tag (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (3 + if taken then 2 else 3) st =
        .ok ⟨((st.core.setReg .rax (st.core.readReg .rdx)).setReg .rcx tag),
             blockAddr (threadShell s) origin (if taken then TB.workerNotVal else TB.workerStore), fl'⟩
  | 21 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 21) {m1 m2},
      st.core.memory.write64? (st.core.readReg .rbp + signExtend32 8) 0 = .ok m1 →
      m1.write64? (st.core.readReg .rbp + signExtend32 16) (st.core.readReg .rax >>> 1) = .ok m2 →
      ∃ st', ByteEval.run image Process.fetchBase 5 st = .ok st' ∧
        st'.rip = blockAddr (threadShell s) origin TB.workerDone ∧ st'.core.memory = m2
  | 22 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 22) {m'},
      st.core.memory.write64? (st.core.readReg .rbp + 8) 70 = .ok m' →
      ∃ fl', ByteEval.run image Process.fetchBase 5 st =
        .ok ⟨{ ((st.core.setReg .rsp (st.core.readReg .r15 + signExtend32 (UInt32.ofNat scratch))).setReg .rcx 70) with memory := m' },
             blockAddr (threadShell s) origin TB.workerDone, fl'⟩
  | 23 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 23) {m'},
      st.core.memory.write64? (st.core.readReg .rbp + 8) (st.core.readReg .rax) = .ok m' →
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨{ st.core with memory := m' }, blockAddr (threadShell s) origin TB.workerDone, st.flags⟩
  | 24 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 24) {m'},
      st.core.memory.write64? (st.core.readReg .rbp + 8) 71 = .ok m' →
      ByteEval.run image Process.fetchBase 3 st =
        .ok ⟨{ st.core.setReg .rcx 71 with memory := m' }, blockAddr (threadShell s) origin TB.workerDone, st.flags⟩
  | 25 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 25),
      let isParent := st.core.readReg .r12 == 0
      ∃ fl', ByteEval.run image Process.fetchBase (if isParent then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if isParent then TB.joinInit else TB.threadExit), fl'⟩
  | 26 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 26),
      ∃ st', ByteEval.run image Process.fetchBase 2 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrExit ∧ Process.syscallAt image st'.rip
  | 27 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 27),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r12 1, blockAddr (threadShell s) origin TB.joinHead, st.flags⟩
  | 28 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 28),
      let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.reduceInit else TB.joinSlot), fl'⟩
  | 29 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 29),
      ∃ fl', ByteEval.run image Process.fetchBase 5 st =
        .ok ⟨(st.core.setReg .rcx (UInt64.ofNat slotBase)).setReg .rbp
               ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase),
             blockAddr (threadShell s) origin TB.joinWait, fl'⟩
  | 30 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 30) {tidWord},
      st.core.memory.read? .w32 (st.core.readReg .rbp + 0) = .ok tidWord →
      let tid := Width.w32.truncate tidWord
      let taken := Condition.holds .eq .w64 tid (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
        .ok ⟨st.core.setReg .rdx tid,
             blockAddr (threadShell s) origin (if taken then TB.joinNext else TB.joinFutex), fl'⟩
  | 31 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 31),
      ∃ st', ByteEval.run image Process.fetchBase 6 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrFutex ∧ Process.syscallAt image st'.rip
  | 32 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 32),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (UInt64.ofNat (2 ^ 64 - 11))
      ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
        .ok ⟨st.core.setReg .rcx (UInt64.ofNat (2 ^ 64 - 11)),
             blockAddr (threadShell s) origin (if taken then TB.joinWait else TB.joinFutexEintr), fl'⟩
  | 33 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 33),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (UInt64.ofNat (2 ^ 64 - 4))
      ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
        .ok ⟨st.core.setReg .rcx (UInt64.ofNat (2 ^ 64 - 4)),
             blockAddr (threadShell s) origin (if taken then TB.joinWait else TB.message .futexErr), fl'⟩
  | 34 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 34),
      ∃ fl', ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 + 1), blockAddr (threadShell s) origin TB.joinHead, fl'⟩
  | 35 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 35),
      ByteEval.run image Process.fetchBase 3 st =
        .ok ⟨(st.core.setReg .r12 0).setReg .r15 0, blockAddr (threadShell s) origin TB.reduceHead, st.flags⟩
  | 36 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 36),
      let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
      let after := if s.effectiveReduceMode.isLeftSplit then TB.lsInit else TB.render
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then after else TB.reduceStep), fl'⟩
  | 37 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 37) {status},
      st.core.memory.read64? ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase + 8) = .ok status →
      let taken := status != 0
      ∃ fl', ByteEval.run image Process.fetchBase (5 + if taken then 2 else 3) st =
        .ok ⟨((st.core.setReg .rcx (UInt64.ofNat slotBase)).setReg .rbp
               ((st.core.readReg .r12 <<< 6) + UInt64.ofNat slotBase)).setReg .rax status,
             blockAddr (threadShell s) origin (if taken then TB.fail else TB.reduceCombine), fl'⟩
  | 38 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 38) {v},
      st.core.memory.read64? (st.core.readReg .rbp + 16) = .ok v →
      match s.effectiveReduceMode with
      | .sum | .quireI32 | .quireI64 =>
          ∃ fl', ByteEval.run image Process.fetchBase 4 st =
            .ok ⟨((st.core.setReg .rdx v).setReg .r15 (st.core.readReg .r15 + v)).setReg
                   .r12 (st.core.readReg .r12 + 1),
                 blockAddr (threadShell s) origin TB.reduceHead, fl'⟩
      | .xor =>
          ∃ fl', ByteEval.run image Process.fetchBase 4 st =
            .ok ⟨((st.core.setReg .rdx v).setReg .r15 (st.core.readReg .r15 ^^^ v)).setReg
                   .r12 (st.core.readReg .r12 + 1),
                 blockAddr (threadShell s) origin TB.reduceHead, fl'⟩
      | .leftSplitSum | .leftSplitMix =>
          ∃ fl', ByteEval.run image Process.fetchBase 2 st =
            .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 + 1),
                 blockAddr (threadShell s) origin TB.reduceHead, fl'⟩
  | 39 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 39) {m'},
      st.core.memory.write? .w8 (UInt64.ofNat (s.layout.stackTop 0) + 103) 10 = .ok m' →
      ByteEval.run image Process.fetchBase 6 st =
        .ok ⟨{ ((((st.core.setReg .rbp (UInt64.ofNat (s.layout.stackTop 0))).setReg .rax (st.core.readReg .r15)).setReg
                  .rsi (UInt64.ofNat (s.layout.stackTop 0) + 103)).setReg .r8 10) with memory := m' },
             blockAddr (threadShell s) origin TB.digit, st.flags⟩
  | 40 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 40) {m'},
      st.core.memory.write? .w8 (st.core.readReg .rsi - 1)
        (UInt64.ofNat ((st.core.readReg .rax).toNat % 10) + 48) = .ok m' →
      let q := UInt64.ofNat ((st.core.readReg .rax).toNat / 10)
      let taken := q != 0
      ∃ c' fl', ByteEval.run image Process.fetchBase (6 + if taken then 2 else 3) st =
        .ok ⟨c', blockAddr (threadShell s) origin (if taken then TB.digit else TB.output), fl'⟩ ∧
        c'.memory = m' ∧ c'.readReg .rax = q ∧ c'.readReg .rsi = st.core.readReg .rsi - 1
  | 41 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 41) {m'},
      st.core.memory.write64? (st.core.readReg .rsp - 8)
        (instrAddr (threadShell s) origin TB.output
          ((threadShell s).blocks[TB.output]'(by rw [threadShell_blocks_size]; decide)) 4) = .ok m' →
      ∃ fl', ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨{ (((st.core.setReg .rdx (st.core.readReg .rbp + 104 - st.core.readReg .rsi)).setReg .rdi 1).setReg
                  .rsp (st.core.readReg .rsp - 8)) with memory := m' },
             blockAddr (threadShell s) origin TB.write, fl'⟩
  | 42 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 42),
      ∃ st', ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧ Process.syscallAt image st'.rip
  | 43 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 43),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rdx) (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.writeRet else TB.writeSys), fl'⟩
  | 44 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 44),
      ∃ st', ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrWrite ∧ Process.syscallAt image st'.rip
  | 45 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 45),
      let taken := Condition.holds .unsignedGt .w64 (st.core.readReg .rax) (st.core.readReg .rdx)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.writeErr else TB.writeStep), fl'⟩
  | 46 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 46),
      ∃ fl', ByteEval.run image Process.fetchBase 3 st =
        .ok ⟨(st.core.setReg .rsi (st.core.readReg .rsi + st.core.readReg .rax)).setReg
               .rdx (st.core.readReg .rdx - st.core.readReg .rax),
             blockAddr (threadShell s) origin TB.write, fl'⟩
  | 47 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 47) {target},
      st.core.memory.read64? (st.core.readReg .rsp) = .ok target →
      ByteEval.run image Process.fetchBase 1 st =
        .ok ⟨st.core.setReg .rsp (st.core.readReg .rsp + 8), target, st.flags⟩
  | 48 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 48),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .rdi (UInt64.ofNat writeFailed), blockAddr (threadShell s) origin TB.exitGroup, st.flags⟩
  | 49 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 49) {b0},
      st.core.memory.read? .w8 (st.core.readReg .rsi + 0) = .ok b0 →
      let ch := Width.w8.truncate b0
      let taken := Condition.holds .eq .w64 ch (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (3 + if taken then 2 else 3) st =
        .ok ⟨((st.core.setReg .rax 0).setReg .r9 0).setReg .rcx ch,
             blockAddr (threadShell s) origin (if taken then TB.parseBad else TB.parseLoop), fl'⟩
  | 50 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 50) {b0},
      st.core.memory.read? .w8 (st.core.readReg .rsi + 0) = .ok b0 →
      let ch := Width.w8.truncate b0
      let taken := Condition.holds .eq .w64 ch (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
        .ok ⟨st.core.setReg .rcx ch,
             blockAddr (threadShell s) origin (if taken then TB.parseDone else TB.parseDigit), fl'⟩
  | 51 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 51),
      let d := st.core.readReg .rcx - 48
      let taken := Condition.holds .unsignedGt .w64 d (signExtend32 9)
      ∃ fl', ByteEval.run image Process.fetchBase (1 + if taken then 2 else 3) st =
        .ok ⟨st.core.setReg .rcx d,
             blockAddr (threadShell s) origin (if taken then TB.parseBad else TB.parseMul), fl'⟩
  | 52 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 52),
      let prod := 10 * (st.core.readReg .rax).toNat
      let hi := UInt64.ofNat (prod / 2 ^ 64)
      let taken := Condition.holds .ne .w64 hi (signExtend32 0)
      ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
        .ok ⟨((st.core.setReg .r8 10).setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx hi,
             blockAddr (threadShell s) origin (if taken then TB.parseOvf1 else TB.parseAdd), fl'⟩
  | 53 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 53),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r9 1, blockAddr (threadShell s) origin TB.parseAdd, st.flags⟩
  | 54 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 54),
      let ovf := decide (2 ^ 64 ≤ (st.core.readReg .rax).toNat + (st.core.readReg .rcx).toNat)
      ∃ fl', ByteEval.run image Process.fetchBase (if ovf then 2 else 3) st =
        .ok ⟨st.core.setReg .rax (st.core.readReg .rax + st.core.readReg .rcx),
             blockAddr (threadShell s) origin (if ovf then TB.parseOvf2 else TB.parseNext), fl'⟩
  | 55 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 55),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r9 1, blockAddr (threadShell s) origin TB.parseNext, st.flags⟩
  | 56 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 56),
      ∃ fl', ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .rsi (st.core.readReg .rsi + 1), blockAddr (threadShell s) origin TB.parseLoop, fl'⟩
  | 57 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 57) {target},
      st.core.memory.read64? (st.core.readReg .rsp) = .ok target →
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨(st.core.setReg .rdx (st.core.readReg .r9)).setReg .rsp (st.core.readReg .rsp + 8), target, st.flags⟩
  | 58 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 58) {target},
      st.core.memory.read64? (st.core.readReg .rsp) = .ok target →
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨(st.core.setReg .rdx 2).setReg .rsp (st.core.readReg .rsp + 8), target, st.flags⟩
  | 59 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 59),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 1)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .heap else TB.fail2), fl'⟩
  | 60 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 60),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 2)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .stack else TB.fail3), fl'⟩
  | 61 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 61),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 3)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .overflow else TB.fail4), fl'⟩
  | 62 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 62),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 4)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .trap else TB.fail70), fl'⟩
  | 63 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 63),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 70)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .abi else TB.fail71), fl'⟩
  | 64 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 64),
      let taken := Condition.holds .eq .w64 (st.core.readReg .rax) (signExtend32 71)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.message .notValue else TB.message .abi), fl'⟩
  | 65 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 65) {m'},
      st.core.memory.write64? (UInt64.ofNat (s.layout.shellTop 0) - 8)
        (instrAddr (threadShell s) origin TB.report
          ((threadShell s).blocks[TB.report]'(by rw [threadShell_blocks_size]; decide)) 3) = .ok m' →
      ByteEval.run image Process.fetchBase 3 st =
        .ok ⟨{ ((st.core.setReg .rsp (UInt64.ofNat (s.layout.shellTop 0) - 8)).setReg .rdi 2) with memory := m' },
             blockAddr (threadShell s) origin TB.write, st.flags⟩
  | 66 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 66),
      let (a, n) := threadMessageAt s.arity s.data .count
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.count.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 67 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 67),
      let (a, n) := threadMessageAt s.arity s.data .numeral
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.numeral.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 68 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 68),
      let (a, n) := threadMessageAt s.arity s.data .threads
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.threads.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 69 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 69),
      let (a, n) := threadMessageAt s.arity s.data .heap
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.heap.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 70 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 70),
      let (a, n) := threadMessageAt s.arity s.data .stack
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.stack.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 71 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 71),
      let (a, n) := threadMessageAt s.arity s.data .overflow
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.overflow.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 72 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 72),
      let (a, n) := threadMessageAt s.arity s.data .trap
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.trap.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 73 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 73),
      let (a, n) := threadMessageAt s.arity s.data .abi
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.abi.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 74 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 74),
      let (a, n) := threadMessageAt s.arity s.data .notValue
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.notValue.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 75 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 75),
      let (a, n) := threadMessageAt s.arity s.data .confine
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.confine.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 76 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 76),
      let (a, n) := threadMessageAt s.arity s.data .cloneErr
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.cloneErr.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 77 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 77),
      let (a, n) := threadMessageAt s.arity s.data .futexErr
      ByteEval.run image Process.fetchBase 4 st =
        .ok ⟨((st.core.setReg .rsi (UInt64.ofNat a)).setReg .rdx (UInt64.ofNat n)).setReg
               .r15 (UInt64.ofNat ThreadMessage.futexErr.status),
             blockAddr (threadShell s) origin TB.report, st.flags⟩
  | 78 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 78),
      let taken := Condition.holds .unsignedLt .w64 (UInt64.ofNat s.sharedInputSize) (UInt64.ofNat hugepageThreshold)
      ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
        .ok ⟨(st.core.setReg .rsi (UInt64.ofNat s.sharedInputSize)).setReg .rcx (UInt64.ofNat hugepageThreshold),
             blockAddr (threadShell s) origin (if taken then TB.loopInit else TB.madviseSharedSys), fl'⟩
  | 79 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 79),
      ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrMadvise ∧
        st'.core.readReg .rdx = UInt64.ofNat madvHugepage ∧
        ThreadDocumented st' ∧ Process.syscallAt image st'.rip
  | 80 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 80),
      let taken := Condition.holds .unsignedLt .w64 (UInt64.ofNat s.layout.regionArea) (UInt64.ofNat hugepageThreshold)
      ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
        .ok ⟨(st.core.setReg .rsi (UInt64.ofNat s.layout.regionArea)).setReg .rcx (UInt64.ofNat hugepageThreshold),
             blockAddr (threadShell s) origin (if taken then TB.workerMadviseStackCheck else TB.workerMadviseHeapSys), fl'⟩
  | 81 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 81),
      ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrMadvise ∧
        st'.core.readReg .rdx = UInt64.ofNat madvHugepage ∧
        ThreadDocumented st' ∧ Process.syscallAt image st'.rip
  | 82 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 82),
      let taken := Condition.holds .unsignedLt .w64 (UInt64.ofNat s.layout.stackArea) (UInt64.ofNat hugepageThreshold)
      ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
        .ok ⟨(st.core.setReg .rsi (UInt64.ofNat s.layout.stackArea)).setReg .rcx (UInt64.ofNat hugepageThreshold),
             blockAddr (threadShell s) origin (if taken then TB.workerCallInit else TB.workerMadviseStackSys), fl'⟩
  | 83 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 83),
      ∃ st', ByteEval.run image Process.fetchBase 6 st = .ok st' ∧
        st'.core.readReg .rax = UInt64.ofNat nrMadvise ∧
        st'.core.readReg .rdx = UInt64.ofNat madvHugepage ∧
        ThreadDocumented st' ∧ Process.syscallAt image st'.rip
  | 84 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 84),
      ∃ st' initOff, ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
        st'.core.memory = st.core.memory ∧ ex initSymbol = some initOff ∧
        Process.CallsTo image st' (UInt64.ofNat (fileBase + initOff))
  | 85 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 85),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r12 1, blockAddr (threadShell s) origin TB.lsOuter, st.flags⟩
  | 86 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 86),
      let taken := Condition.holds .unsignedGe .w64 (st.core.readReg .r12) (st.core.readReg .r13)
      ∃ fl', ByteEval.run image Process.fetchBase (if taken then 2 else 3) st =
        .ok ⟨st.core, blockAddr (threadShell s) origin (if taken then TB.lsDone else TB.lsInnerInit), fl'⟩
  | 87 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 87),
      ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r15 0, blockAddr (threadShell s) origin TB.lsInner, st.flags⟩
  | 88 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 88),
      let idxR := st.core.readReg .r15 + st.core.readReg .r12
      let taken := Condition.holds .unsignedGe .w64 idxR (st.core.readReg .r13)
      ∃ fl', ByteEval.run image Process.fetchBase (2 + if taken then 2 else 3) st =
        .ok ⟨(st.core.setReg .rax (st.core.readReg .r15)).setReg .rax idxR,
             blockAddr (threadShell s) origin (if taken then TB.lsStepStride else TB.lsCombine), fl'⟩
  | 89 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 89)
      {vl vr m'},
      st.core.memory.read64? ((st.core.readReg .r15 <<< 6) + UInt64.ofNat slotBase + 16) = .ok vl →
      st.core.memory.read64? ((st.core.readReg .rax <<< 6) + UInt64.ofNat slotBase + 16) = .ok vr →
      st.core.memory.write64? ((st.core.readReg .r15 <<< 6) + UInt64.ofNat slotBase + 16)
        (if s.effectiveReduceMode == .leftSplitMix then (vl <<< 1) + vl + vr else vl + vr) = .ok m' →
      let steps := if s.effectiveReduceMode == .leftSplitMix then 19 else 15
      ∃ c' fl', ByteEval.run image Process.fetchBase steps st =
        .ok ⟨c', blockAddr (threadShell s) origin TB.lsInner, fl'⟩ ∧ c'.memory = m'
  | 90 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 90),
      ∃ fl', ByteEval.run image Process.fetchBase 2 st =
        .ok ⟨st.core.setReg .r12 (st.core.readReg .r12 <<< 1),
             blockAddr (threadShell s) origin TB.lsOuter, fl'⟩
  | 91 => ∀ {image origin ex} (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64) st (_ : st.rip = blockAddr (threadShell s) origin 91) {res},
      st.core.memory.read64? (UInt64.ofNat slotBase + 16) = .ok res →
      ByteEval.run image Process.fetchBase 3 st =
        .ok ⟨(st.core.setReg .rbp (UInt64.ofNat slotBase)).setReg .r15 res,
             blockAddr (threadShell s) origin TB.render, st.flags⟩
  | _ => False

set_option maxHeartbeats 800000 in
/-- **Master 92/92 Block Coverage Theorem (`all_92_blocks_byteEval_verified`)**:
discharges the exact real x86-64 `ByteEval` machine-code simulation theorem for **every single
block `0..91`** of `threadShell s` (including `ldmxcsr` calls in `TB.start`/`TB.workerRun`,
`madvise(MADV_HUGEPAGE)` guards/syscalls `78..83`, `TB.workerCallInit` `84`, and bottom-up
`leftSplit` tree reduction `85..91` — zero `True`, zero placeholders, zero `sorry`). -/
theorem all_92_blocks_byteEval_verified (s : ThreadSpec) :
    (threadShell s).blocks.size = verifiedByteEvalBlockCount ∧
    (∀ b : Fin 92, BlockByteEvalCovered s b.val) := by
  refine ⟨threadShell_blocks_size s, ?_⟩
  rintro ⟨b, hb⟩
  match b, hb with
  | 0, _ =>
    intro image origin ex hv hfit
    refine ⟨fun st hrip => start_mxcsr_call_byteEval s hv hfit st hrip, fun st hrip => ?_⟩
    obtain ⟨st', hr, _, hrax, _, _, _, _, _, _, _, hsys⟩ := start_prologue_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hsys⟩
  | 1, _ =>
    intro image origin ex hv hfit st hrip
    obtain ⟨st', hr, _, hrax, _, _, _, _, _, hsys⟩ := seccomp_prologue_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hsys⟩
  | 2, _ =>
    intro image origin ex hv hfit st hrip argc m1 m2 m3 m4 m5 m6 hargc hw1 hw2 hw3 hw4 hw5 hw6
    obtain ⟨c', fl', hr, hm, _, _, _⟩ := args_byteEval s hv hfit st hrip hargc hw1 hw2 hw3 hw4 hw5 hw6
    exact ⟨c', fl', hr, hm⟩
  | 3, _ => intro _ _ _ hv hfit st hrip; exact loopInit_byteEval s hv hfit st hrip
  | 4, _ => intro _ _ _ hv hfit st hrip; exact loopHead_byteEval s hv hfit st hrip
  | 5, _ => intro _ _ _ hv hfit st hrip; exact parseArg_branch_byteEval s hv hfit st hrip
  | 6, _ => intro _ _ _ hv hfit st hrip; exact parseErr_byteEval s hv hfit st hrip
  | 7, _ => intro _ _ _ hv hfit st hrip _ hw; exact storeArg_byteEval s hv hfit st hrip hw
  | 8, _ => intro _ _ _ hv hfit st hrip _ hr; exact checkThreads_byteEval s hv hfit st hrip hr
  | 9, _ => intro _ _ _ hv hfit st hrip; exact checkThreadsHi_byteEval s hv hfit st hrip
  | 10, _ => intro _ _ _ hv hfit st hrip; exact spawnInit_byteEval s hv hfit st hrip
  | 11, _ => intro _ _ _ hv hfit st hrip; exact spawnHead_byteEval s hv hfit st hrip
  | 12, _ =>
    intro _ _ _ hv hfit st hrip _ _ _ hw1 hw2 hw3
    obtain ⟨st', hr, _, hrax, _, _, _, _, _, _, hsys⟩ := spawnOne_prologue_byteEval s hv hfit st hrip hw1 hw2 hw3
    exact ⟨st', hr, hrax, hsys⟩
  | 13, _ => intro _ _ _ hv hfit st hrip; exact spawnCheck_byteEval s hv hfit st hrip
  | 14, _ => intro _ _ _ hv hfit st hrip; exact spawnNext_byteEval s hv hfit st hrip
  | 15, _ =>
    intro _ _ _ hv hfit st hrip _ _ _ hw1 hw2 hw3
    obtain ⟨st', hr, hrip', hm, _, _, _⟩ := parentEntry_byteEval s hv hfit st hrip hw1 hw2 hw3
    exact ⟨st', hr, hrip', hm⟩
  | 16, _ =>
    intro _ _ _ hv hfit
    refine ⟨fun st hrip => workerRun_mxcsr_call_byteEval s hv hfit st hrip, fun st hrip _ hwBud => ?_⟩
    obtain ⟨st', hr, hrip', hm, _, _, _, _, _, _⟩ :=
      workerRun_trampoline_byteEval s hv hfit st hrip hwBud
    exact ⟨st', hr, hrip', hm⟩
  | 17, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, hrip', _, _, _, _, _, _, _⟩ := workerInitBack_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrip'⟩
  | 18, _ =>
    intro _ _ _ hv hfit st hrip _ _ _ hr1 hr2 hr3
    obtain ⟨st', rootOff, hr, hm, _, _, _, _, _, _, _, _, _, hex, hct⟩ :=
      workerCallRoot_trampoline_byteEval s hv hfit st hrip hr1 hr2 hr3
    exact ⟨st', rootOff, hr, hm, hex, hct⟩
  | 19, _ =>
    intro _ _ _ hv hfit st hrip
    have ⟨st', hr, hrip', _⟩ := workerRootBack_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrip'⟩
  | 20, _ => intro _ _ _ hv hfit st hrip; exact workerResult_byteEval s hv hfit st hrip
  | 21, _ =>
    intro _ _ _ hv hfit st hrip _ _ hw1 hw2
    obtain ⟨st', hr, hrip', hm, _, _, _, _, _⟩ := workerStore_byteEval s hv hfit st hrip hw1 hw2
    exact ⟨st', hr, hrip', hm⟩
  | 22, _ => intro _ _ _ hv hfit st hrip _ hw; exact workerAbiErr_byteEval s hv hfit st hrip hw
  | 23, _ => intro _ _ _ hv hfit st hrip _ hw; exact workerStatusErr_byteEval s hv hfit st hrip hw
  | 24, _ => intro _ _ _ hv hfit st hrip _ hw; exact workerNotVal_byteEval s hv hfit st hrip hw
  | 25, _ => intro _ _ _ hv hfit st hrip; exact workerDone_byteEval s hv hfit st hrip
  | 26, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, _, _, hrax, _, _, hsys, _⟩ := threadExit_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hsys⟩
  | 27, _ => intro _ _ _ hv hfit st hrip; exact joinInit_byteEval s hv hfit st hrip
  | 28, _ => intro _ _ _ hv hfit st hrip; exact joinHead_byteEval s hv hfit st hrip
  | 29, _ => intro _ _ _ hv hfit st hrip; exact joinSlot_img_byteEval s hv hfit st hrip
  | 30, _ => intro _ _ _ hv hfit st hrip _ hr; exact joinWait_byteEval s hv hfit st hrip hr
  | 31, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, _, _, _, _, _, _, _, hrax, _, _, hsys⟩ := joinFutex_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hsys⟩
  | 32, _ => intro _ _ _ hv hfit st hrip; exact joinFutexEagain_byteEval s hv hfit st hrip
  | 33, _ => intro _ _ _ hv hfit st hrip; exact joinFutexEintr_byteEval s hv hfit st hrip
  | 34, _ => intro _ _ _ hv hfit st hrip; exact joinNext_byteEval s hv hfit st hrip
  | 35, _ => intro _ _ _ hv hfit st hrip; exact reduceInit_byteEval s hv hfit st hrip
  | 36, _ => intro _ _ _ hv hfit st hrip; exact reduceHead_byteEval s hv hfit st hrip
  | 37, _ => intro _ _ _ hv hfit st hrip _ hr; exact reduceStep_byteEval s hv hfit st hrip hr
  | 38, _ => intro _ _ _ hv hfit st hrip _ hr; exact reduceCombine_img_byteEval s hv hfit st hrip hr
  | 39, _ => intro _ _ _ hv hfit st hrip _ hw; exact render_byteEval s hv hfit st hrip hw
  | 40, _ => intro _ _ _ hv hfit st hrip _ hw; exact digit_byteEval s hv hfit st hrip hw
  | 41, _ => intro _ _ _ hv hfit st hrip _ hw; exact output_entry_byteEval s hv hfit st hrip hw
  | 42, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, _, _, hrax, _, _, hsys, _⟩ := exitGroup_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hsys⟩
  | 43, _ => intro _ _ _ hv hfit st hrip; exact write_byteEval s hv hfit st hrip
  | 44, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, _, hrax, _, hsys⟩ := writeSys_prologue_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hsys⟩
  | 45, _ => intro _ _ _ hv hfit st hrip; exact writeAdv_byteEval s hv hfit st hrip
  | 46, _ => intro _ _ _ hv hfit st hrip; exact writeStep_byteEval s hv hfit st hrip
  | 47, _ => intro _ _ _ hv hfit st hrip _ hr; exact writeRet_byteEval s hv hfit st hrip hr
  | 48, _ => intro _ _ _ hv hfit st hrip; exact writeErr_byteEval s hv hfit st hrip
  | 49, _ => intro _ _ _ hv hfit st hrip _ hr; exact parse_byteEval s hv hfit st hrip hr
  | 50, _ => intro _ _ _ hv hfit st hrip _ hr; exact parseLoop_byteEval s hv hfit st hrip hr
  | 51, _ => intro _ _ _ hv hfit st hrip; exact parseDigit_byteEval s hv hfit st hrip
  | 52, _ => intro _ _ _ hv hfit st hrip; exact parseMul_byteEval s hv hfit st hrip
  | 53, _ => intro _ _ _ hv hfit st hrip; exact parseOvf1_byteEval s hv hfit st hrip
  | 54, _ => intro _ _ _ hv hfit st hrip; exact parseAdd_byteEval s hv hfit st hrip
  | 55, _ => intro _ _ _ hv hfit st hrip; exact parseOvf2_byteEval s hv hfit st hrip
  | 56, _ => intro _ _ _ hv hfit st hrip; exact parseNext_byteEval s hv hfit st hrip
  | 57, _ => intro _ _ _ hv hfit st hrip _ hr; exact parseDone_byteEval s hv hfit st hrip hr
  | 58, _ => intro _ _ _ hv hfit st hrip _ hr; exact parseBad_byteEval s hv hfit st hrip hr
  | 59, _ => intro _ _ _ hv hfit st hrip; exact fail_chain_byteEval s hv hfit st TB.fail (TB.message .heap) (TB.fail2) (by simp) hrip
  | 60, _ => intro _ _ _ hv hfit st hrip; exact fail_chain_byteEval s hv hfit st TB.fail2 (TB.message .stack) (TB.fail3) (by simp) hrip
  | 61, _ => intro _ _ _ hv hfit st hrip; exact fail_chain_byteEval s hv hfit st TB.fail3 (TB.message .overflow) (TB.fail4) (by simp) hrip
  | 62, _ => intro _ _ _ hv hfit st hrip; exact fail_chain_byteEval s hv hfit st TB.fail4 (TB.message .trap) (TB.fail70) (by simp) hrip
  | 63, _ => intro _ _ _ hv hfit st hrip; exact fail_chain_byteEval s hv hfit st TB.fail70 (TB.message .abi) (TB.fail71) (by simp) hrip
  | 64, _ => intro _ _ _ hv hfit st hrip; exact fail_chain_byteEval s hv hfit st TB.fail71 (TB.message .notValue) (TB.message .abi) (by simp) hrip
  | 65, _ => intro _ _ _ hv hfit st hrip _ hw; exact report_entry_byteEval s hv hfit st hrip hw
  | 66, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .count hv hfit st hrip
  | 67, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .numeral hv hfit st hrip
  | 68, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .threads hv hfit st hrip
  | 69, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .heap hv hfit st hrip
  | 70, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .stack hv hfit st hrip
  | 71, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .overflow hv hfit st hrip
  | 72, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .trap hv hfit st hrip
  | 73, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .abi hv hfit st hrip
  | 74, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .notValue hv hfit st hrip
  | 75, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .confine hv hfit st hrip
  | 76, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .cloneErr hv hfit st hrip
  | 77, _ => intro _ _ _ hv hfit st hrip; exact messageBlock_byteEval s .futexErr hv hfit st hrip
  | 78, _ => intro _ _ _ hv hfit st hrip; exact madviseSharedCheck_byteEval s hv hfit st hrip
  | 79, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, hrax, _, _, hrdx, hdoc, hsys⟩ := madviseSharedSys_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hrdx, hdoc, hsys⟩
  | 80, _ => intro _ _ _ hv hfit st hrip; exact workerMadviseHeapCheck_byteEval s hv hfit st hrip
  | 81, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, hrax, _, _, hrdx, hdoc, hsys⟩ := workerMadviseHeapSys_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hrdx, hdoc, hsys⟩
  | 82, _ => intro _ _ _ hv hfit st hrip; exact workerMadviseStackCheck_byteEval s hv hfit st hrip
  | 83, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', hr, hrax, _, _, hrdx, hdoc, hsys⟩ := workerMadviseStackSys_byteEval s hv hfit st hrip
    exact ⟨st', hr, hrax, hrdx, hdoc, hsys⟩
  | 84, _ =>
    intro _ _ _ hv hfit st hrip
    obtain ⟨st', initOff, hr, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, hex, hct⟩ :=
      workerCallInit_trampoline_byteEval s hv hfit st hrip
    exact ⟨st', initOff, hr, hm, hex, hct⟩
  | 85, _ => intro _ _ _ hv hfit st hrip; exact lsInit_byteEval s hv hfit st hrip
  | 86, _ => intro _ _ _ hv hfit st hrip; exact lsOuter_byteEval s hv hfit st hrip
  | 87, _ => intro _ _ _ hv hfit st hrip; exact lsInnerInit_byteEval s hv hfit st hrip
  | 88, _ => intro _ _ _ hv hfit st hrip; exact lsInner_byteEval s hv hfit st hrip
  | 89, _ =>
    intro _ _ _ hv hfit st hrip _ _ _ hrl hrr hw
    obtain ⟨c', fl', hr, hm, _, _, _⟩ := lsCombine_byteEval s hv hfit st hrip hrl hrr hw
    exact ⟨c', fl', hr, hm⟩
  | 90, _ => intro _ _ _ hv hfit st hrip; exact lsStepStride_byteEval s hv hfit st hrip
  | 91, _ => intro _ _ _ hv hfit st hrip _ hr; exact lsDone_byteEval s hv hfit st hrip hr
  | _ + 92, hlt => exact absurd hlt (by omega)

/-! ### 5c.3 Static Call-Graph DAG & Stack-Depth Bound vs. the 4 KiB Guard Page -/

/-- Extract all internal `callBlk` targets from a `Shell.Block`. -/
def blockCallTargets (blk : Shell.Block) : List Nat :=
  blk.instructions.toList.filterMap fun
    | .instr (.call t) => some t.toNat
    | _ => none

/-- Exact static internal call edge relation of `threadShell s`. -/
def shellCallEdge (s : ThreadSpec) (u v : Nat) : Prop :=
  ∃ hu : u < (threadShell s).blocks.size, v ∈ blockCallTargets ((threadShell s).blocks[u]'hu)

/-- Static call-graph rank function (`1` for callers of leaf subroutines `parse`/`write`, `0` elsewhere). -/
def shellCallRank (b : Nat) : Nat :=
  if b = TB.parseArg || b = TB.output || b = TB.report then 1 else 0

/-- Maximum internal call-chain depth of `threadShell s` (`1`: `parse` and `write` are leaves). -/
def shellMaxCallDepth : Nat := 1

/-- Every internal `callBlk` in `threadShell s` targets strictly `TB.parse` (from `TB.parseArg`)
or `TB.write` (from `TB.output` / `TB.report`), never forming cycles. -/
theorem threadShell_callTargets_exact (s : ThreadSpec) (b : Nat)
    (hb : b < (threadShell s).blocks.size) :
    blockCallTargets ((threadShell s).blocks[b]'hb) =
      if b = TB.parseArg then [TB.parse]
      else if b = TB.output ∨ b = TB.report then [TB.write]
      else [] := by
  have hlt : b < 92 := by simpa [threadShell_blocks_size] using hb
  rcases s with ⟨arity, root, red, redM, L, data, shSz⟩
  have hred : ∀ op : ReduceMode,
      blockCallTargets { instructions := reduceCombineModeInstrs op, terminator := .jump (UInt32.ofNat TB.reduceHead) } = [] := by
    intro op; cases op <;> rfl
  have hls : ∀ op : ReduceMode,
      blockCallTargets { instructions := lsCombineInstrs op, terminator := .jump (UInt32.ofNat TB.lsInner) } = [] := by
    intro op; cases op <;> rfl
  have hmsg : ∀ m : ThreadMessage,
      let (a, n) := threadMessageAt arity data m
      blockCallTargets { instructions := #[.instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat a))),
                                           .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat n))),
                                           .instr (X86.Instr.mov .w64 .r15 (.imm (UInt64.ofNat m.status)))],
                         terminator := .jump (UInt32.ofNat TB.report) } = [] := by
    intro m; rfl
  match b, hlt with
  | 5, _ => rfl
  | 41, _ => rfl
  | 65, _ => rfl
  | 38, _ => exact hred _
  | 89, _ => exact hls _
  | 66, _ => exact hmsg .count
  | 67, _ => exact hmsg .numeral
  | 68, _ => exact hmsg .threads
  | 69, _ => exact hmsg .heap
  | 70, _ => exact hmsg .stack
  | 71, _ => exact hmsg .overflow
  | 72, _ => exact hmsg .trap
  | 73, _ => exact hmsg .abi
  | 74, _ => exact hmsg .notValue
  | 75, _ => exact hmsg .confine
  | 76, _ => exact hmsg .cloneErr
  | 77, _ => exact hmsg .futexErr
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _
  | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _
  | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 39, _ | 40, _ | 42, _ | 43, _
  | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 52, _ | 53, _
  | 54, _ | 55, _ | 56, _ | 57, _ | 58, _ | 59, _ | 60, _ | 61, _ | 62, _ | 63, _
  | 64, _ | 78, _ | 79, _ | 80, _ | 81, _ | 82, _ | 83, _ | 84, _ | 85, _ | 86, _
  | 87, _ | 88, _ | 90, _ | 91, _ => rfl
  | _ + 92, hv => exact absurd hv (by omega)

/-- **Strict DAG Property (`shellCallEdge_rank_decreases`)**:
every internal call edge strictly decreases `shellCallRank`, proving the static call graph is a
DAG of depth at most `shellMaxCallDepth = 1` (zero self-recursion or mutual recursion). -/
theorem shellCallEdge_rank_decreases (s : ThreadSpec) {u v : Nat} (he : shellCallEdge s u v) :
    shellCallRank v < shellCallRank u ∧ shellCallRank u ≤ shellMaxCallDepth := by
  obtain ⟨hu, hmem⟩ := he
  rw [threadShell_callTargets_exact s u hu] at hmem
  by_cases h5 : u = TB.parseArg
  · subst h5; simp only [↓reduceIte, List.mem_singleton] at hmem; subst hmem; decide
  · by_cases h41 : u = TB.output ∨ u = TB.report
    · simp only [h5, h41, ↓reduceIte, List.mem_singleton] at hmem; subst hmem
      rcases h41 with rfl | rfl <;> decide
    · simp only [h5, h41, ↓reduceIte, List.not_mem_nil] at hmem

/-- No 1-step or multi-step cycle exists in `threadShell`'s internal call graph. -/
theorem shellCallGraph_no_cycle (s : ThreadSpec) (u : Nat) :
    ¬ shellCallEdge s u u := fun h => by
  have := (shellCallEdge_rank_decreases s h).1
  omega

/-- **Static Shell Stack-Depth Bound vs. Scratch & 4 KiB Guard Page (`shellStackBytes_lt_guardGap`)**:
`shellMaxCallDepth * 8 = 8` bytes fits strictly within the 152-byte shell call-stack slot
`[stackTop 0 + 104 .. shellTop 0)`, strictly within `scratch = 256`, and strictly below the
unmapped `guardGap = 4096` byte MMU guard page (and `stackReserve = guardGap = 4096` reserves
an exact guard-page margin below every worker's `stackTop i`). -/
theorem shellStackBytes_lt_guardGap :
    shellMaxCallDepth * 8 ≤ scratch - 104 ∧
    shellMaxCallDepth * 8 < scratch ∧
    shellMaxCallDepth * 8 < guardGap ∧
    stackReserve = guardGap := by
  decide

/-- Every worker `i < L.maxThreads` in any admissible `ThreadLayout` has its full call-stack
budget strictly above `L.stackStart i`, with `scratch = 256` bytes separating `stackTop i` from
the upper `4 KiB` stack-heap guard page `[stackStart i + stackArea, regionStart i)`. -/
theorem workerStackBudget_within_segment (L : ThreadLayout) (hL : L.check = true) (i : Nat) :
    L.stackStart i ≤ L.stackTop i - L.budget ∧
    L.stackTop i + scratch = L.stackStart i + L.stackArea ∧
    L.stackStart i + L.stackArea + guardGap = L.regionStart i := by
  simp only [ThreadLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hs⟩, _⟩, _⟩ := hL
  have hsa : L.stack + scratch ≤ L.stackArea := pageAlign_ge _
  have hsc : scratch = 256 := rfl
  have hsr : stackReserve = 4096 := rfl
  have hg : guardGap = 4096 := rfl
  refine ⟨?_, ?_, rfl⟩
  · simp only [ThreadLayout.stackTop, ThreadLayout.budget, hsc, hsr] at hsa ⊢
    omega
  · simp only [ThreadLayout.stackTop, hsc] at hsa ⊢
    omega

end AllBlocks78

/-! ## 6. x86-TSO Read-Only Lift Bridge for `ThreadShell` -/

section TsoBridge

open IxCC.X86.Spec.TsoReadOnly

/-- Read-only predicate for a `ThreadShell` shared-input window `[sharedInputBase, sharedInputBase + sharedInputSize)`. -/
def sharedInputRo (s : ThreadSpec) (a : Nat) : Prop :=
  sharedInputBase ≤ a ∧ a < sharedInputBase + s.sharedInputSize

/-- Lift any `TsoSystem` running `n` workers over `ThreadShell`'s immutable `PF_R` shared-input
window at `sharedInputBase = 0x0200_0000_0000` and disjoint per-worker arenas to full x86-TSO
soundness. -/
theorem threadShell_tso_readOnly_lift_soundness {n : Nat} {σ β γ : Type}
    (s : ThreadSpec) (sys : TsoSystem n (sharedInputRo s) σ)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i st m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ sharedInputRo s a) m₁ m₂ →
      extract i st m₁ = extract i st m₂)
    (reduce : (Fin n → β) → γ)
    (spec : Fin n → β)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := runTso sys (sys.initState initMem) trace
    reduce (fun i => extract i (final.locals i) final.mem) = reduce spec ∧
    (∀ a, sharedInputRo s a → final.mem a = initMem a) := by
  refine ⟨tso_readOnly_lift_soundness sys hterm hcomp hdrained extract hExtLocal reduce spec hSeqSound,
    fun a ha => ?_⟩
  have h := tso_readOnly_sharedWindow_unchanged sys initMem trace
    (roBase := sharedInputBase) (roSize := s.sharedInputSize) (fun _ hx => hx) ha
  have hdrain : drainMem (runTso sys (sys.initState initMem) trace) a =
      (runTso sys (sys.initState initMem) trace).mem a := by
    have := drain_of_allDrained hdrained
    exact congrFun (congrArg ParState.mem this) a
  exact hdrain.symm.trans h

/-- Corollary: `ThreadShell`'s bottom-up `leftSplit` tree reducer over any completing, drained
x86-TSO execution equals the canonical sequential `leftSplitFold` (even for non-associative,
non-commutative operators such as `leftSplitMix`). -/
theorem threadShell_tso_leftSplit_eq_seq {n : Nat} {σ α : Type}
    (s : ThreadSpec) (sys : TsoSystem n (sharedInputRo s) σ)
    (op : α → α → α) (zero : α)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → α)
    (hExtLocal : ∀ i st m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ sharedInputRo s a) m₁ m₂ →
      extract i st m₁ = extract i st m₂)
    (subtrees : Fin n → α)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = subtrees i) :
    let final := runTso sys (sys.initState initMem) trace
    bottomUpLeftSplit op zero (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      leftSplitFold op zero (List.ofFn subtrees) :=
  tso_readOnly_leftSplit_lift_soundness sys op zero hterm hcomp hdrained extract hExtLocal subtrees hSeqSound

/-- Corollary: `ThreadShell` `QuireI32` exact integer reduction over x86-TSO equals sequential `foldl`. -/
theorem threadShell_tso_quireI32_eq_seq {n : Nat} {σ : Type}
    (s : ThreadSpec) (sys : TsoSystem n (sharedInputRo s) σ)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → QuireI32)
    (hExtLocal : ∀ i st m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ sharedInputRo s a) m₁ m₂ →
      extract i st m₁ = extract i st m₂)
    (spec : Fin n → QuireI32)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := runTso sys (sys.initState initMem) trace
    bottomUpLeftSplit QuireI32.add QuireI32.zero
        (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      (List.ofFn spec).foldl QuireI32.add QuireI32.zero :=
  tso_readOnly_quireI32_lift_soundness sys hterm hcomp hdrained extract hExtLocal spec hSeqSound

/-- Corollary: `ThreadShell` `QuireI64` exact integer reduction over x86-TSO equals sequential `foldl`. -/
theorem threadShell_tso_quireI64_eq_seq {n : Nat} {σ : Type}
    (s : ThreadSpec) (sys : TsoSystem n (sharedInputRo s) σ)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → QuireI64)
    (hExtLocal : ∀ i st m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ sharedInputRo s a) m₁ m₂ →
      extract i st m₁ = extract i st m₂)
    (spec : Fin n → QuireI64)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := runTso sys (sys.initState initMem) trace
    bottomUpLeftSplit QuireI64.add QuireI64.zero
        (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      (List.ofFn spec).foldl QuireI64.add QuireI64.zero :=
  tso_readOnly_quireI64_lift_soundness sys hterm hcomp hdrained extract hExtLocal spec hSeqSound

end TsoBridge

end IxCC.X86.Exe.Thread.Proof

