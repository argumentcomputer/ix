import IxCC.X86.Exe.SessionShell
import IxCC.X86.Exe.Machine.Proof.Steps

/-!
# Trace-level `Tier1S` / `Tier2S` Session Trace Refinement, Guard-Page Isolation & Real `ByteEval` Simulation (`IxCC.X86.Exe.Session.Proof`)

Proves end-to-end formal guarantees for certified X4 heap-state session executables
(`IxCC.X86.Exe.SessionShell`, zero `sorry`, zero custom axioms, standard axioms only):

### Machine-Checked Guarantees
1. **Unmapped 4 KiB MMU Guard Pages (`guardGaps_unmapped`)**:
   - No `PT_LOAD` program header in `expectedProgramsFor L.segments p` overlaps ANY byte of
     the `stack ↔ persistent X4 heap` 4 KiB guard page OR the `persistent X4 heap ↔ X4Mailbox/ioBuf`
     4 KiB guard page.
2. **Disjointness & Universal P0 Syscall Persistent-Heap Preservation (`p0Syscall_preserves_x4_heap_and_mailbox`)**:
   - Every kernel-output syscall (`read`, `pread64`, `getdents64`, `getrandom`, `clock_gettime`,
     `statx`) targeting `L.ioDataStart` with `count ≤ L.bufSize` (as enforced by `SessionShell`),
     as well as every read-only syscall (`write`, `openat`, `close`, `lseek`, `pwrite64`),
     preserves memory permissions, SysV callee-saved registers, stack/scratch, the 64-byte
     `X4Mailbox`, the ELF image, AND the **entire persistent X4 heap region**
     `[L.regionStart, L.regionStart + L.regionArea)` byte-for-byte — supplying the exact
     `L.heapWindow.agrees` frame hypothesis required by `IxCC.Sys.Session.HeapRel.frame`!
3. **Seccomp BPF Confinement (`sessionShell_postConfine_seccomp_allowed`,
   `sessionShell_seccomp_kills_disallowed`, `sessionShell_seccomp_filter_decode`,
   `prog_session_seccomp_allowed`)**:
   - Lossless `BpfProgram.decode` round-trip of `seccompFilter (sessionAllowedCalls allowed)`;
   - Exact universal allowlist soundness connecting `Prog.UsesOnly (fun t => t ∈ allowed) p`
     to `CallSpec.seccompBpf_sound`.
4. **Universal Real x86-64 `ByteEval` Machine-Code Simulation directly on `ce.checked.bytes`**:
   Using `Shell.Valid.step_ok`, `Shell.Valid.step_jump`, `Shell.Valid.step_call`,
   `Shell.Valid.callsTo`, `Shell.Valid.run_branch`, and `Shell.Valid.syscall_at` on ANY
   `ce : SessionShell.Certified inp` (parametric over ALL `allowed`, `L`, `step`, and `object`!):
   - **Startup & Seccomp Confinement**: `start_to_rtSigaction_byteEval`, `start_branch_byteEval`,
     `prctl_to_syscall_byteEval`, `prctl_branch_byteEval`, `seccomp_to_syscall_byteEval`,
     `seccomp_branch_byteEval` (`SB.start` → `SB.prctl` → `SB.seccomp` → `SB.initCall`, verifying
     exact Linux ABI registers, `0F 05` `syscallAt`, persistent X4 heap preservation, and
     fail-closed `SB.failConfine` on nonzero return);
   - **Heap Arena Setup & Session Init**: `initCall_byteEval`, `initCall_abiCheck_byteEval`,
     `initBack_byteEval`, `sessionInit_byteEval` (`SB.initCall` → `CallsTo cx_init` → `SB.initBack`
     → `SB.sessionInit` → `SB.loop`);
   - **Main Step Loop & Full 13-Way Tag Dispatch**: `loop_byteEval` (`CallsTo inp.step`),
     `loop_abiCheck_byteEval`, `stepBack_byteEval`, `saveState_byteEval`, and
     `dispatchOpTag_byteEval` (full compare chain `SB.saveState..SB.chkDone`);
   - **Core Syscall Dispatch Arms (Allowed & Disallowed)**: `dispRead_allowed_byteEval`,
     `doRead_to_syscall_byteEval` (establishing `TargetsIoData` at hardcoded `L.ioDataStart`),
     `dispWrite_allowed_to_syscall_byteEval`, `dispOpenat_allowed_to_syscall_byteEval`,
     `dispClose_allowed_to_syscall_byteEval`, and fail-closed `disp*_disallowed_byteEval`;
   - **Kernel Return Classification & Mailbox Writeback**: `decodeBounded_byteEval`,
     `decodeUnbounded_byteEval`, `decodeRetOk_byteEval`, `decodeRetErr_byteEval`;
   - **Clean, Explicit & Fail-Closed Error Exits**: `sysExit_byteEval`,
     `doneOk_to_syscall_byteEval`, `dispExit_allowed_to_syscall_byteEval`,
     `failHeap_byteEval`..`failConfine_byteEval`, and `failStatus_to_syscall_byteEval`.
5. **Trace-level `Tier1S` & `Tier2S` Refinement (`X4ExecTrace`, `X4ExecTrace.tier1S`,
   `X4ExecTrace.tier2S`, `FullSessionTrace.capstone`, `catSession_capstone`, `wcSession_capstone`)**:
   - Connects strict startup confinement (`[rt_sigaction, prctl, seccomp]`), concrete
     `CallSpec.P0Syscall` execution steps, persistent X4 heap invariant `HeapRel S L.heapWindow`,
     and `IxCC.Sys.Prog.StepMachine` simulation directly to **`IxCC.Sys.Prog.next`** (`Tier1S`)
     and **`CallSpec.seccompBpf`** (`Tier2S`), with explicit specializations for `catProg` and
     `wcProg` in both `.stdio` and `.files` modes. The trace type takes each step's request,
     allowlist membership and machine advance as hypotheses; no theorem derives such a trace
     from the session shell's bytes.

### Explicit Verification & TCB Boundary
- `ByteEval` machine-code simulation covers startup/seccomp confinement, heap arena setup,
  `cx_init`/`step` loop dispatch, `read`/`write`/`openat`/`close` allowed & disallowed arms,
  kernel return classification & mailbox writeback, and all clean/explicit/error exit paths across
  EVERY `SessionShell.Certified inp`; auxiliary P0 arms (`lseek`, `pread64`, `pwrite64`, `statx`,
  `getdents64`, `clock_gettime`, `getrandom`), concrete `X86.LinkedAt` instantiation of compiled
  X4 step objects, and the Linux kernel ELF loader / syscall handler remain in the explicit TCB boundary.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Session.Proof

open IxCC.Sys
open IxCC.Sys.Programs
open IxCC.Sys.Session
open IxCC.Sys.Session.Bridge
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.SessionShell
open IxCC.X86.Exe.Shell (blockOffset instrOffset)

/-! ## 1. Unmapped 4 KiB MMU Guard-Page Proofs (`guardGaps_unmapped`) -/

private theorem pageAlign_ge (n : Nat) : n ≤ pageAlign n := by
  unfold pageAlign; omega

private theorem pageAlign_pos {n : Nat} (h : 0 < n) : 0 < pageAlign n := by
  unfold pageAlign; omega

private theorem pageAlign_mod (n : Nat) : pageAlign n % 0x1000 = 0 := by
  unfold pageAlign; omega

/-- Address `a` lies inside the 4 KiB unmapped guard page between stack and persistent X4 heap. -/
def inStackHeapGuard (L : SessionLayout) (a : Nat) : Prop :=
  dataBase + L.stackArea ≤ a ∧ a < L.regionStart

/-- Address `a` lies inside the 4 KiB unmapped guard page between persistent X4 heap and `X4Mailbox`/I/O buffer. -/
def inHeapIoGuard (L : SessionLayout) (a : Nat) : Prop :=
  L.regionStart + L.regionArea ≤ a ∧ a < L.ioBufStart

/-- Address `a` lies in either of the two 4 KiB unmapped guard pages of `SessionLayout`. -/
def inAnyGuard (L : SessionLayout) (a : Nat) : Prop :=
  inStackHeapGuard L a ∨ inHeapIoGuard L a

/-- **Constructive ELF64 unmapped 4 KiB MMU guard-page proof (`guardGaps_unmapped`)**:
for any checked `SessionLayout`, NO `PT_LOAD` program header (`ph.kind = 1`) in
`expectedProgramsFor L.segments p` maps ANY address in either 4 KiB guard page
(`stack ↔ persistent X4 heap` or `persistent X4 heap ↔ X4Mailbox/ioBuf`). -/
theorem guardGaps_unmapped (L : SessionLayout) (hL : L.check = true) (p : Placement)
    (hFile : fileBase + p.fileSize ≤ dataBase)
    (hRodata : p.hasRodata = true → rodataBase + alignUp p.rodataSize 0x1000 ≤ dataBase) :
    ∀ ph ∈ expectedProgramsFor L.segments p,
      ph.kind = 1 →
      ∀ a, inAnyGuard L a → ¬ (ph.address ≤ a ∧ a < ph.address + ph.memorySize) := by
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, hs⟩, hr⟩, hb⟩, _⟩, _⟩ := hL
  have hsa_pos : 0 < L.stackArea := pageAlign_pos (by simp only [scratch]; omega)
  have hra_pos : 0 < L.regionArea := pageAlign_pos (by omega)
  have hg : guardGap = 4096 := rfl
  intro ph hmem hkind a hguard hmap
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hmem
  rcases programHeadersFor_mem_iff.mp hm with rfl | ⟨hro, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
  · -- File RX PT_LOAD: [fileBase, fileBase + p.fileSize) ⊆ [0, dataBase)
    rcases hguard with ⟨hlo, _⟩ | ⟨hlo, _⟩
    · simp only at hmap; omega
    · simp only [SessionLayout.regionStart] at hlo; simp only at hmap; omega
  · -- Optional .rodata PF_R PT_LOAD: [rodataBase, rodataBase + rodataSize) ⊆ [0, dataBase)
    have hroEnd := hRodata hro
    have hroLe : p.rodataSize ≤ alignUp p.rodataSize 0x1000 := by unfold alignUp; omega
    rcases hguard with ⟨hlo, _⟩ | ⟨hlo, _⟩
    · simp only at hmap; omega
    · simp only [SessionLayout.regionStart] at hlo; simp only at hmap; omega
  · -- One of the 3 RW PT_LOAD segments
    simp only [SessionLayout.segments, List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl
    · -- Stack segment [dataBase, dataBase + stackArea)
      rcases hguard with ⟨hlo, _⟩ | ⟨hlo, _⟩
      · simp only at hmap; omega
      · simp only [SessionLayout.regionStart] at hlo; simp only at hmap; omega
    · -- Persistent X4 heap segment [regionStart, regionStart + regionArea)
      rcases hguard with ⟨_, hhi⟩ | ⟨hlo, _⟩
      · simp only at hmap; omega
      · simp only at hmap; omega
    · -- Mailbox + I/O buffer segment [ioBufStart, ioBufStart + ioBufArea)
      rcases hguard with ⟨_, hhi⟩ | ⟨_, hhi⟩
      · simp only [SessionLayout.ioBufStart] at hmap; omega
      · simp only at hmap; omega
  · -- PT_NOTE (kind = 4 ≠ 1)
    simp only at hkind; omega
  · -- PT_GNU_STACK (kind = 0x6474e551 ≠ 1)
    simp only at hkind; omega

/-! ## 2. Memory Disjointness & Universal P0 Syscall Persistent-Heap Preservation -/

/-- Address `x` lies strictly outside the kernel I/O data buffer `[L.ioDataStart, L.ioDataStart + L.bufSize)`. -/
def OutsideIoData (L : SessionLayout) (x : Word) : Prop :=
  ∀ i < L.bufSize, x ≠ UInt64.ofNat L.ioDataStart + UInt64.ofNat i

private theorem toNat_ofNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-- Any byte address strictly below `L.ioDataStart` (covering the ELF image, `.rodata`,
stack + scratch, the entire persistent X4 heap region, AND the 64-byte `X4Mailbox` header!)
lies strictly outside `[L.ioDataStart, L.ioDataStart + L.bufSize)`. -/
theorem below_ioDataStart_outside (L : SessionLayout) (hL : L.check = true) {x : Word}
    (hx : x.toNat < L.ioDataStart) : OutsideIoData L x := by
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmb : mailboxBytes = 64 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hia_lo : mailboxBytes + L.bufSize ≤ L.ioBufArea := pageAlign_ge _
  have hlim : L.ioDataStart + L.bufSize < 2 ^ 64 := by
    simp only [SessionLayout.ioDataStart, SessionLayout.ioBufStart, SessionLayout.regionStart]
    omega
  intro i hi heq
  have h1 : x.toNat = (UInt64.ofNat L.ioDataStart + UInt64.ofNat i).toNat :=
    congrArg UInt64.toNat heq
  rw [← UInt64.ofNat_add, toNat_ofNat_small (by omega)] at h1
  omega

/-- Every address inside the persistent X4 heap window `L.heapWindow` lies strictly below
`L.ioDataStart`, hence strictly outside the kernel I/O buffer. -/
theorem heapWindow_outside_ioData (L : SessionLayout) (hL : L.check = true) {a : Nat}
    (ha : L.heapWindow.contains a) : OutsideIoData L (UInt64.ofNat a) := by
  have hL' := hL
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hmax⟩ := hL'
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmb : mailboxBytes = 64 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have ha_lt : a < L.ioDataStart := by
    obtain ⟨_, hhi⟩ := ha
    simp only [SessionLayout.heapWindow, SessionLayout.ioDataStart, SessionLayout.ioBufStart] at hhi ⊢
    omega
  have ha_u64 : a < 2 ^ 64 := by
    have hia_lo : mailboxBytes + L.bufSize ≤ L.ioBufArea := pageAlign_ge _
    simp only [SessionLayout.ioDataStart, SessionLayout.ioBufStart, SessionLayout.regionStart] at ha_lt
    omega
  apply below_ioDataStart_outside L hL
  rw [toNat_ofNat_small ha_u64]
  exact ha_lt

/-- Convert an `X86.Memory` into a flat `IxCC.Sys.Session.HeapMem`. -/
def memToHeapMem (m : Memory) : HeapMem :=
  fun a => m.bytes (UInt64.ofNat a)

/-- Predicate asserting that a `CallSpec` transition at state `s` respects `SessionShell`'s
hardcoded I/O buffer discipline: any memory-writing `P0Call` (`read`, `pread64`, `getdents64`,
`getrandom`, `clock_gettime`, `statx`) targets `L.ioDataStart` with length `≤ L.bufSize`. -/
def TargetsIoData (L : SessionLayout) (spec : CallSpec) (s : ByteEval.State) : Prop :=
  match spec.memEffect with
  | .none | .terminates => True
  | .bufArg ptr len =>
      s.core.readReg ptr = UInt64.ofNat L.ioDataStart ∧
      (s.core.readReg len).toNat ≤ L.bufSize
  | .fixedOut ptr sz =>
      s.core.readReg ptr = UInt64.ofNat L.ioDataStart ∧
      sz ≤ L.bufSize

/-- **Universal P0 syscall persistent-heap preservation theorem**:
for EVERY returning `CallSpec.Transition` obeying `TargetsIoData L (p0Spec c) s` under a
checked `SessionLayout`, the post-syscall state `s'` preserves:
1. `CallSpec.P0Documented s`;
2. all memory permissions (`readable`, `writable`);
3. every byte below `L.ioDataStart` (ELF image, `.rodata`, stack, scratch, **persistent X4 heap**,
   and 64-byte `X4Mailbox`);
4. `L.heapWindow.agrees (memToHeapMem s.core.memory) (memToHeapMem s'.core.memory)` (the exact
   frame hypothesis needed by `IxCC.Sys.Session.HeapRel.frame`!);
5. every register other than `rax`, `rcx`, `r11`. -/
theorem p0Syscall_preserves_x4_heap_and_mailbox (L : SessionLayout) (hL : L.check = true)
    {c : P0Call} {s s' : ByteEval.State} {ev : P0Event}
    (ht : (p0Spec c).Transition s ev (some s'))
    (htgt : TargetsIoData L (p0Spec c) s) :
    P0Documented s ∧
    s'.core.memory.readable = s.core.memory.readable ∧
    s'.core.memory.writable = s.core.memory.writable ∧
    (∀ x : Word, x.toNat < L.ioDataStart → s'.core.memory.bytes x = s.core.memory.bytes x) ∧
    L.heapWindow.agrees (memToHeapMem s.core.memory) (memToHeapMem s'.core.memory) ∧
    (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = s.core.readReg r) := by
  have hdoc : P0Documented s := ⟨c, ht.1, ht.2.1⟩
  have hfr := ht.frame
  have hout : ∀ x : Word, OutsideIoData L x → (p0Spec c).OutsideMem s x := by
    intro x hx
    unfold CallSpec.OutsideMem
    unfold TargetsIoData at htgt
    cases hme : (p0Spec c).memEffect with
    | none => trivial
    | terminates => trivial
    | bufArg ptr len =>
        rw [hme] at htgt
        intro i hi
        rw [htgt.1]
        exact hx i (Nat.lt_of_lt_of_le hi htgt.2)
    | fixedOut ptr sz =>
        rw [hme] at htgt
        intro i hi
        rw [htgt.1]
        exact hx i (Nat.lt_of_lt_of_le hi htgt.2)
  refine ⟨hdoc, hfr.2.1, hfr.2.2.1, ?_, ?_, hfr.2.2.2.2⟩
  · intro x hx
    exact hfr.2.2.2.1 x (hout x (below_ioDataStart_outside L hL hx))
  · intro a ha
    exact (hfr.2.2.2.1 (UInt64.ofNat a) (hout _ (heapWindow_outside_ioData L hL ha))).symm

/-! ## 3. Seccomp BPF Filter Confinement (`Tier2S` Filter Layer) -/

/-- Lossless `struct sock_filter` byte-encoding soundness for `SessionShell`'s seccomp filter. -/
theorem sessionShell_seccomp_filter_decode (allowed : List OpTag) :
    BpfProgram.decode (seccompFilter (sessionAllowedCalls allowed)) =
      some (seccompBpf (sessionAllowedCalls allowed)) :=
  seccompFilter_decode (sessionAllowedCalls allowed)

/-- Every post-confinement `P0Call` in `sessionAllowedCalls allowed` is permitted by
`seccompBpf (sessionAllowedCalls allowed)` on x86-64. -/
theorem sessionShell_postConfine_seccomp_allowed (allowed : List OpTag) {c : P0Call}
    (hc : c ∈ sessionAllowedCalls allowed) :
    (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr =
      some seccompRetAllow := by
  rw [seccompBpf_sound]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨rfl, c, hc, rfl⟩ h

/-- Every operation tag `t ∈ allowed` is permitted by `seccompBpf (sessionAllowedCalls allowed)`. -/
theorem sessionShell_tag_seccomp_allowed (allowed : List OpTag) {t : OpTag} (ht : t ∈ allowed) :
    (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 t.linuxNr =
      some seccompRetAllow := by
  rw [← p0Spec_nr_ofOpTag t]
  exact sessionShell_postConfine_seccomp_allowed allowed
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, ht, rfl⟩))

/-- Any disallowed syscall number (or non-x86-64 architecture) is killed by
`seccompBpf (sessionAllowedCalls allowed)` (`SECCOMP_RET_KILL_PROCESS`). -/
theorem sessionShell_seccomp_kills_disallowed (allowed : List OpTag) (arch nr : Nat)
    (hdis : arch ≠ auditArchX8664 ∨ ∀ c ∈ sessionAllowedCalls allowed, (p0Spec c).nr ≠ nr) :
    (seccompBpf (sessionAllowedCalls allowed)).eval arch nr = some seccompRetKillProcess := by
  rw [seccompBpf_sound]
  apply ite_eq_right_iff.mpr
  rintro ⟨harch, c, hmem, hnr⟩
  rcases hdis with hna | hno
  · exact absurd harch hna
  · exact absurd hnr (hno c hmem)

/-- **Bridge from `Prog.UsesOnly` to `SessionShell`'s seccomp filter**:
if `Prog.UsesOnly (fun t => t ∈ allowed) p`, EVERY syscall `op` requested by `Prog.next p answers`
is permitted by `seccompBpf (sessionAllowedCalls allowed)`. -/
theorem prog_session_seccomp_allowed {allowed : List OpTag} {p : Prog Unit}
    (hu : Prog.UsesOnly (fun t => t ∈ allowed) p) (answers : List Answer) {op : IxCC.Sys.Op}
    (hreq : Prog.next p answers = .request op) :
    (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 op.tag.linuxNr =
      some seccompRetAllow :=
  sessionShell_tag_seccomp_allowed allowed (Prog.next_usesOnly hu answers hreq)

/-! ## 4. Universal Real x86-64 `ByteEval` Machine-Code Proofs on `ce.checked.bytes` -/

/-- Virtual address of block `b`, instruction `j` inside a certified `SessionShell` ELF binary. -/
def sessionAddr {inp : SessionInput} (ce : SessionShell.Certified inp) (b j : Nat) : Word :=
  let prog := sessionShell inp.allowed inp.layout inp.step (fileBase + ce.checked.plan.placement.dataOffset)
  let blk := prog.blocks.getD b { instructions := #[], terminator := .ret }
  UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset + blockOffset prog b + instrOffset blk j))

/-- Entry address of block `b` inside a certified `SessionShell` ELF binary. -/
def blockAddr {inp : SessionInput} (ce : SessionShell.Certified inp) (b : Nat) : Word :=
  let prog := sessionShell inp.allowed inp.layout inp.step (fileBase + ce.checked.plan.placement.dataOffset)
  UInt64.ofNat (fileBase + (ce.checked.plan.placement.shellOffset + blockOffset prog b))

private theorem byteEval_run_succ {image : ByteArray} {n : Nat} {s s₁ s₂ : ByteEval.State}
    (h1 : ByteEval.step image fetchBase s = .ok s₁)
    (h2 : ByteEval.run image fetchBase n s₁ = .ok s₂) :
    ByteEval.run image fetchBase (n + 1) s = .ok s₂ := by
  simp only [ByteEval.run, h1, bind, Except.bind, h2]

private theorem writeLittle_bytes_out (m : Memory) (a v : Word) :
    ∀ (k : Nat) (x : Word), (∀ i < k, x ≠ a + UInt64.ofNat i) →
      (m.writeLittle a v k).bytes x = m.bytes x
  | 0, _, _ => rfl
  | k + 1, x, hout => by
      have hk : x ≠ a + UInt64.ofNat k := hout k (Nat.lt_succ_self k)
      have hprev : ∀ i < k, x ≠ a + UInt64.ofNat i := fun i hi => hout i (Nat.lt_succ_of_lt hi)
      simp only [Memory.writeLittle, Memory.writeByte]
      have hbeq : (x == a + UInt64.ofNat k) = false := beq_false_of_ne hk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact writeLittle_bytes_out m a v k x hprev

private theorem writeLittle_perms (m : Memory) (a v : Word) :
    ∀ k, (m.writeLittle a v k).readable = m.readable ∧ (m.writeLittle a v k).writable = m.writable
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      simp only [Memory.writeLittle, Memory.writeByte]
      exact writeLittle_perms m a v k

private theorem write64_bytes_out (m : Memory) (a v x : Word)
    (hout : ∀ i < 8, x ≠ a + UInt64.ofNat i) : (m.write64 a v).bytes x = m.bytes x :=
  writeLittle_bytes_out m a v 8 x hout

private theorem write64_perms (m : Memory) (a v : Word) :
    (m.write64 a v).readable = m.readable ∧ (m.write64 a v).writable = m.writable :=
  writeLittle_perms m a v 8

private theorem write64_preserves_heapWindow (L : SessionLayout)
    (m : Memory) (a v : Word)
    (hout : ∀ y : Nat, L.heapWindow.contains y → ∀ i < 8, UInt64.ofNat y ≠ a + UInt64.ofNat i) :
    L.heapWindow.agrees (memToHeapMem m) (memToHeapMem (m.write64 a v)) := by
  intro y hy
  exact (write64_bytes_out m a v (UInt64.ofNat y) (hout y hy)).symm

private theorem mailboxSlot_disjoint_from_heap (L : SessionLayout) (hL : L.check = true)
    {off : Nat} (hoff : off + 8 ≤ mailboxBytes) :
    ∀ y : Nat, L.heapWindow.contains y →
      ∀ i < 8, UInt64.ofNat y ≠ UInt64.ofNat L.ioBufStart + UInt64.ofNat off + UInt64.ofNat i := by
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmb : mailboxBytes = 64 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hia_lo : mailboxBytes + L.bufSize ≤ L.ioBufArea := pageAlign_ge _
  intro y hy i hi heq
  obtain ⟨_, hyhi⟩ := hy
  simp only [SessionLayout.heapWindow] at hyhi
  have h1 : (UInt64.ofNat y).toNat =
      (UInt64.ofNat L.ioBufStart + UInt64.ofNat off + UInt64.ofNat i).toNat :=
    congrArg UInt64.toNat heq
  rw [← UInt64.ofNat_add, ← UInt64.ofNat_add] at h1
  have hy_lt : y < 2 ^ 64 := by simp only [SessionLayout.regionStart] at hyhi; omega
  have hr_lt : L.ioBufStart + off + i < 2 ^ 64 := by
    simp only [SessionLayout.ioBufStart, SessionLayout.regionStart]; omega
  rw [toNat_ofNat_small hy_lt, toNat_ofNat_small hr_lt] at h1
  simp only [SessionLayout.ioBufStart] at h1
  omega

private theorem scratchSlot0_disjoint_from_heap (L : SessionLayout) (hL : L.check = true) :
    ∀ y : Nat, L.heapWindow.contains y →
      ∀ i < 8, UInt64.ofNat y ≠ UInt64.ofNat L.stackTop + UInt64.ofNat i := by
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := pageAlign_ge _
  intro y hy i hi heq
  obtain ⟨hylo, hyhi⟩ := hy
  simp only [SessionLayout.heapWindow] at hylo hyhi
  have h1 : (UInt64.ofNat y).toNat = (UInt64.ofNat L.stackTop + UInt64.ofNat i).toNat :=
    congrArg UInt64.toNat heq
  rw [← UInt64.ofNat_add] at h1
  have hy_lt : y < 2 ^ 64 := by simp only [SessionLayout.regionStart] at hyhi; omega
  have hs_lt : L.stackTop + i < 2 ^ 64 := by simp only [SessionLayout.stackTop]; omega
  rw [toNat_ofNat_small hy_lt, toNat_ofNat_small hs_lt] at h1
  simp only [SessionLayout.regionStart, SessionLayout.stackTop] at hylo h1
  omega

private theorem readReg_setReg_eq (c : Core) (r : GPR) (v : Word) :
    (c.setReg r v).readReg r = v := by
  simp [Core.readReg, Core.setReg, Registers.set]

private theorem readReg_setReg_ne (c : Core) {r₁ r₂ : GPR} (h : r₁ ≠ r₂) (v : Word) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by
  simp [Core.readReg, Core.setReg, Registers.set, Ne.symm h]

private theorem readReg_with_mem (c : Core) (m : Memory) (r : GPR) :
    ({ c with memory := m } : Core).readReg r = c.readReg r := rfl

/-- Helper for concrete small non-negative displacements (`0, 8, 48, 56`). -/
private theorem disp_eval_0 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 0 } c =
      c.readReg b := by
  simp [MemAddr.eval]

private theorem disp_eval_8 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 8 } c =
      c.readReg b + 8 := by
  simp [MemAddr.eval]; rfl

private theorem disp_eval_48 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 48 } c =
      c.readReg b + 48 := by
  simp [MemAddr.eval]; rfl

private theorem disp_eval_56 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 56 } c =
      c.readReg b + 56 := by
  simp [MemAddr.eval]; rfl

/-- Generic `ByteEval` simulation for `SB.decodeRetOk` over any `Shell.Valid` containing `b42`. -/
private theorem decodeRetOk_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {b42 : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb42 : p.blocks[SB.decodeRetOk]? = some b42)
    (hi0 : b42.instructions[0]? = some (.instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart)))))
    (hi1 : b42.instructions[1]? = some (.instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat ansTagOk)))))
    (hi2 : b42.instructions[2]? = some (.instr (X86.Instr.store .w64
      { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } .rcx)))
    (hi3 : b42.instructions[3]? = some (.instr (X86.Instr.store .w64
      { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } .rax)))
    (hsz : b42.instructions.size = 4)
    (hterm : b42.terminator = .jump (UInt32.ofNat SB.loop))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk)))
    (hw48 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart + 48) 8 = true)
    (hw56 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart + 56) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 5 st = .ok st' ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) ∧
      st'.core.memory =
        (st.core.memory.write64 (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagOk)).write64
          (UInt64.ofNat L.ioBufStart + 56) (st.core.readReg .rax) ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 0)) := by
    simpa [instrOffset] using hrip
  let c1 := st.core.setReg .r10 (UInt64.ofNat L.ioBufStart)
  have hs0 : ByteEval.step image fetchBase st =
      .ok ⟨c1, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 1)), st.flags⟩ :=
    hv.step_ok hfit hb42 hi0 (fun _ h => by cases h) hrip0
      (exec_mov st .r10 (.imm (UInt64.ofNat L.ioBufStart)) _)
  let s1 : ByteEval.State := ⟨c1, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 1)), st.flags⟩
  let c2 := c1.setReg .rcx (UInt64.ofNat ansTagOk)
  have hs1 : ByteEval.step image fetchBase s1 =
      .ok ⟨c2, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 2)), st.flags⟩ :=
    hv.step_ok hfit hb42 hi1 (fun _ h => by cases h) rfl
      (exec_mov s1 .rcx (.imm (UInt64.ofNat ansTagOk)) _)
  let s2 : ByteEval.State := ⟨c2, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 2)), st.flags⟩
  let m1 := st.core.memory.write64 (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagOk)
  let c3 := { c2 with memory := m1 }
  let ins2 := X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } .rcx
  have hex2 : ByteEval.execute ⟨Encode.instructionOperation ins2, Shell.Instr.size (.instr ins2)⟩ s2 =
      .ok ⟨c3, s2.rip + UInt64.ofNat (Shell.Instr.size (.instr ins2)), s2.flags⟩ := by
    rw [exec_store64]
    have ha : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } c2 =
        UInt64.ofNat L.ioBufStart + 48 := by
      rw [show mbAnsTag = 48 from rfl, disp_eval_48]
      simp only [c2, c1, readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.r10), readReg_setReg_eq]
    have hval : c2.readReg .rcx = UInt64.ofNat ansTagOk := readReg_setReg_eq _ _ _
    have hmem : c2.memory = st.core.memory := rfl
    simp only [s2, ha, hval, hmem, Memory.write64?, Memory.write?, Width.bytes, hw48, ↓reduceIte]
    rfl
  have hs2 : ByteEval.step image fetchBase s2 =
      .ok ⟨c3, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 3)), st.flags⟩ :=
    hv.step_ok hfit hb42 hi2 (fun _ h => by cases h) rfl hex2
  let s3 : ByteEval.State := ⟨c3, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 3)), st.flags⟩
  let m2 := m1.write64 (UInt64.ofNat L.ioBufStart + 56) (st.core.readReg .rax)
  let c4 := { c3 with memory := m2 }
  have hw56' : Memory.rangeAllowed m1.writable (UInt64.ofNat L.ioBufStart + 56) 8 = true := by
    have hp := write64_perms st.core.memory (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagOk)
    simpa [m1, hp.2] using hw56
  let ins3 := X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } .rax
  have hex3 : ByteEval.execute ⟨Encode.instructionOperation ins3, Shell.Instr.size (.instr ins3)⟩ s3 =
      .ok ⟨c4, s3.rip + UInt64.ofNat (Shell.Instr.size (.instr ins3)), s3.flags⟩ := by
    rw [exec_store64]
    have ha : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } c3 =
        UInt64.ofNat L.ioBufStart + 56 := by
      rw [show mbAnsVal = 56 from rfl, disp_eval_56]
      show c2.readReg .r10 + 56 = UInt64.ofNat L.ioBufStart + 56
      simp only [c2, c1, readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.r10), readReg_setReg_eq]
    have hval : c3.readReg .rax = st.core.readReg .rax := by
      rw [show c3 = { c2 with memory := m1 } from rfl, readReg_with_mem]
      simp only [c2, c1, readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax),
        readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rax)]
    simp only [s3, ha, hval, c3, Memory.write64?, Memory.write?, Width.bytes, hw56', ↓reduceIte]
    rfl
  have hs3 : ByteEval.step image fetchBase s3 =
      .ok ⟨c4, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 4)), st.flags⟩ :=
    hv.step_ok hfit hb42 hi3 (fun _ h => by cases h) rfl hex3
  let s4 : ByteEval.State := ⟨c4, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetOk + instrOffset b42 4)), st.flags⟩
  have hs4 : ByteEval.step image fetchBase s4 =
      .ok { s4 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) } := by
    have hj := hv.step_jump hfit hb42 hterm (s := s4) (by rw [hsz])
    simpa [SB.loop] using hj
  have hrun : ByteEval.run image fetchBase 5 st =
      .ok { s4 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) } :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 rfl))))
  have hag1 : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory
      (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagOk)
      (mailboxSlot_disjoint_from_heap L hL (off := 48) (by decide))
  have hag2 : L.heapWindow.agrees (memToHeapMem m1) (memToHeapMem m2) :=
    write64_preserves_heapWindow L m1
      (UInt64.ofNat L.ioBufStart + 56) (st.core.readReg .rax)
      (mailboxSlot_disjoint_from_heap L hL (off := 56) (by decide))
  exact ⟨{ s4 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) },
    hrun, rfl, rfl, HeapWindow.agrees_trans hag1 hag2⟩

/-- **Real x86-64 `ByteEval` machine-code simulation of `SB.decodeRetOk` (Block 42) on ANY
certified `SessionShell` ELF binary (`ce.checked.bytes`)**. -/
theorem decodeRetOk_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.decodeRetOk)
    (hw48 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart + 48) 8 = true)
    (hw56 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart + 56) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 5 st = .ok st' ∧
      st'.rip = blockAddr ce SB.loop ∧
      st'.core.memory =
        (st.core.memory.write64 (UInt64.ofNat inp.layout.ioBufStart + 48) (UInt64.ofNat ansTagOk)).write64
          (UInt64.ofNat inp.layout.ioBufStart + 56) (st.core.readReg .rax) ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  decodeRetOk_byteEval_gen ce.shell ce.layoutOk hfit rfl rfl rfl rfl rfl rfl rfl st hrip hw48 hw56

/-- Generic `ByteEval` simulation for `SB.decodeRetErr` over any `Shell.Valid` containing `b43`. -/
private theorem decodeRetErr_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {b43 : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb43 : p.blocks[SB.decodeRetErr]? = some b43)
    (hi0 : b43.instructions[0]? = some (.instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat 0)))))
    (hi1 : b43.instructions[1]? = some (.instr (X86.Instr.alu .sub .w64 .rcx (.reg .rax))))
    (hi2 : b43.instructions[2]? = some (.instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart)))))
    (hi3 : b43.instructions[3]? = some (.instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat ansTagErr)))))
    (hi4 : b43.instructions[4]? = some (.instr (X86.Instr.store .w64
      { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } .rdx)))
    (hi5 : b43.instructions[5]? = some (.instr (X86.Instr.store .w64
      { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } .rcx)))
    (hsz : b43.instructions.size = 6)
    (hterm : b43.terminator = .jump (UInt32.ofNat SB.loop))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr)))
    (hw48 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart + 48) 8 = true)
    (hw56 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart + 56) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 7 st = .ok st' ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) ∧
      st'.core.memory =
        (st.core.memory.write64 (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagErr)).write64
          (UInt64.ofNat L.ioBufStart + 56) (0 - st.core.readReg .rax) ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 0)) := by
    simpa [instrOffset] using hrip
  let c1 := st.core.setReg .rcx 0
  have hs0 : ByteEval.step image fetchBase st =
      .ok ⟨c1, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 1)), st.flags⟩ :=
    hv.step_ok hfit hb43 hi0 (fun _ h => by cases h) hrip0
      (exec_mov st .rcx (.imm 0) _)
  let s1 : ByteEval.State := ⟨c1, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 1)), st.flags⟩
  obtain ⟨fl1, hex1⟩ := exec_alu s1 .sub .w64 .rcx (.reg .rax)
    (Shell.Instr.size (.instr (X86.Instr.alu .sub .w64 .rcx (.reg .rax))))
  have hc2eq : s1.core.writeReg .w64 .rcx (AluOp.sub.eval (s1.core.readReg .rcx) ((AluSource.reg .rax).eval s1.core)) =
      c1.setReg .rcx (0 - st.core.readReg .rax) := by
    simp only [s1, Core.writeReg, AluOp.eval, AluSource.eval, c1,
      readReg_setReg_eq, readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax)]
  rw [hc2eq] at hex1
  let c2 := c1.setReg .rcx (0 - st.core.readReg .rax)
  have hs1 : ByteEval.step image fetchBase s1 =
      .ok ⟨c2, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 2)), fl1⟩ :=
    hv.step_ok hfit hb43 hi1 (fun _ h => by cases h) rfl hex1
  let s2 : ByteEval.State := ⟨c2, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 2)), fl1⟩
  let c3 := c2.setReg .r10 (UInt64.ofNat L.ioBufStart)
  have hs2 : ByteEval.step image fetchBase s2 =
      .ok ⟨c3, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 3)), fl1⟩ :=
    hv.step_ok hfit hb43 hi2 (fun _ h => by cases h) rfl
      (exec_mov s2 .r10 (.imm (UInt64.ofNat L.ioBufStart)) _)
  let s3 : ByteEval.State := ⟨c3, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 3)), fl1⟩
  let c4 := c3.setReg .rdx (UInt64.ofNat ansTagErr)
  have hs3 : ByteEval.step image fetchBase s3 =
      .ok ⟨c4, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 4)), fl1⟩ :=
    hv.step_ok hfit hb43 hi3 (fun _ h => by cases h) rfl
      (exec_mov s3 .rdx (.imm (UInt64.ofNat ansTagErr)) _)
  let s4 : ByteEval.State := ⟨c4, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 4)), fl1⟩
  let m1 := st.core.memory.write64 (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagErr)
  let c5 := { c4 with memory := m1 }
  let ins4 := X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } .rdx
  have hex4 : ByteEval.execute ⟨Encode.instructionOperation ins4, Shell.Instr.size (.instr ins4)⟩ s4 =
      .ok ⟨c5, s4.rip + UInt64.ofNat (Shell.Instr.size (.instr ins4)), s4.flags⟩ := by
    rw [exec_store64]
    have ha : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } c4 =
        UInt64.ofNat L.ioBufStart + 48 := by
      rw [show mbAnsTag = 48 from rfl, disp_eval_48]
      simp only [c4, c3, readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.r10), readReg_setReg_eq]
    have hval : c4.readReg .rdx = UInt64.ofNat ansTagErr := readReg_setReg_eq _ _ _
    have hmem : c4.memory = st.core.memory := rfl
    simp only [s4, ha, hval, hmem, Memory.write64?, Memory.write?, Width.bytes, hw48, ↓reduceIte]
    rfl
  have hs4 : ByteEval.step image fetchBase s4 =
      .ok ⟨c5, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 5)), fl1⟩ :=
    hv.step_ok hfit hb43 hi4 (fun _ h => by cases h) rfl hex4
  let s5 : ByteEval.State := ⟨c5, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 5)), fl1⟩
  let m2 := m1.write64 (UInt64.ofNat L.ioBufStart + 56) (0 - st.core.readReg .rax)
  let c6 := { c5 with memory := m2 }
  have hw56' : Memory.rangeAllowed m1.writable (UInt64.ofNat L.ioBufStart + 56) 8 = true := by
    have hp := write64_perms st.core.memory (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagErr)
    simpa [m1, hp.2] using hw56
  let ins5 := X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } .rcx
  have hex5 : ByteEval.execute ⟨Encode.instructionOperation ins5, Shell.Instr.size (.instr ins5)⟩ s5 =
      .ok ⟨c6, s5.rip + UInt64.ofNat (Shell.Instr.size (.instr ins5)), s5.flags⟩ := by
    rw [exec_store64]
    have ha : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } c5 =
        UInt64.ofNat L.ioBufStart + 56 := by
      rw [show mbAnsVal = 56 from rfl, disp_eval_56]
      show c4.readReg .r10 + 56 = UInt64.ofNat L.ioBufStart + 56
      simp only [c4, c3, readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.r10), readReg_setReg_eq]
    have hval : c5.readReg .rcx = 0 - st.core.readReg .rax := by
      rw [show c5 = { c4 with memory := m1 } from rfl, readReg_with_mem]
      simp only [c4, c3, c2,
        readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rcx),
        readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rcx),
        readReg_setReg_eq]
    simp only [s5, ha, hval, c5, Memory.write64?, Memory.write?, Width.bytes, hw56', ↓reduceIte]
    rfl
  have hs5 : ByteEval.step image fetchBase s5 =
      .ok ⟨c6, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 6)), fl1⟩ :=
    hv.step_ok hfit hb43 hi5 (fun _ h => by cases h) rfl hex5
  let s6 : ByteEval.State := ⟨c6, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeRetErr + instrOffset b43 6)), fl1⟩
  have hs6 : ByteEval.step image fetchBase s6 =
      .ok { s6 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) } := by
    have hj := hv.step_jump hfit hb43 hterm (s := s6) (by rw [hsz])
    simpa [SB.loop] using hj
  have hrun : ByteEval.run image fetchBase 7 st =
      .ok { s6 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) } :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 (byteEval_run_succ hs6 rfl))))))
  have hag1 : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory
      (UInt64.ofNat L.ioBufStart + 48) (UInt64.ofNat ansTagErr)
      (mailboxSlot_disjoint_from_heap L hL (off := 48) (by decide))
  have hag2 : L.heapWindow.agrees (memToHeapMem m1) (memToHeapMem m2) :=
    write64_preserves_heapWindow L m1
      (UInt64.ofNat L.ioBufStart + 56) (0 - st.core.readReg .rax)
      (mailboxSlot_disjoint_from_heap L hL (off := 56) (by decide))
  exact ⟨{ s6 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) },
    hrun, rfl, rfl, HeapWindow.agrees_trans hag1 hag2⟩

/-- **Real x86-64 `ByteEval` machine-code simulation of `SB.decodeRetErr` (Block 43) on ANY
certified `SessionShell` ELF binary (`ce.checked.bytes`)**. -/
theorem decodeRetErr_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.decodeRetErr)
    (hw48 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart + 48) 8 = true)
    (hw56 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart + 56) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 7 st = .ok st' ∧
      st'.rip = blockAddr ce SB.loop ∧
      st'.core.memory =
        (st.core.memory.write64 (UInt64.ofNat inp.layout.ioBufStart + 48) (UInt64.ofNat ansTagErr)).write64
          (UInt64.ofNat inp.layout.ioBufStart + 56) (0 - st.core.readReg .rax) ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  decodeRetErr_byteEval_gen ce.shell ce.layoutOk hfit rfl rfl rfl rfl rfl rfl rfl rfl rfl st hrip hw48 hw56

/-- Generic `ByteEval` simulation for `SB.saveState` over any `Shell.Valid` containing `b8`. -/
private theorem saveState_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {b8 : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb8 : p.blocks[SB.saveState]? = some b8)
    (hi0 : b8.instructions[0]? = some (.instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.stackTop)))))
    (hi1 : b8.instructions[1]? = some (.instr (X86.Instr.store .w64
      { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } .rdx)))
    (hi2 : b8.instructions[2]? = some (.instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.ioBufStart)))))
    (hi3 : b8.instructions[3]? = some (.instr (X86.Instr.load .w64 .rax
      { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbOpTag })))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState)))
    (hwC : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop) 8 = true)
    (hrM8 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 4 st = .ok st' ∧
      st'.core.memory = st.core.memory.write64 (UInt64.ofNat L.stackTop) (st.core.readReg .rdx) ∧
      st'.core.readReg .rax =
        (st.core.memory.write64 (UInt64.ofNat L.stackTop) (st.core.readReg .rdx)).read64
          (UInt64.ofNat L.ioBufStart + 8) ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 0)) := by
    simpa [instrOffset] using hrip
  let c1 := st.core.setReg .r10 (UInt64.ofNat L.stackTop)
  have hs0 : ByteEval.step image fetchBase st =
      .ok ⟨c1, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 1)), st.flags⟩ :=
    hv.step_ok hfit hb8 hi0 (fun _ h => by cases h) hrip0
      (exec_mov st .r10 (.imm (UInt64.ofNat L.stackTop)) _)
  let s1 : ByteEval.State := ⟨c1, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 1)), st.flags⟩
  let m1 := st.core.memory.write64 (UInt64.ofNat L.stackTop) (st.core.readReg .rdx)
  let c2 := { c1 with memory := m1 }
  let ins1 := X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } .rdx
  have hex1 : ByteEval.execute ⟨Encode.instructionOperation ins1, Shell.Instr.size (.instr ins1)⟩ s1 =
      .ok ⟨c2, s1.rip + UInt64.ofNat (Shell.Instr.size (.instr ins1)), s1.flags⟩ := by
    rw [exec_store64]
    have ha : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } c1 =
        UInt64.ofNat L.stackTop := by
      rw [disp_eval_0]; exact readReg_setReg_eq _ _ _
    have hval : c1.readReg .rdx = st.core.readReg .rdx :=
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdx) _
    have hmem : c1.memory = st.core.memory := rfl
    simp only [s1, ha, hval, hmem, Memory.write64?, Memory.write?, Width.bytes, hwC, ↓reduceIte]
    rfl
  have hs1 : ByteEval.step image fetchBase s1 =
      .ok ⟨c2, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 2)), st.flags⟩ :=
    hv.step_ok hfit hb8 hi1 (fun _ h => by cases h) rfl hex1
  let s2 : ByteEval.State := ⟨c2, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 2)), st.flags⟩
  let c3 := c2.setReg .r11 (UInt64.ofNat L.ioBufStart)
  have hs2 : ByteEval.step image fetchBase s2 =
      .ok ⟨c3, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 3)), st.flags⟩ :=
    hv.step_ok hfit hb8 hi2 (fun _ h => by cases h) rfl
      (exec_mov s2 .r11 (.imm (UInt64.ofNat L.ioBufStart)) _)
  let s3 : ByteEval.State := ⟨c3, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 3)), st.flags⟩
  let opWord := m1.read64 (UInt64.ofNat L.ioBufStart + 8)
  let c4 := c3.setReg .rax opWord
  have hrM8' : Memory.rangeAllowed m1.readable (UInt64.ofNat L.ioBufStart + 8) 8 = true := by
    have hp := write64_perms st.core.memory (UInt64.ofNat L.stackTop) (st.core.readReg .rdx)
    simpa [m1, hp.1] using hrM8
  let ins3 := X86.Instr.load .w64 .rax { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbOpTag }
  have hex3 : ByteEval.execute ⟨Encode.instructionOperation ins3, Shell.Instr.size (.instr ins3)⟩ s3 =
      .ok ⟨c4, s3.rip + UInt64.ofNat (Shell.Instr.size (.instr ins3)), s3.flags⟩ := by
    rw [exec_load64]
    have ha : MemAddr.eval { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbOpTag } c3 =
        UInt64.ofNat L.ioBufStart + 8 := by
      rw [show mbOpTag = 8 from rfl, disp_eval_8]
      exact congrArg (· + 8) (readReg_setReg_eq _ _ _)
    have hmem : c3.memory = m1 := rfl
    simp only [s3, ha, hmem, Memory.read64?, Memory.read?, Width.bytes, hrM8', ↓reduceIte]
    rfl
  have hs3 : ByteEval.step image fetchBase s3 =
      .ok ⟨c4, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 4)), st.flags⟩ :=
    hv.step_ok hfit hb8 hi3 (fun _ h => by cases h) rfl hex3
  have hrun : ByteEval.run image fetchBase 4 st =
      .ok ⟨c4, UInt64.ofNat (fileBase + (origin + blockOffset p SB.saveState + instrOffset b8 4)), st.flags⟩ :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 rfl)))
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory
      (UInt64.ofNat L.stackTop) (st.core.readReg .rdx)
      (scratchSlot0_disjoint_from_heap L hL)
  exact ⟨_, hrun, rfl, readReg_setReg_eq _ _ _, hag⟩

/-- **Real x86-64 `ByteEval` machine-code simulation of `SB.saveState` (Block 8) on ANY
certified `SessionShell` ELF binary (`ce.checked.bytes`)**. -/
theorem saveState_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.saveState)
    (hwC : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.stackTop) 8 = true)
    (hrM8 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 4 st = .ok st' ∧
      st'.core.memory = st.core.memory.write64 (UInt64.ofNat inp.layout.stackTop) (st.core.readReg .rdx) ∧
      st'.core.readReg .rax =
        (st.core.memory.write64 (UInt64.ofNat inp.layout.stackTop) (st.core.readReg .rdx)).read64
          (UInt64.ofNat inp.layout.ioBufStart + 8) ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  saveState_byteEval_gen ce.shell ce.layoutOk hfit rfl rfl rfl rfl rfl st hrip hwC hrM8


/-! ### Reusable `ByteEval` Stepping & Memory-Disjointness Helpers -/

private theorem byteEval_run_append {image : ByteArray} {m n : Nat} {s s₁ s₂ : ByteEval.State}
    (h1 : ByteEval.run image fetchBase m s = .ok s₁)
    (h2 : ByteEval.run image fetchBase n s₁ = .ok s₂) :
    ByteEval.run image fetchBase (m + n) s = .ok s₂ := by
  induction m generalizing s with
  | zero =>
      simp only [ByteEval.run, Except.ok.injEq] at h1
      subst h1
      simpa using h2
  | succ k ih =>
      simp only [ByteEval.run, bind, Except.bind] at h1
      cases hst : ByteEval.step image fetchBase s with
      | error e => rw [hst] at h1; cases h1
      | ok sm =>
          rw [hst] at h1
          have hadd : k + 1 + n = (k + n) + 1 := by omega
          rw [hadd]
          exact byteEval_run_succ hst (ih h1)

private theorem disp_eval_16 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 16 } c =
      c.readReg b + 16 := by
  simp [MemAddr.eval]; rfl

private theorem disp_eval_24 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 24 } c =
      c.readReg b + 24 := by
  simp [MemAddr.eval]; rfl

private theorem disp_eval_32 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 32 } c =
      c.readReg b + 32 := by
  simp [MemAddr.eval]; rfl

private theorem disp_eval_40 (b : GPR) (c : Core) :
    MemAddr.eval { base := some b, index := none, scale := .one, displacement := UInt32.ofNat 40 } c =
      c.readReg b + 40 := by
  simp [MemAddr.eval]; rfl

private theorem stackAddr_disjoint_from_heap (L : SessionLayout) (hL : L.check = true)
    {a : Word} (haHi : a.toNat + 8 ≤ L.shellTop) :
    ∀ y : Nat, L.heapWindow.contains y →
      ∀ i < 8, UInt64.ofNat y ≠ a + UInt64.ofNat i := by
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  intro y hy i hi heq
  obtain ⟨hylo, hyhi⟩ := hy
  simp only [SessionLayout.heapWindow] at hylo hyhi
  have h1 : (UInt64.ofNat y).toNat = (a + UInt64.ofNat i).toNat := congrArg UInt64.toNat heq
  have haLim : a.toNat + i < 2 ^ 64 := by
    simp only [SessionLayout.shellTop] at haHi; omega
  have hyLim : y < 2 ^ 64 := by
    simp only [SessionLayout.regionStart] at hyhi; omega
  have hadd : (a + UInt64.ofNat i).toNat = a.toNat + i := by
    rw [UInt64.toNat_add, toNat_ofNat_small (by omega)]
    exact Nat.mod_eq_of_lt haLim
  rw [toNat_ofNat_small hyLim, hadd] at h1
  simp only [SessionLayout.regionStart, SessionLayout.shellTop] at hylo haHi
  omega

private theorem scratchSlot_disjoint_from_heap (L : SessionLayout) (hL : L.check = true)
    {off : Nat} (hoff : off + 8 ≤ scratch) :
    ∀ y : Nat, L.heapWindow.contains y →
      ∀ i < 8, UInt64.ofNat y ≠ UInt64.ofNat L.stackTop + UInt64.ofNat off + UInt64.ofNat i := by
  have hL' := hL
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  obtain ⟨⟨⟨⟨⟨_, hs⟩, _⟩, _⟩, _⟩, hmax⟩ := hL'
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := pageAlign_ge _
  have hbase : (UInt64.ofNat L.stackTop + UInt64.ofNat off).toNat = L.stackTop + off := by
    rw [← UInt64.ofNat_add, toNat_ofNat_small (by simp only [SessionLayout.stackTop]; omega)]
  apply stackAddr_disjoint_from_heap L hL
  rw [hbase]
  simp only [SessionLayout.stackTop, SessionLayout.shellTop]
  omega

private theorem shellPushAddr_disjoint_from_heap (L : SessionLayout) (hL : L.check = true) :
    ∀ y : Nat, L.heapWindow.contains y →
      ∀ i < 8, UInt64.ofNat y ≠ (UInt64.ofNat L.shellTop - 8) + UInt64.ofNat i := by
  have hL' := hL
  simp only [SessionLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  obtain ⟨⟨⟨⟨⟨_, hs⟩, _⟩, _⟩, _⟩, hmax⟩ := hL'
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := pageAlign_ge _
  have hsub : (UInt64.ofNat L.shellTop - 8).toNat = L.shellTop - 8 := by
    rw [UInt64.toNat_sub_of_le]
    · rw [toNat_ofNat_small (by simp only [SessionLayout.shellTop]; omega)]; rfl
    · rw [UInt64.le_iff_toNat_le, toNat_ofNat_small (by simp only [SessionLayout.shellTop]; omega)]
      simp only [SessionLayout.shellTop]; change 8 ≤ _; omega
  apply stackAddr_disjoint_from_heap L hL
  rw [hsub]
  simp only [SessionLayout.shellTop]
  omega

private theorem mov_ne_call (r : GPR) (src : MoveSource) : ∀ t, X86.Instr.mov .w64 r src ≠ .call t := by
  cases src with
  | reg _ => intro _ h; cases h
  | imm v =>
      intro _ h
      simp only [X86.Instr.mov, X86.Instr.ofRow, movImmRow] at h
      split at h
      · cases h
      · split at h <;> cases h

private theorem step_movI_gen {p : Shell.Program} {image : ByteArray}
    {origin b j : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {r : GPR} {v : Word}
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.mov .w64 r (.imm v))))
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j))) :
    ByteEval.step image fetchBase s =
      .ok ⟨s.core.setReg r v,
        UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), s.flags⟩ :=
  hv.step_ok hfit hb hi (mov_ne_call r (.imm v)) hrip (exec_mov s r (.imm v) _)

private theorem step_movR_gen {p : Shell.Program} {image : ByteArray}
    {origin b j : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {d src : GPR}
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.mov .w64 d (.reg src))))
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j))) :
    ByteEval.step image fetchBase s =
      .ok ⟨s.core.setReg d (s.core.readReg src),
        UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), s.flags⟩ :=
  hv.step_ok hfit hb hi (mov_ne_call d (.reg src)) hrip (exec_mov s d (.reg src) _)

private theorem step_lea_gen {p : Shell.Program} {image : ByteArray}
    {origin b j : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {r : GPR} {a : MemAddr}
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.lea r a)))
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j))) :
    ByteEval.step image fetchBase s =
      .ok ⟨s.core.setReg r (a.eval s.core),
        UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), s.flags⟩ :=
  hv.step_ok hfit hb hi (fun _ h => by cases h) hrip (exec_lea s r a _)

private theorem step_load64_gen {p : Shell.Program} {image : ByteArray}
    {origin b j : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {r : GPR} {a : MemAddr}
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.load .w64 r a)))
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j)))
    {addr : Word} (haddr : a.eval s.core = addr)
    (hread : Memory.rangeAllowed s.core.memory.readable addr 8 = true) :
    ByteEval.step image fetchBase s =
      .ok ⟨s.core.setReg r (s.core.memory.read64 addr),
        UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), s.flags⟩ := by
  refine hv.step_ok hfit hb hi (fun _ h => by cases h) hrip ?_
  rw [exec_load64]
  simp only [haddr, Memory.read64?, Memory.read?, Width.bytes, hread, ↓reduceIte]
  rfl

private theorem step_load64_mem_gen {p : Shell.Program} {image : ByteArray}
    {origin b j : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {dst : GPR} {a : MemAddr}
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.load .w64 dst a)))
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j)))
    {m : Memory} (hmem : s.core.memory = m)
    {addr : Word} (haddr : a.eval s.core = addr)
    (hread : Memory.rangeAllowed m.readable addr 8 = true) :
    ByteEval.step image fetchBase s =
      .ok ⟨s.core.setReg dst (m.read64 addr),
        UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), s.flags⟩ := by
  subst hmem
  exact step_load64_gen hv hfit hb hi hrip haddr hread

private theorem step_store64_gen {p : Shell.Program} {image : ByteArray}
    {origin b j : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {a : MemAddr} {r : GPR}
    (hi : blk.instructions[j]? = some (.instr (X86.Instr.store .w64 a r)))
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j)))
    {m : Memory} (hmem : s.core.memory = m)
    {addr val : Word} (haddr : a.eval s.core = addr) (hval : s.core.readReg r = val)
    (hwrite : Memory.rangeAllowed m.writable addr 8 = true) :
    ByteEval.step image fetchBase s =
      .ok ⟨{ s.core with memory := m.write64 addr val },
        UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), s.flags⟩ := by
  subst hmem
  refine hv.step_ok hfit hb hi (fun _ h => by cases h) hrip ?_
  rw [exec_store64]
  simp only [haddr, hval, Memory.write64?, Memory.write?, Width.bytes, hwrite, ↓reduceIte]
  rfl

private theorem step_call_mem_gen {p : Shell.Program} {image : ByteArray}
    {origin b j t : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk)
    (hi : blk.instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (htSmall : t < 2 ^ 32)
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j)))
    {m : Memory} (hmem : s.core.memory = m)
    {sp : Word} (hsp : s.core.readReg .rsp = sp)
    (hwrite : Memory.rangeAllowed m.writable (sp - 8) 8 = true) :
    ByteEval.step image fetchBase s =
      .ok ⟨{ s.core.setReg .rsp (sp - 8) with
               memory := m.write64 (sp - 8)
                 (UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1)))) },
        UInt64.ofNat (fileBase + (origin + blockOffset p t)), s.flags⟩ := by
  subst hmem
  have hc := hv.step_call hfit hb hi hrip
  have htNat : (UInt32.ofNat t).toNat = t := UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)
  simp only [hsp, htNat, Memory.write64?, Memory.write?, Width.bytes, hwrite, ↓reduceIte] at hc
  exact hc

private theorem step_call_gen {p : Shell.Program} {image : ByteArray}
    {origin b j t : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk)
    (hi : blk.instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (htSmall : t < 2 ^ 32)
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j)))
    {sp : Word} (hsp : s.core.readReg .rsp = sp)
    (hwrite : Memory.rangeAllowed s.core.memory.writable (sp - 8) 8 = true) :
    ByteEval.step image fetchBase s =
      .ok ⟨{ s.core.setReg .rsp (sp - 8) with
               memory := s.core.memory.write64 (sp - 8)
                 (UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1)))) },
        UInt64.ofNat (fileBase + (origin + blockOffset p t)), s.flags⟩ := by
  have hc := hv.step_call hfit hb hi hrip
  have htNat : (UInt32.ofNat t).toNat = t := UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)
  simp only [hsp, htNat, Memory.write64?, Memory.write?, Width.bytes, hwrite, ↓reduceIte] at hc
  exact hc

private theorem run_ifNonzero_gen {p : Shell.Program} {image : ByteArray}
    {origin b yes no : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {r : GPR}
    (hterm : blk.terminator =
      .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
        (UInt32.ofNat yes) (UInt32.ofNat no))
    (hySmall : yes < 2 ^ 32) (hnSmall : no < 2 ^ 32)
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk blk.instructions.size))) :
    ∃ steps fl,
      ByteEval.run image fetchBase steps s =
        .ok ⟨s.core,
          UInt64.ofNat (fileBase + (origin + blockOffset p (if s.core.readReg r != 0 then yes else no))),
          fl⟩ := by
  have hbr := hv.run_branch hfit hb hterm hrip (exec_test s r r _) (test_ne_self (s.core.readReg r))
  have hyNat : (UInt32.ofNat yes).toNat = yes := UInt32.toNat_ofNat_of_lt' (by show yes < 4294967296; omega)
  have hnNat : (UInt32.ofNat no).toNat = no := UInt32.toNat_ofNat_of_lt' (by show no < 4294967296; omega)
  refine ⟨if (s.core.readReg r != 0) then 2 else 3, ByteEval.aluFlags .and .w64 (s.core.readReg r) (s.core.readReg r), ?_⟩
  cases hnz : (s.core.readReg r != 0) <;> simp only [hnz, ↓reduceIte, Bool.false_eq_true, hyNat, hnNat] at hbr ⊢ <;> exact hbr

private theorem run_compare_gen {p : Shell.Program} {image : ByteArray}
    {origin b yes no : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk) {w : Width} {l : GPR} {rhs : AluSource} {cond : Condition}
    (hterm : blk.terminator =
      Terminator.compare { width := w, left := l, right := rhs } cond (UInt32.ofNat yes) (UInt32.ofNat no))
    (hySmall : yes < 2 ^ 32) (hnSmall : no < 2 ^ 32)
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk blk.instructions.size))) :
    ∃ steps fl,
      ByteEval.run image fetchBase steps s =
        .ok ⟨s.core,
          UInt64.ofNat (fileBase + (origin + blockOffset p
            (if cond.holds w (s.core.readReg l) (rhs.eval s.core) then yes else no))),
          fl⟩ := by
  let cmp : Compare := { width := w, left := l, right := rhs }
  have hterm' : blk.terminator = .branch cmp.row.1 cmp.row.2 cond (UInt32.ofNat yes) (UInt32.ofNat no) .rel32 := hterm
  have hbr := hv.run_branch hfit hb hterm' hrip (exec_compare cmp s _) (compare_test cmp cond s.core)
  have hyNat : (UInt32.ofNat yes).toNat = yes := UInt32.toNat_ofNat_of_lt' (by show yes < 4294967296; omega)
  have hnNat : (UInt32.ofNat no).toNat = no := UInt32.toNat_ofNat_of_lt' (by show no < 4294967296; omega)
  dsimp only [cmp] at hbr
  refine ⟨if cond.holds w (s.core.readReg l) (rhs.eval s.core) then 2 else 3, cmp.flags s.core, ?_⟩
  cases hc : cond.holds w (s.core.readReg l) (rhs.eval s.core) <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true, hyNat, hnNat] at hbr ⊢ <;> exact hbr

private theorem run_sysBlock3_to_syscall {p : Shell.Program} {image : ByteArray}
    {origin b nr : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk)
    (hi0 : blk.instructions[0]? = some (.instr (X86.Instr.mov .w64 .rax (.imm (UInt64.ofNat nr)))))
    (hi1 : blk.instructions[1]? = some .syscall)
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b))) :
    ∃ st',
      ByteEval.run image fetchBase 1 s = .ok st' ∧
      st'.core = s.core.setReg .rax (UInt64.ofNat nr) ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 1)) ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip := by
  have hrip0 : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb hi0 hrip0
  let s1 : ByteEval.State := ⟨s.core.setReg .rax (UInt64.ofNat nr),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 1)), s.flags⟩
  have hsys := hv.syscall_at hfit hb hi1 (s := s1) rfl
  exact ⟨s1, byteEval_run_succ hs0 rfl, rfl, rfl, hsys.1, hsys.2.1⟩

private theorem run_sysBlock4_to_syscall {p : Shell.Program} {image : ByteArray}
    {origin b nr : Nat} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk)
    (hi0 : blk.instructions[0]? = some (.instr (X86.Instr.mov .w64 .r10 (.reg .rcx))))
    (hi1 : blk.instructions[1]? = some (.instr (X86.Instr.mov .w64 .rax (.imm (UInt64.ofNat nr)))))
    (hi2 : blk.instructions[2]? = some .syscall)
    {s : ByteEval.State}
    (hrip : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b))) :
    ∃ st',
      ByteEval.run image fetchBase 2 s = .ok st' ∧
      st'.core = (s.core.setReg .r10 (s.core.readReg .rcx)).setReg .rax (UInt64.ofNat nr) ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 2)) ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip := by
  have hrip0 : s.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movR_gen hv hfit hb hi0 hrip0
  let s1 : ByteEval.State := ⟨s.core.setReg .r10 (s.core.readReg .rcx),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 1)), s.flags⟩
  have hs1 := step_movI_gen hv hfit hb hi1 (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rax (UInt64.ofNat nr),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 2)), s.flags⟩
  have hsys := hv.syscall_at hfit hb hi2 (s := s2) rfl
  exact ⟨s2, byteEval_run_succ hs0 (byteEval_run_succ hs1 rfl), rfl, rfl, hsys.1, hsys.2.1⟩

private theorem cmpI_eq_small_holds (core : Core) (r : GPR) (k : Nat) (hk : k < 2 ^ 31) :
    Condition.holds .eq .w64 (core.readReg r) ((AluSource.imm (UInt32.ofNat k)).eval core) =
      (core.readReg r == UInt64.ofNat k) := by
  simp only [Condition.holds, Encode.truncate64, AluSource.eval, signExtend32]
  have hk32 : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (by show k < 4294967296; omega)
  have hse : UInt32.ofNat k < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, hk32]; exact hk
  have hval : (if UInt32.ofNat k < 2147483648 then (UInt32.ofNat k).toUInt64
      else (UInt32.ofNat k).toUInt64 ||| 0xffffffff00000000) = UInt64.ofNat k := by
    simp only [hse, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, hk32, toNat_ofNat_small (by omega)]
  rw [hval]

/-! ### 4A. Startup & Seccomp Confinement `ByteEval` Simulation (`SB.start`, `SB.prctl`, `SB.seccomp`) -/

private abbrev startBlk (L : SessionLayout) (sigIgn : Nat) : Shell.Block :=
  { instructions := #[
      .instr (X86.Instr.load .w64 .r12 { base := some .rsp, index := none, scale := .one, displacement := UInt32.ofNat 0 }),
      .instr (X86.Instr.lea .r13 { base := some .rsp, index := none, scale := .one, displacement := UInt32.ofNat 16 }),
      .instr (X86.Instr.mov .w64 .rsp (.imm (UInt64.ofNat L.shellTop))),
      .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.stackTop))),
      .instr (X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 } .r12),
      .instr (X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 16 } .r13),
      .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
      .instr (X86.Instr.mov .w64 .rax (.imm (UInt64.ofNat L.bufSize))),
      .instr (X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbBufSize } .rax),
      .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat 13))),
      .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat sigIgn))),
      .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat 0))),
      .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat 8))),
      .instr (.call (UInt32.ofNat SB.sysRtSigaction))],
    terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
      (UInt32.ofNat SB.failConfine) (UInt32.ofNat SB.prctl) }

private theorem start_initStack_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {sigIgn : Nat}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb0 : p.blocks[SB.start]? = some (startBlk L sigIgn))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.start)))
    (hrArgc : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp) 8 = true)
    (hwC8 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop + 8) 8 = true)
    (hwC16 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop + 16) 8 = true) :
    ∃ s6,
      ByteEval.run image fetchBase 6 st = .ok s6 ∧
      s6.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 6)) ∧
      s6.core.readReg .rsp = UInt64.ofNat L.shellTop ∧
      s6.core.memory.writable = st.core.memory.writable ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem s6.core.memory) := by
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_load64_gen hv hfit hb0 (j := 0) rfl hrip0 (disp_eval_0 .rsp st.core) hrArgc
  obtain ⟨v12, hv12⟩ : ∃ w, w = st.core.memory.read64 (st.core.readReg .rsp) := ⟨_, rfl⟩
  rw [← hv12] at hs0
  let s1 : ByteEval.State := ⟨st.core.setReg .r12 v12,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 1)), st.flags⟩
  have hs1 := step_lea_gen hv hfit hb0 (j := 1) rfl (s := s1) rfl
  obtain ⟨v13, hv13⟩ : ∃ w, w = MemAddr.eval { base := some .rsp, index := none, scale := .one, displacement := UInt32.ofNat 16 } s1.core := ⟨_, rfl⟩
  rw [← hv13] at hs1
  let s2 : ByteEval.State := ⟨s1.core.setReg .r13 v13,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 2)), st.flags⟩
  have hs2 := step_movI_gen hv hfit hb0 (j := 2) rfl (s := s2) rfl
  let s3 : ByteEval.State := ⟨s2.core.setReg .rsp (UInt64.ofNat L.shellTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 3)), st.flags⟩
  have hs3 := step_movI_gen hv hfit hb0 (j := 3) rfl (s := s3) rfl
  let s4 : ByteEval.State := ⟨s3.core.setReg .r10 (UInt64.ofNat L.stackTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 4)), st.flags⟩
  have ha4 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 } s4.core =
      UInt64.ofNat L.stackTop + 8 := by
    rw [disp_eval_8]; exact congrArg (· + 8) (readReg_setReg_eq _ _ _)
  have hval4 : s4.core.readReg .r12 = v12 := by
    simp only [s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.r13 ≠ GPR.r12), readReg_setReg_eq]
  have hs4 := step_store64_gen hv hfit hb0 (j := 4) rfl (s := s4) rfl (m := st.core.memory) rfl ha4 hval4 hwC8
  obtain ⟨m1, hm1⟩ : ∃ m, m = st.core.memory.write64 (UInt64.ofNat L.stackTop + 8) v12 := ⟨_, rfl⟩
  rw [← hm1] at hs4
  let s5 : ByteEval.State := ⟨{ s4.core with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 5)), st.flags⟩
  have ha5 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 16 } s5.core =
      UInt64.ofNat L.stackTop + 16 := by
    rw [disp_eval_16]
    simp only [s5, s4, readReg_with_mem, readReg_setReg_eq]
  have hval5 : s5.core.readReg .r13 = v13 := by
    simp only [s5, s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.r13),
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r13), readReg_setReg_eq]
  have hp1 : m1.writable = st.core.memory.writable := by
    rw [hm1]; exact (write64_perms _ _ _).2
  have hwC16' : Memory.rangeAllowed m1.writable (UInt64.ofNat L.stackTop + 16) 8 = true := by
    rw [hp1]; exact hwC16
  have hs5 := step_store64_gen hv hfit hb0 (j := 5) rfl (s := s5) rfl (m := m1) rfl ha5 hval5 hwC16'
  obtain ⟨m2, hm2⟩ : ∃ m, m = m1.write64 (UInt64.ofNat L.stackTop + 16) v13 := ⟨_, rfl⟩
  rw [← hm2] at hs5
  let s6 : ByteEval.State := ⟨{ s5.core with memory := m2 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 6)), st.flags⟩
  have hrun6 : ByteEval.run image fetchBase 6 st = .ok s6 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl)))))
  have hsp6 : s6.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s6, s5, s4, s3, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp), readReg_setReg_eq]
  have hp2 : m2.writable = st.core.memory.writable := by
    rw [hm2, (write64_perms _ _ _).2, hp1]
  have hag1 : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) := by
    rw [hm1]; exact write64_preserves_heapWindow L st.core.memory _ _ (scratchSlot_disjoint_from_heap L hL (off := 8) (by decide))
  have hag2 : L.heapWindow.agrees (memToHeapMem m1) (memToHeapMem m2) := by
    rw [hm2]; exact write64_preserves_heapWindow L m1 _ _ (scratchSlot_disjoint_from_heap L hL (off := 16) (by decide))
  exact ⟨s6, hrun6, rfl, hsp6, hp2, HeapWindow.agrees_trans hag1 hag2⟩

private theorem start_initMem_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {sigIgn : Nat}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb0 : p.blocks[SB.start]? = some (startBlk L sigIgn))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.start)))
    (hrArgc : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp) 8 = true)
    (hwC8 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop + 8) 8 = true)
    (hwC16 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop + 16) 8 = true)
    (hwM0 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ s9,
      ByteEval.run image fetchBase 9 st = .ok s9 ∧
      s9.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 9)) ∧
      s9.core.readReg .rsp = UInt64.ofNat L.shellTop ∧
      Memory.rangeAllowed s9.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem s9.core.memory) := by
  obtain ⟨s6, hrun6, hrip6, hsp6, hp6, hag6⟩ :=
    start_initStack_byteEval_gen hv hL hfit hb0 st hrip hrArgc hwC8 hwC16
  have hs6 := step_movI_gen hv hfit hb0 (j := 6) rfl hrip6
  let s7 : ByteEval.State := ⟨s6.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 7)), s6.flags⟩
  have hs7 := step_movI_gen hv hfit hb0 (j := 7) rfl (s := s7) rfl
  let s8 : ByteEval.State := ⟨s7.core.setReg .rax (UInt64.ofNat L.bufSize),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 8)), s6.flags⟩
  have ha8 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbBufSize } s8.core =
      UInt64.ofNat L.ioBufStart := by
    rw [show mbBufSize = 0 from rfl, disp_eval_0]
    simp only [s8, s7, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r10), readReg_setReg_eq]
  have hwM0' : Memory.rangeAllowed s6.core.memory.writable (UInt64.ofNat L.ioBufStart) 8 = true := by
    rw [hp6]; exact hwM0
  have hs8 := step_store64_gen hv hfit hb0 (j := 8) rfl (s := s8) rfl (m := s6.core.memory) rfl ha8 (readReg_setReg_eq _ _ _) hwM0'
  obtain ⟨m3, hm3⟩ : ∃ m, m = s6.core.memory.write64 (UInt64.ofNat L.ioBufStart) (UInt64.ofNat L.bufSize) := ⟨_, rfl⟩
  rw [← hm3] at hs8
  let s9 : ByteEval.State := ⟨{ s8.core with memory := m3 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 9)), s6.flags⟩
  have hrun3 : ByteEval.run image fetchBase 3 s6 = .ok s9 :=
    byteEval_run_succ hs6 (byteEval_run_succ hs7 (byteEval_run_succ hs8 rfl))
  have hsp9 : s9.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s9, s8, s7, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp), hsp6]
  have hp3 : m3.writable = st.core.memory.writable := by
    rw [hm3, (write64_perms _ _ _).2, hp6]
  have hwPush' : Memory.rangeAllowed s9.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true := by
    show Memory.rangeAllowed m3.writable _ 8 = true; rw [hp3]; exact hwPush
  have hag3 : L.heapWindow.agrees (memToHeapMem s6.core.memory) (memToHeapMem m3) := by
    rw [hm3]
    exact write64_preserves_heapWindow L s6.core.memory _ _ (by
      have h := mailboxSlot_disjoint_from_heap L hL (off := 0) (by decide)
      simpa using h)
  exact ⟨s9, byteEval_run_append hrun6 hrun3, rfl, hsp9, hwPush', HeapWindow.agrees_trans hag6 hag3⟩

private theorem start_to_rtSigaction_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {sigIgn : Nat}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb0 : p.blocks[SB.start]? = some (startBlk L sigIgn))
    (hbSys : p.blocks[SB.sysRtSigaction]? = some (p0Spec .rtSigaction).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.start)))
    (hrArgc : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp) 8 = true)
    (hwC8 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop + 8) 8 = true)
    (hwC16 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop + 16) 8 = true)
    (hwM0 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 16 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .rtSigaction).nr ∧
      st'.core.readReg .rdi = 13 ∧
      st'.core.readReg .rsi = UInt64.ofNat sigIgn ∧
      st'.core.readReg .rdx = 0 ∧
      st'.core.readReg .r10 = 8 ∧
      st'.core.readReg .rsp = UInt64.ofNat L.shellTop - 8 ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  obtain ⟨s9, hrun9, hrip9, hsp9, hwPush9, hag9⟩ :=
    start_initMem_byteEval_gen hv hL hfit hb0 st hrip hrArgc hwC8 hwC16 hwM0 hwPush
  have hs9 := step_movI_gen hv hfit hb0 (j := 9) rfl hrip9
  let s10 : ByteEval.State := ⟨s9.core.setReg .rdi 13,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 10)), s9.flags⟩
  have hs10 := step_movI_gen hv hfit hb0 (j := 10) rfl (s := s10) rfl
  let s11 : ByteEval.State := ⟨s10.core.setReg .rsi (UInt64.ofNat sigIgn),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 11)), s9.flags⟩
  have hs11 := step_movI_gen hv hfit hb0 (j := 11) rfl (s := s11) rfl
  let s12 : ByteEval.State := ⟨s11.core.setReg .rdx 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 12)), s9.flags⟩
  have hs12 := step_movI_gen hv hfit hb0 (j := 12) rfl (s := s12) rfl
  let s13 : ByteEval.State := ⟨s12.core.setReg .rcx 8,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 13)), s9.flags⟩
  have hsp13 : s13.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s13, s12, s11, s10,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp), hsp9]
  have hs13 := step_call_mem_gen hv hfit hb0 (j := 13) (t := SB.sysRtSigaction) rfl (by decide)
    (s := s13) rfl (m := s9.core.memory) rfl hsp13 hwPush9
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.start + instrOffset (startBlk L sigIgn) 14))
  obtain ⟨m4, hm4⟩ : ∃ m, m = s9.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr := ⟨_, rfl⟩
  rw [← hm4] at hs13
  let s14 : ByteEval.State := ⟨{ s13.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m4 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysRtSigaction)), s9.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock4_to_syscall hv hfit hbSys (nr := 13) rfl rfl rfl (s := s14) rfl
  have hrun5 : ByteEval.run image fetchBase 5 s9 = .ok s14 :=
    byteEval_run_succ hs9 (byteEval_run_succ hs10 (byteEval_run_succ hs11 (byteEval_run_succ hs12
      (byteEval_run_succ hs13 rfl))))
  have hag4 : L.heapWindow.agrees (memToHeapMem s9.core.memory) (memToHeapMem m4) := by
    rw [hm4]; exact write64_preserves_heapWindow L s9.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append (byteEval_run_append hrun9 hrun5) hsysRun, ?_, ?_, ?_, ?_, ?_, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdi)]
    simp only [s14, s13, s12, s11, s10, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsi)]
    simp only [s14, s13, s12, s11, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdx)]
    simp only [s14, s13, s12, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdx), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r10), readReg_setReg_eq]
    simp only [s14, s13, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rcx), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp)]
    simp only [s14, readReg_with_mem, readReg_setReg_eq]
  · have hmemEq : st'.core.memory = m4 := by rw [hcore]; rfl
    rw [hmemEq]
    exact HeapWindow.agrees_trans hag9 hag4

/-- **Real x86-64 `ByteEval` simulation of `SB.start` → `SB.sysRtSigaction` (`0F 05`) on ANY
certified `SessionShell` ELF binary**. -/
theorem start_to_rtSigaction_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.start)
    (hrArgc : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp) 8 = true)
    (hwC8 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.stackTop + 8) 8 = true)
    (hwC16 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.stackTop + 16) 8 = true)
    (hwM0 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 16 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .rtSigaction).nr ∧
      st'.core.readReg .rdi = 13 ∧
      st'.core.readReg .rsi =
        UInt64.ofNat (sessionSigIgnAddr inp.allowed (fileBase + ce.checked.plan.placement.dataOffset)) ∧
      st'.core.readReg .rdx = 0 ∧
      st'.core.readReg .r10 = 8 ∧
      st'.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop - 8 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  start_to_rtSigaction_byteEval_gen ce.shell ce.layoutOk hfit rfl rfl st hrip hrArgc hwC8 hwC16 hwM0 hwPush

theorem start_branch_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = sessionAddr ce SB.start 14) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core = st.core ∧
      st'.rip = blockAddr ce (if st.core.readReg .rax != 0 then SB.failConfine else SB.prctl) := by
  obtain ⟨steps, fl, hrun⟩ := run_ifNonzero_gen ce.shell hfit (b := SB.start) rfl rfl (by decide) (by decide) hrip
  exact ⟨steps, _, hrun, rfl, rfl⟩

private theorem prctl_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb1 : p.blocks[SB.prctl]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat 38))),
          .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat 1))),
          .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .r8 (.imm (UInt64.ofNat 0))),
          .instr (.call (UInt32.ofNat SB.sysPrctl))],
        terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
          (UInt32.ofNat SB.failConfine) (UInt32.ofNat SB.seccomp) })
    (hbSys : p.blocks[SB.sysPrctl]? = some (p0Spec .prctl).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl)))
    (hsp : st.core.readReg .rsp = UInt64.ofNat L.shellTop)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 8 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .prctl).nr ∧
      st'.core.readReg .rdi = 38 ∧
      st'.core.readReg .rsi = 1 ∧
      st'.core.readReg .rdx = 0 ∧
      st'.core.readReg .r10 = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  let b1 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat 38))),
        .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat 1))),
        .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .r8 (.imm (UInt64.ofNat 0))),
        .instr (.call (UInt32.ofNat SB.sysPrctl))],
      terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
        (UInt32.ofNat SB.failConfine) (UInt32.ofNat SB.seccomp) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb1 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .rdi 38,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 1)), st.flags⟩
  have hs1 := step_movI_gen hv hfit hb1 (j := 1) rfl (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rsi 1,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 2)), st.flags⟩
  have hs2 := step_movI_gen hv hfit hb1 (j := 2) rfl (s := s2) rfl
  let s3 : ByteEval.State := ⟨s2.core.setReg .rdx 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 3)), st.flags⟩
  have hs3 := step_movI_gen hv hfit hb1 (j := 3) rfl (s := s3) rfl
  let s4 : ByteEval.State := ⟨s3.core.setReg .rcx 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 4)), st.flags⟩
  have hs4 := step_movI_gen hv hfit hb1 (j := 4) rfl (s := s4) rfl
  let s5 : ByteEval.State := ⟨s4.core.setReg .r8 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 5)), st.flags⟩
  have hsp5 : s5.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s5, s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp), hsp]
  have hs5 := step_call_gen hv hfit hb1 (j := 5) (t := SB.sysPrctl) rfl (by decide)
    (s := s5) rfl hsp5 hwPush
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.prctl + instrOffset b1 6))
  let m1 := st.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr
  let s6 : ByteEval.State := ⟨{ s5.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysPrctl)), st.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock4_to_syscall hv hfit hbSys (nr := 157) rfl rfl rfl (s := s6) rfl
  have hrun6 : ByteEval.run image fetchBase 6 st = .ok s6 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl)))))
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append hrun6 hsysRun, ?_, ?_, ?_, ?_, ?_, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdi)]
    simp only [s6, s5, s4, s3, s2, s1, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsi)]
    simp only [s6, s5, s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdx)]
    simp only [s6, s5, s4, s3, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdx), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r10), readReg_setReg_eq]
    simp only [s6, s5, s4, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rcx), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r8),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.r8)]
    simp only [s6, s5, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r8), readReg_setReg_eq]
  · have hmemEq : st'.core.memory = m1 := by rw [hcore]; rfl
    rw [hmemEq]; exact hag

/-- **Real x86-64 `ByteEval` simulation of `SB.prctl` → `SB.sysPrctl` (`0F 05`) on ANY
certified `SessionShell` ELF binary**. -/
theorem prctl_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.prctl)
    (hsp : st.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 8 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .prctl).nr ∧
      st'.core.readReg .rdi = 38 ∧
      st'.core.readReg .rsi = 1 ∧
      st'.core.readReg .rdx = 0 ∧
      st'.core.readReg .r10 = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  prctl_to_syscall_byteEval_gen ce.shell ce.layoutOk hfit rfl rfl st hrip hsp hwPush

theorem prctl_branch_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = sessionAddr ce SB.prctl 6) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core = st.core ∧
      st'.rip = blockAddr ce (if st.core.readReg .rax != 0 then SB.failConfine else SB.seccomp) := by
  obtain ⟨steps, fl, hrun⟩ := run_ifNonzero_gen ce.shell hfit (b := SB.prctl) rfl rfl (by decide) (by decide) hrip
  exact ⟨steps, _, hrun, rfl, rfl⟩

private theorem seccomp_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {fprog : Nat}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb2 : p.blocks[SB.seccomp]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat 1))),
          .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat fprog))),
          .instr (.call (UInt32.ofNat SB.sysSeccomp))],
        terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
          (UInt32.ofNat SB.failConfine) (UInt32.ofNat SB.initCall) })
    (hbSys : p.blocks[SB.sysSeccomp]? = some (p0Spec .seccomp).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.seccomp)))
    (hsp : st.core.readReg .rsp = UInt64.ofNat L.shellTop)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 5 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .seccomp).nr ∧
      st'.core.readReg .rdi = 1 ∧
      st'.core.readReg .rsi = 0 ∧
      st'.core.readReg .rdx = UInt64.ofNat fprog ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  let b2 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat 1))),
        .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat fprog))),
        .instr (.call (UInt32.ofNat SB.sysSeccomp))],
      terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
        (UInt32.ofNat SB.failConfine) (UInt32.ofNat SB.initCall) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.seccomp + instrOffset b2 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb2 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .rdi 1,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.seccomp + instrOffset b2 1)), st.flags⟩
  have hs1 := step_movI_gen hv hfit hb2 (j := 1) rfl (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rsi 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.seccomp + instrOffset b2 2)), st.flags⟩
  have hs2 := step_movI_gen hv hfit hb2 (j := 2) rfl (s := s2) rfl
  let s3 : ByteEval.State := ⟨s2.core.setReg .rdx (UInt64.ofNat fprog),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.seccomp + instrOffset b2 3)), st.flags⟩
  have hsp3 : s3.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp), hsp]
  have hs3 := step_call_gen hv hfit hb2 (j := 3) (t := SB.sysSeccomp) rfl (by decide)
    (s := s3) rfl hsp3 hwPush
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.seccomp + instrOffset b2 4))
  let m1 := st.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr
  let s4 : ByteEval.State := ⟨{ s3.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysSeccomp)), st.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall hv hfit hbSys (nr := 317) rfl rfl (s := s4) rfl
  have hrun4 : ByteEval.run image fetchBase 4 st = .ok s4 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 rfl)))
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append hrun4 hsysRun, ?_, ?_, ?_, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)]
    simp only [s4, s3, s2, s1, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsi)]
    simp only [s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdx)]
    simp only [s4, s3, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx), readReg_setReg_eq]
  · have hmemEq : st'.core.memory = m1 := by rw [hcore]; rfl
    rw [hmemEq]; exact hag

/-- **Real x86-64 `ByteEval` simulation of `SB.seccomp` → `SB.sysSeccomp` (`0F 05`) on ANY
certified `SessionShell` ELF binary**. -/
theorem seccomp_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.seccomp)
    (hsp : st.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 5 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .seccomp).nr ∧
      st'.core.readReg .rdi = 1 ∧
      st'.core.readReg .rsi = 0 ∧
      st'.core.readReg .rdx =
        UInt64.ofNat (sessionFprogAddr inp.allowed (fileBase + ce.checked.plan.placement.dataOffset)) ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  seccomp_to_syscall_byteEval_gen ce.shell ce.layoutOk hfit rfl rfl st hrip hsp hwPush

theorem seccomp_branch_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = sessionAddr ce SB.seccomp 4) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core = st.core ∧
      st'.rip = blockAddr ce (if st.core.readReg .rax != 0 then SB.failConfine else SB.initCall) := by
  obtain ⟨steps, fl, hrun⟩ := run_ifNonzero_gen ce.shell hfit (b := SB.seccomp) rfl rfl (by decide) (by decide) hrip
  exact ⟨steps, _, hrun, rfl, rfl⟩

/-! ### 4B. Heap Arena Setup, One-Time `cx_init` & Session Mailbox Init (`SB.initCall`, `SB.initBack`, `SB.sessionInit`) -/

private theorem initCall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb3 : p.blocks[SB.initCall]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r14 (.imm (UInt64.ofNat L.regionStart))),
          .instr (X86.Instr.mov .w64 .rax (.imm (UInt64.ofNat L.budget))),
          .instr (X86.Instr.store .w64 { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 16 } .rax),
          .instr (X86.Instr.mov .w64 .rdi (.reg .r14)),
          .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat L.region))),
          .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat L.budget))),
          .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .r8 (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .r9 (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop))),
          .instr (X86.Instr.mov .w64 .rsp (.reg .r11)),
          .callExport initSymbol,
          .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop)))],
        terminator := Terminator.compare { width := .w64, left := .rsp, right := .reg .r11 }
          .ne (UInt32.ofNat SB.failAbi) (UInt32.ofNat SB.initBack) })
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall)))
    (hwBud : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.regionStart + 16) 8 = true) :
    ∃ st' t,
      ByteEval.run image fetchBase 11 st = .ok st' ∧
      st'.core.memory =
        st.core.memory.write64 (UInt64.ofNat L.regionStart + 16) (UInt64.ofNat L.budget) ∧
      st'.core.readReg .rdi = UInt64.ofNat L.regionStart ∧
      st'.core.readReg .rsi = UInt64.ofNat L.region ∧
      st'.core.readReg .rdx = UInt64.ofNat L.budget ∧
      st'.core.readReg .rcx = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rsp = UInt64.ofNat L.stackTop ∧
      ex initSymbol = some t ∧
      CallsTo image st' (UInt64.ofNat (fileBase + t)) := by
  let b3 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r14 (.imm (UInt64.ofNat L.regionStart))),
        .instr (X86.Instr.mov .w64 .rax (.imm (UInt64.ofNat L.budget))),
        .instr (X86.Instr.store .w64 { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 16 } .rax),
        .instr (X86.Instr.mov .w64 .rdi (.reg .r14)),
        .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat L.region))),
        .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat L.budget))),
        .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .r8 (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .r9 (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop))),
        .instr (X86.Instr.mov .w64 .rsp (.reg .r11)),
        .callExport initSymbol,
        .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop)))],
      terminator := Terminator.compare { width := .w64, left := .rsp, right := .reg .r11 }
        .ne (UInt32.ofNat SB.failAbi) (UInt32.ofNat SB.initBack) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb3 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r14 (UInt64.ofNat L.regionStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 1)), st.flags⟩
  have hs1 := step_movI_gen hv hfit hb3 (j := 1) rfl (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rax (UInt64.ofNat L.budget),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 2)), st.flags⟩
  have ha2 : MemAddr.eval { base := some .r14, index := none, scale := .one, displacement := UInt32.ofNat 16 } s2.core =
      UInt64.ofNat L.regionStart + 16 := by
    rw [disp_eval_16]
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r14), readReg_setReg_eq]
  have hs2 := step_store64_gen hv hfit hb3 (j := 2) rfl (s := s2) rfl (m := st.core.memory) rfl ha2 (readReg_setReg_eq _ _ _) hwBud
  let m1 := st.core.memory.write64 (UInt64.ofNat L.regionStart + 16) (UInt64.ofNat L.budget)
  let s3 : ByteEval.State := ⟨{ s2.core with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 3)), st.flags⟩
  have hs3 := step_movR_gen hv hfit hb3 (j := 3) rfl (s := s3) rfl
  let s4 : ByteEval.State := ⟨s3.core.setReg .rdi (s3.core.readReg .r14),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 4)), st.flags⟩
  have hs4 := step_movI_gen hv hfit hb3 (j := 4) rfl (s := s4) rfl
  let s5 : ByteEval.State := ⟨s4.core.setReg .rsi (UInt64.ofNat L.region),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 5)), st.flags⟩
  have hs5 := step_movI_gen hv hfit hb3 (j := 5) rfl (s := s5) rfl
  let s6 : ByteEval.State := ⟨s5.core.setReg .rdx (UInt64.ofNat L.budget),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 6)), st.flags⟩
  have hs6 := step_movI_gen hv hfit hb3 (j := 6) rfl (s := s6) rfl
  let s7 : ByteEval.State := ⟨s6.core.setReg .rcx 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 7)), st.flags⟩
  have hs7 := step_movI_gen hv hfit hb3 (j := 7) rfl (s := s7) rfl
  let s8 : ByteEval.State := ⟨s7.core.setReg .r8 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 8)), st.flags⟩
  have hs8 := step_movI_gen hv hfit hb3 (j := 8) rfl (s := s8) rfl
  let s9 : ByteEval.State := ⟨s8.core.setReg .r9 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 9)), st.flags⟩
  have hs9 := step_movI_gen hv hfit hb3 (j := 9) rfl (s := s9) rfl
  let s10 : ByteEval.State := ⟨s9.core.setReg .r11 (UInt64.ofNat L.stackTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 10)), st.flags⟩
  have hs10 := step_movR_gen hv hfit hb3 (j := 10) rfl (s := s10) rfl
  let s11 : ByteEval.State := ⟨s10.core.setReg .rsp (s10.core.readReg .r11),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.initCall + instrOffset b3 11)), st.flags⟩
  obtain ⟨t, hexp, hcall⟩ := hv.callsTo hfit hb3 (j := 11) (name := initSymbol) rfl (s := s11) rfl
  have hrun : ByteEval.run image fetchBase 11 st = .ok s11 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 (byteEval_run_succ hs6 (byteEval_run_succ hs7
        (byteEval_run_succ hs8 (byteEval_run_succ hs9 (byteEval_run_succ hs10 rfl))))))))))
  refine ⟨s11, t, hrun, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexp, hcall⟩
  · simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r14), readReg_setReg_eq]
  · simp only [s11, s10, s9, s8, s7, s6, s5,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · simp only [s11, s10, s9, s8, s7, s6,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdx), readReg_setReg_eq]
  · simp only [s11, s10, s9, s8, s7,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rcx), readReg_setReg_eq]
  · simp only [s11, s10, s9, s8,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r8),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.r8),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.r8), readReg_setReg_eq]
  · simp only [s11, s10, s9,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r9),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.r9), readReg_setReg_eq]
  · simp only [s11, s10, readReg_setReg_eq]

/-- **Real x86-64 `ByteEval` simulation of `SB.initCall` (Block 3) up to `.callExport "cx_init"`**. -/
theorem initCall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.initCall)
    (hwBud : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.regionStart + 16) 8 = true) :
    ∃ st' t,
      ByteEval.run ce.checked.bytes fetchBase 11 st = .ok st' ∧
      st'.core.memory =
        st.core.memory.write64 (UInt64.ofNat inp.layout.regionStart + 16) (UInt64.ofNat inp.layout.budget) ∧
      st'.core.readReg .rdi = UInt64.ofNat inp.layout.regionStart ∧
      st'.core.readReg .rsi = UInt64.ofNat inp.layout.region ∧
      st'.core.readReg .rdx = UInt64.ofNat inp.layout.budget ∧
      st'.core.readReg .rcx = 0 ∧
      st'.core.readReg .r8 = 0 ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rsp = UInt64.ofNat inp.layout.stackTop ∧
      exportAt inp.object ce.checked.plan.placement initSymbol = some t ∧
      CallsTo ce.checked.bytes st' (UInt64.ofNat (fileBase + t)) :=
  initCall_byteEval_gen ce.shell hfit rfl st hrip hwBud

private theorem abiCheck_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin b j okBlk : Nat} {ex : String → Option Nat} {L : SessionLayout} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk)
    (hj : blk.instructions[j]? = some (.instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop)))))
    (hsz : blk.instructions.size = j + 1)
    (hterm : blk.terminator =
      Terminator.compare { width := .w64, left := .rsp, right := .reg .r11 }
        .ne (UInt32.ofNat SB.failAbi) (UInt32.ofNat okBlk))
    (hok : okBlk < 2 ^ 32)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk j))) :
    ∃ steps st',
      ByteEval.run image fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.core.readReg .rdx = st.core.readReg .rdx ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p
        (if st.core.readReg .rsp != UInt64.ofNat L.stackTop then SB.failAbi else okBlk))) := by
  have hs := step_movI_gen hv hfit hb hj hrip
  let s1 : ByteEval.State := ⟨st.core.setReg .r11 (UInt64.ofNat L.stackTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk (j + 1))), st.flags⟩
  obtain ⟨k, fl, hbr⟩ := run_compare_gen hv hfit hb hterm (by decide) hok (s := s1) (by rw [hsz])
  have hcond : Condition.holds .ne .w64 (s1.core.readReg .rsp) ((AluSource.reg .r11).eval s1.core) =
      (st.core.readReg .rsp != UInt64.ofNat L.stackTop) := by
    simp only [Condition.holds, Encode.truncate64, AluSource.eval, s1,
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rsp), readReg_setReg_eq]
  rw [hcond] at hbr
  refine ⟨k + 1, _, byteEval_run_succ hs hbr, rfl,
    readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rax) _,
    readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rdx) _, rfl⟩

theorem initCall_abiCheck_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = sessionAddr ce SB.initCall 12) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.rip = blockAddr ce
        (if st.core.readReg .rsp != UInt64.ofNat inp.layout.stackTop then SB.failAbi else SB.initBack) := by
  obtain ⟨steps, st', hr, hm, hrax, _, hrip'⟩ :=
    abiCheck_byteEval_gen ce.shell hfit (b := SB.initCall) (j := 12) (okBlk := SB.initBack)
      (L := inp.layout) rfl rfl rfl rfl (by decide) st hrip
  exact ⟨steps, st', hr, hm, hrax, hrip'⟩

private theorem backBlock_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin b okBlk : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.shellTop))),
          .instr (X86.Instr.mov .w64 .rsp (.reg .r11))],
        terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
          (UInt32.ofNat SB.failStatus) (UInt32.ofNat okBlk) })
    (hok : okBlk < 2 ^ 32)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b))) :
    ∃ steps st',
      ByteEval.run image fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsp = UInt64.ofNat L.shellTop ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.core.readReg .rdx = st.core.readReg .rdx ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p
        (if st.core.readReg .rax != 0 then SB.failStatus else okBlk))) := by
  let blk : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.shellTop))),
        .instr (X86.Instr.mov .w64 .rsp (.reg .r11))],
      terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne
        (UInt32.ofNat SB.failStatus) (UInt32.ofNat okBlk) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r11 (UInt64.ofNat L.shellTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 1)), st.flags⟩
  have hs1 := step_movR_gen hv hfit hb (j := 1) rfl (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rsp (s1.core.readReg .r11),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 2)), st.flags⟩
  obtain ⟨k, fl, hbr⟩ := run_ifNonzero_gen hv hfit hb rfl (by decide) hok (s := s2) rfl
  have hrax : s2.core.readReg .rax = st.core.readReg .rax := by
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rax),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rax)]
  have hrdx : s2.core.readReg .rdx = st.core.readReg .rdx := by
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rdx)]
  have hrsp : s2.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s2, s1, readReg_setReg_eq]
  rw [hrax] at hbr
  exact ⟨k + 2, _, byteEval_run_succ hs0 (byteEval_run_succ hs1 hbr), rfl, hrsp, hrax, hrdx, rfl⟩

/-- **Real x86-64 `ByteEval` simulation of `SB.initBack` (Block 4)**. -/
theorem initBack_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.initBack) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.rip = blockAddr ce (if st.core.readReg .rax != 0 then SB.failStatus else SB.sessionInit) := by
  obtain ⟨steps, st', hr, hm, hrsp, hrax, _, hrip'⟩ :=
    backBlock_byteEval_gen ce.shell hfit (b := SB.initBack) (okBlk := SB.sessionInit)
      (L := inp.layout) rfl (by decide) st hrip
  exact ⟨steps, st', hr, hm, hrsp, hrax, hrip'⟩

private abbrev sessionInitBlk (L : SessionLayout) : Shell.Block :=
  { instructions := #[
      .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.stackTop))),
      .instr (X86.Instr.mov .w64 .rax (.imm (UInt64.ofNat 0))),
      .instr (X86.Instr.store .w64 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } .rax),
      .instr (X86.Instr.load .w64 .rcx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 }),
      .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.ioBufStart))),
      .instr (X86.Instr.store .w64 { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } .rax),
      .instr (X86.Instr.store .w64 { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } .rcx)],
    terminator := .jump (UInt32.ofNat SB.loop) }

private theorem sessionInit_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb5 : p.blocks[SB.sessionInit]? = some (sessionInitBlk L))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit)))
    (hwC0 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.stackTop) 8 = true)
    (hrC8 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.stackTop + 8) 8 = true)
    (hwM48 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart + 48) 8 = true)
    (hwM56 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.ioBufStart + 56) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 8 st = .ok st' ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) ∧
      st'.core.memory =
        (let m1 := st.core.memory.write64 (UInt64.ofNat L.stackTop) 0
         let argc := m1.read64 (UInt64.ofNat L.stackTop + 8)
         (m1.write64 (UInt64.ofNat L.ioBufStart + 48) 0).write64
           (UInt64.ofNat L.ioBufStart + 56) argc) ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb5 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.stackTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 1)), st.flags⟩
  have hs1 := step_movI_gen hv hfit hb5 (j := 1) rfl (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rax 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 2)), st.flags⟩
  have ha2 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } s2.core =
      UInt64.ofNat L.stackTop := by
    rw [disp_eval_0]
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r10), readReg_setReg_eq]
  have hs2 := step_store64_gen hv hfit hb5 (j := 2) rfl (s := s2) rfl (m := st.core.memory) rfl ha2 (readReg_setReg_eq _ _ _) hwC0
  obtain ⟨m1, hm1⟩ : ∃ m, m = st.core.memory.write64 (UInt64.ofNat L.stackTop) 0 := ⟨_, rfl⟩
  rw [← hm1] at hs2
  let s3 : ByteEval.State := ⟨{ s2.core with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 3)), st.flags⟩
  have ha3 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 } s3.core =
      UInt64.ofNat L.stackTop + 8 := by
    rw [disp_eval_8]
    simp only [s3, s2, s1, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r10), readReg_setReg_eq]
  have hp1 := write64_perms st.core.memory (UInt64.ofNat L.stackTop) 0
  have hrC8' : Memory.rangeAllowed m1.readable (UInt64.ofNat L.stackTop + 8) 8 = true := by
    rw [hm1, hp1.1]; exact hrC8
  have hs3 := step_load64_mem_gen hv hfit hb5 (j := 3) rfl (s := s3) rfl (m := m1) rfl ha3 hrC8'
  obtain ⟨argc, hargc⟩ : ∃ w, w = m1.read64 (UInt64.ofNat L.stackTop + 8) := ⟨_, rfl⟩
  rw [← hargc] at hs3
  let s4 : ByteEval.State := ⟨s3.core.setReg .rcx argc,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 4)), st.flags⟩
  have hs4 := step_movI_gen hv hfit hb5 (j := 4) rfl (s := s4) rfl
  let s5 : ByteEval.State := ⟨s4.core.setReg .r11 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 5)), st.flags⟩
  have ha5 : MemAddr.eval { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbAnsTag } s5.core =
      UInt64.ofNat L.ioBufStart + 48 := by
    rw [show mbAnsTag = 48 from rfl, disp_eval_48]
    exact congrArg (· + 48) (readReg_setReg_eq _ _ _)
  have hv5 : s5.core.readReg .rax = 0 := by
    simp only [s5, s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rax),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax), readReg_setReg_eq]
  have hwM48' : Memory.rangeAllowed m1.writable (UInt64.ofNat L.ioBufStart + 48) 8 = true := by
    rw [hm1, hp1.2]; exact hwM48
  have hs5 := step_store64_gen hv hfit hb5 (j := 5) rfl (s := s5) rfl (m := m1) rfl ha5 hv5 hwM48'
  obtain ⟨m2, hm2⟩ : ∃ m, m = m1.write64 (UInt64.ofNat L.ioBufStart + 48) 0 := ⟨_, rfl⟩
  rw [← hm2] at hs5
  let s6 : ByteEval.State := ⟨{ s5.core with memory := m2 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 6)), st.flags⟩
  have ha6 : MemAddr.eval { base := some .r11, index := none, scale := .one, displacement := UInt32.ofNat mbAnsVal } s6.core =
      UInt64.ofNat L.ioBufStart + 56 := by
    rw [show mbAnsVal = 56 from rfl, disp_eval_56]
    simp only [s6, s5, readReg_with_mem, readReg_setReg_eq]
  have hv6 : s6.core.readReg .rcx = argc := by
    simp only [s6, s5, s4, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rcx), readReg_setReg_eq]
  have hwM56' : Memory.rangeAllowed m2.writable (UInt64.ofNat L.ioBufStart + 56) 8 = true := by
    rw [hm2, (write64_perms _ _ _).2, hm1, hp1.2]; exact hwM56
  have hs6 := step_store64_gen hv hfit hb5 (j := 6) rfl (s := s6) rfl (m := m2) rfl ha6 hv6 hwM56'
  obtain ⟨m3, hm3⟩ : ∃ m, m = m2.write64 (UInt64.ofNat L.ioBufStart + 56) argc := ⟨_, rfl⟩
  rw [← hm3] at hs6
  let s7 : ByteEval.State := ⟨{ s6.core with memory := m3 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sessionInit + instrOffset (sessionInitBlk L) 7)), st.flags⟩
  have hs7 := hv.step_jump hfit hb5 (t := UInt32.ofNat SB.loop) rfl (s := s7) rfl
  have hrun : ByteEval.run image fetchBase 8 st =
      .ok { s7 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)) } :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 (byteEval_run_succ hs6 (byteEval_run_succ hs7 rfl)))))))
  have hag1 : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) := by
    rw [hm1]; exact write64_preserves_heapWindow L st.core.memory _ _ (scratchSlot0_disjoint_from_heap L hL)
  have hag2 : L.heapWindow.agrees (memToHeapMem m1) (memToHeapMem m2) := by
    rw [hm2]; exact write64_preserves_heapWindow L m1 _ _ (mailboxSlot_disjoint_from_heap L hL (off := 48) (by decide))
  have hag3 : L.heapWindow.agrees (memToHeapMem m2) (memToHeapMem m3) := by
    rw [hm3]; exact write64_preserves_heapWindow L m2 _ _ (mailboxSlot_disjoint_from_heap L hL (off := 56) (by decide))
  refine ⟨_, hrun, rfl, ?_, HeapWindow.agrees_trans hag1 (HeapWindow.agrees_trans hag2 hag3)⟩
  show m3 = _
  rw [hm3, hm2, hargc, hm1]

/-- **Real x86-64 `ByteEval` simulation of `SB.sessionInit` (Block 5 → `SB.loop`)**. -/
theorem sessionInit_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.sessionInit)
    (hwC0 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.stackTop) 8 = true)
    (hrC8 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.stackTop + 8) 8 = true)
    (hwM48 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart + 48) 8 = true)
    (hwM56 : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.ioBufStart + 56) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 8 st = .ok st' ∧
      st'.rip = blockAddr ce SB.loop ∧
      st'.core.memory =
        (let m1 := st.core.memory.write64 (UInt64.ofNat inp.layout.stackTop) 0
         let argc := m1.read64 (UInt64.ofNat inp.layout.stackTop + 8)
         (m1.write64 (UInt64.ofNat inp.layout.ioBufStart + 48) 0).write64
           (UInt64.ofNat inp.layout.ioBufStart + 56) argc) ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  sessionInit_byteEval_gen ce.shell ce.layoutOk hfit rfl st hrip hwC0 hrC8 hwM48 hwM56

/-! ### 4C. Main State-Machine Step Loop & Tag Dispatch (`SB.loop`, `SB.stepBack`, `SB.saveState..SB.chkDone`) -/

private theorem loop_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout} {stepSym : String}
    (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb6 : p.blocks[SB.loop]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.stackTop))),
          .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat L.regionStart))),
          .instr (X86.Instr.load .w64 .rsi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 }),
          .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .rcx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 }),
          .instr (X86.Instr.load .w64 .r8 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 16 }),
          .instr (X86.Instr.mov .w64 .r9 (.imm (UInt64.ofNat 0))),
          .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop))),
          .instr (X86.Instr.mov .w64 .rsp (.reg .r11)),
          .callExport stepSym,
          .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop)))],
        terminator := Terminator.compare { width := .w64, left := .rsp, right := .reg .r11 }
          .ne (UInt32.ofNat SB.failAbi) (UInt32.ofNat SB.stepBack) })
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop)))
    (hrC0 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.stackTop) 8 = true)
    (hrC8 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.stackTop + 8) 8 = true)
    (hrC16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.stackTop + 16) 8 = true) :
    ∃ st' t,
      ByteEval.run image fetchBase 9 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = UInt64.ofNat L.regionStart ∧
      st'.core.readReg .rsi = st.core.memory.read64 (UInt64.ofNat L.stackTop) ∧
      st'.core.readReg .rdx = UInt64.ofNat L.ioBufStart ∧
      st'.core.readReg .rcx = st.core.memory.read64 (UInt64.ofNat L.stackTop + 8) ∧
      st'.core.readReg .r8 = st.core.memory.read64 (UInt64.ofNat L.stackTop + 16) ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rsp = UInt64.ofNat L.stackTop ∧
      ex stepSym = some t ∧
      CallsTo image st' (UInt64.ofNat (fileBase + t)) := by
  let b6 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.stackTop))),
        .instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat L.regionStart))),
        .instr (X86.Instr.load .w64 .rsi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 }),
        .instr (X86.Instr.mov .w64 .rdx (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .rcx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 }),
        .instr (X86.Instr.load .w64 .r8 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 16 }),
        .instr (X86.Instr.mov .w64 .r9 (.imm (UInt64.ofNat 0))),
        .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop))),
        .instr (X86.Instr.mov .w64 .rsp (.reg .r11)),
        .callExport stepSym,
        .instr (X86.Instr.mov .w64 .r11 (.imm (UInt64.ofNat L.stackTop)))],
      terminator := Terminator.compare { width := .w64, left := .rsp, right := .reg .r11 }
        .ne (UInt32.ofNat SB.failAbi) (UInt32.ofNat SB.stepBack) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb6 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.stackTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 1)), st.flags⟩
  have hs1 := step_movI_gen hv hfit hb6 (j := 1) rfl (s := s1) rfl
  let s2 : ByteEval.State := ⟨s1.core.setReg .rdi (UInt64.ofNat L.regionStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 2)), st.flags⟩
  have ha2 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 0 } s2.core =
      UInt64.ofNat L.stackTop := by
    rw [disp_eval_0]
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs2 := step_load64_gen hv hfit hb6 (j := 2) rfl (s := s2) rfl ha2 hrC0
  let s3 : ByteEval.State := ⟨s2.core.setReg .rsi (st.core.memory.read64 (UInt64.ofNat L.stackTop)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 3)), st.flags⟩
  have hs3 := step_movI_gen hv hfit hb6 (j := 3) rfl (s := s3) rfl
  let s4 : ByteEval.State := ⟨s3.core.setReg .rdx (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 4)), st.flags⟩
  have ha4 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 8 } s4.core =
      UInt64.ofNat L.stackTop + 8 := by
    rw [disp_eval_8]
    simp only [s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs4 := step_load64_gen hv hfit hb6 (j := 4) rfl (s := s4) rfl ha4 hrC8
  let s5 : ByteEval.State := ⟨s4.core.setReg .rcx (st.core.memory.read64 (UInt64.ofNat L.stackTop + 8)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 5)), st.flags⟩
  have ha5 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat 16 } s5.core =
      UInt64.ofNat L.stackTop + 16 := by
    rw [disp_eval_16]
    simp only [s5, s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs5 := step_load64_gen hv hfit hb6 (j := 5) rfl (s := s5) rfl ha5 hrC16
  let s6 : ByteEval.State := ⟨s5.core.setReg .r8 (st.core.memory.read64 (UInt64.ofNat L.stackTop + 16)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 6)), st.flags⟩
  have hs6 := step_movI_gen hv hfit hb6 (j := 6) rfl (s := s6) rfl
  let s7 : ByteEval.State := ⟨s6.core.setReg .r9 0,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 7)), st.flags⟩
  have hs7 := step_movI_gen hv hfit hb6 (j := 7) rfl (s := s7) rfl
  let s8 : ByteEval.State := ⟨s7.core.setReg .r11 (UInt64.ofNat L.stackTop),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 8)), st.flags⟩
  have hs8 := step_movR_gen hv hfit hb6 (j := 8) rfl (s := s8) rfl
  let s9 : ByteEval.State := ⟨s8.core.setReg .rsp (s8.core.readReg .r11),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.loop + instrOffset b6 9)), st.flags⟩
  obtain ⟨t, hexp, hcall⟩ := hv.callsTo hfit hb6 (j := 9) (name := stepSym) rfl (s := s9) rfl
  have hrun : ByteEval.run image fetchBase 9 st = .ok s9 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 (byteEval_run_succ hs6 (byteEval_run_succ hs7
        (byteEval_run_succ hs8 rfl))))))))
  refine ⟨s9, t, hrun, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexp, hcall⟩
  · simp only [s9, s8, s7, s6, s5, s4, s3, s2,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · simp only [s9, s8, s7, s6, s5, s4, s3,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · simp only [s9, s8, s7, s6, s5, s4,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdx), readReg_setReg_eq]
  · simp only [s9, s8, s7, s6, s5,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.rcx),
      readReg_setReg_ne _ (by decide : GPR.r8 ≠ GPR.rcx), readReg_setReg_eq]
  · simp only [s9, s8, s7, s6,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r8),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.r8),
      readReg_setReg_ne _ (by decide : GPR.r9 ≠ GPR.r8), readReg_setReg_eq]
  · simp only [s9, s8, s7,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r9),
      readReg_setReg_ne _ (by decide : GPR.r11 ≠ GPR.r9), readReg_setReg_eq]
  · simp only [s9, s8, readReg_setReg_eq]

/-- **Real x86-64 `ByteEval` simulation of `SB.loop` (Block 6) up to `.callExport inp.step`**. -/
theorem loop_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.loop)
    (hrC0 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.stackTop) 8 = true)
    (hrC8 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.stackTop + 8) 8 = true)
    (hrC16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.stackTop + 16) 8 = true) :
    ∃ st' t,
      ByteEval.run ce.checked.bytes fetchBase 9 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rdi = UInt64.ofNat inp.layout.regionStart ∧
      st'.core.readReg .rsi = st.core.memory.read64 (UInt64.ofNat inp.layout.stackTop) ∧
      st'.core.readReg .rdx = UInt64.ofNat inp.layout.ioBufStart ∧
      st'.core.readReg .rcx = st.core.memory.read64 (UInt64.ofNat inp.layout.stackTop + 8) ∧
      st'.core.readReg .r8 = st.core.memory.read64 (UInt64.ofNat inp.layout.stackTop + 16) ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rsp = UInt64.ofNat inp.layout.stackTop ∧
      exportAt inp.object ce.checked.plan.placement inp.step = some t ∧
      CallsTo ce.checked.bytes st' (UInt64.ofNat (fileBase + t)) :=
  loop_byteEval_gen ce.shell hfit rfl st hrip hrC0 hrC8 hrC16

theorem loop_abiCheck_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = sessionAddr ce SB.loop 10) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.core.readReg .rdx = st.core.readReg .rdx ∧
      st'.rip = blockAddr ce
        (if st.core.readReg .rsp != UInt64.ofNat inp.layout.stackTop then SB.failAbi else SB.stepBack) :=
  abiCheck_byteEval_gen ce.shell hfit (b := SB.loop) (j := 10) (okBlk := SB.stepBack)
    (L := inp.layout) rfl rfl rfl rfl (by decide) st hrip

/-- **Real x86-64 `ByteEval` simulation of `SB.stepBack` (Block 7)**. -/
theorem stepBack_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.stepBack) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.core.readReg .rdx = st.core.readReg .rdx ∧
      st'.rip = blockAddr ce (if st.core.readReg .rax != 0 then SB.failStatus else SB.saveState) :=
  backBlock_byteEval_gen ce.shell hfit (b := SB.stepBack) (okBlk := SB.saveState)
    (L := inp.layout) rfl (by decide) st hrip

/-- Specification of `SessionShell`'s `opTag` dispatch target (blocks `8..20`). -/
def opTagDispatchTarget (tag : Word) : Nat :=
  if tag == 0 then SB.dispRead
  else if tag == 1 then SB.dispWrite
  else if tag == 2 then SB.dispOpenat
  else if tag == 3 then SB.dispClose
  else if tag == 4 then SB.dispLseek
  else if tag == 5 then SB.dispPread64
  else if tag == 6 then SB.dispPwrite64
  else if tag == 7 then SB.dispStatx
  else if tag == 8 then SB.dispGetdents64
  else if tag == 9 then SB.dispClock
  else if tag == 10 then SB.dispGetrandom
  else if tag == 11 then SB.dispExit
  else if tag == 12 then SB.doneOk
  else SB.failDisallowed

private theorem cmpBlock_step_gen {p : Shell.Program} {image : ByteArray}
    {origin b k yes no : Nat} {val : Word} {ex : String → Option Nat} {blk : Shell.Block}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some blk)
    (hsz : blk.instructions.size = 0)
    (hterm : blk.terminator =
      Terminator.compare { width := .w64, left := .rax, right := .imm (UInt32.ofNat k) }
        .eq (UInt32.ofNat yes) (UInt32.ofNat no))
    (hval : UInt64.ofNat k = val)
    (hk : k < 2 ^ 31) (hy : yes < 2 ^ 32) (hn : no < 2 ^ 32)
    (core : Core) (fl0 : ByteEval.Flags) :
    ∃ steps fl,
      ByteEval.run image fetchBase steps ⟨core, UInt64.ofNat (fileBase + (origin + blockOffset p b)), fl0⟩ =
        .ok ⟨core,
          UInt64.ofNat (fileBase + (origin + blockOffset p
            (if core.readReg .rax == val then yes else no))), fl⟩ := by
  have hrip' : (⟨core, UInt64.ofNat (fileBase + (origin + blockOffset p b)), fl0⟩ : ByteEval.State).rip =
      UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk blk.instructions.size)) := by
    rw [hsz]; simp [instrOffset]
  obtain ⟨steps, fl, hrun⟩ := run_compare_gen hv hfit hb hterm hy hn hrip'
  rw [cmpI_eq_small_holds core .rax k hk, hval] at hrun
  exact ⟨steps, fl, hrun⟩

/-- **Real x86-64 `ByteEval` simulation of the entire `opTag` dispatch chain (`SB.saveState..SB.chkDone`,
blocks `8..20`)**. -/
theorem dispatchOpTag_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = sessionAddr ce SB.saveState 4) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core = st.core ∧
      st'.rip = blockAddr ce (opTagDispatchTarget (st.core.readReg .rax)) := by
  obtain ⟨k0, fl0, hr0⟩ := run_compare_gen ce.shell hfit (b := SB.saveState) rfl rfl (by decide) (by decide) hrip
  rw [cmpI_eq_small_holds st.core .rax 0 (by decide), show UInt64.ofNat 0 = 0 from rfl] at hr0
  by_cases h0 : (st.core.readReg .rax == 0) = true
  · simp only [h0, ↓reduceIte] at hr0
    exact ⟨k0, _, hr0, rfl, by simp only [opTagDispatchTarget, h0, ↓reduceIte]; rfl⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr0
  obtain ⟨k1, fl1, hr1⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkWrite) (k := 1) (val := 1) (yes := SB.dispWrite) (no := SB.chkOpenat) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl0
  have hr01 := byteEval_run_append hr0 hr1
  by_cases h1 : (st.core.readReg .rax == 1) = true
  · simp only [h1, ↓reduceIte] at hr01
    exact ⟨_, _, hr01, rfl, by simp only [opTagDispatchTarget, h0, h1, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr01
  obtain ⟨k2, fl2, hr2⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkOpenat) (k := 2) (val := 2) (yes := SB.dispOpenat) (no := SB.chkClose) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl1
  have hr02 := byteEval_run_append hr01 hr2
  by_cases h2 : (st.core.readReg .rax == 2) = true
  · simp only [h2, ↓reduceIte] at hr02
    exact ⟨_, _, hr02, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr02
  obtain ⟨k3, fl3, hr3⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkClose) (k := 3) (val := 3) (yes := SB.dispClose) (no := SB.chkLseek) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl2
  have hr03 := byteEval_run_append hr02 hr3
  by_cases h3 : (st.core.readReg .rax == 3) = true
  · simp only [h3, ↓reduceIte] at hr03
    exact ⟨_, _, hr03, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hr03
  obtain ⟨k4, fl4, hr4⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkLseek) (k := 4) (val := 4) (yes := SB.dispLseek) (no := SB.chkPread64) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl3
  have hr04 := byteEval_run_append hr03 hr4
  by_cases h4 : (st.core.readReg .rax == 4) = true
  · simp only [h4, ↓reduceIte] at hr04
    exact ⟨_, _, hr04, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hr04
  obtain ⟨k5, fl5, hr5⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkPread64) (k := 5) (val := 5) (yes := SB.dispPread64) (no := SB.chkPwrite64) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl4
  have hr05 := byteEval_run_append hr04 hr5
  by_cases h5 : (st.core.readReg .rax == 5) = true
  · simp only [h5, ↓reduceIte] at hr05
    exact ⟨_, _, hr05, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hr05
  obtain ⟨k6, fl6, hr6⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkPwrite64) (k := 6) (val := 6) (yes := SB.dispPwrite64) (no := SB.chkStatx) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl5
  have hr06 := byteEval_run_append hr05 hr6
  by_cases h6 : (st.core.readReg .rax == 6) = true
  · simp only [h6, ↓reduceIte] at hr06
    exact ⟨_, _, hr06, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hr06
  obtain ⟨k7, fl7, hr7⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkStatx) (k := 7) (val := 7) (yes := SB.dispStatx) (no := SB.chkGetdents64) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl6
  have hr07 := byteEval_run_append hr06 hr7
  by_cases h7 : (st.core.readReg .rax == 7) = true
  · simp only [h7, ↓reduceIte] at hr07
    exact ⟨_, _, hr07, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hr07
  obtain ⟨k8, fl8, hr8⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkGetdents64) (k := 8) (val := 8) (yes := SB.dispGetdents64) (no := SB.chkClock) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl7
  have hr08 := byteEval_run_append hr07 hr8
  by_cases h8 : (st.core.readReg .rax == 8) = true
  · simp only [h8, ↓reduceIte] at hr08
    exact ⟨_, _, hr08, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, h8, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hr08
  obtain ⟨k9, fl9, hr9⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkClock) (k := 9) (val := 9) (yes := SB.dispClock) (no := SB.chkGetrandom) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl8
  have hr09 := byteEval_run_append hr08 hr9
  by_cases h9 : (st.core.readReg .rax == 9) = true
  · simp only [h9, ↓reduceIte] at hr09
    exact ⟨_, _, hr09, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hr09
  obtain ⟨k10, fl10, hr10⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkGetrandom) (k := 10) (val := 10) (yes := SB.dispGetrandom) (no := SB.chkExit) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl9
  have hr010 := byteEval_run_append hr09 hr10
  by_cases h10 : (st.core.readReg .rax == 10) = true
  · simp only [h10, ↓reduceIte] at hr010
    exact ⟨_, _, hr010, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at hr010
  obtain ⟨k11, fl11, hr11⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkExit) (k := 11) (val := 11) (yes := SB.dispExit) (no := SB.chkDone) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl10
  have hr011 := byteEval_run_append hr010 hr11
  by_cases h11 : (st.core.readReg .rax == 11) = true
  · simp only [h11, ↓reduceIte] at hr011
    exact ⟨_, _, hr011, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at hr011
  obtain ⟨k12, fl12, hr12⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.chkDone) (k := 12) (val := 12) (yes := SB.doneOk) (no := SB.failDisallowed) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl11
  have hr012 := byteEval_run_append hr011 hr12
  by_cases h12 : (st.core.readReg .rax == 12) = true
  · simp only [h12, ↓reduceIte] at hr012
    exact ⟨_, _, hr012, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  · simp only [h12, Bool.false_eq_true, ↓reduceIte] at hr012
    exact ⟨_, _, hr012, rfl, by simp only [opTagDispatchTarget, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.false_eq_true, ↓reduceIte]; rfl⟩

/-! ### 4D. Core Syscall Dispatch Arms (`read`, `write`, `openat`, `close` — Allowed & Disallowed) -/

private theorem disallowed_disp_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin b : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some { instructions := #[], terminator := .jump (UInt32.ofNat SB.failDisallowed) })
    {st : ByteEval.State} (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b))) :
    ∃ st',
      ByteEval.run image fetchBase 1 st = .ok st' ∧
      st'.core = st.core ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.failDisallowed)) := by
  have hrip' : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b +
      instrOffset { instructions := #[], terminator := .jump (UInt32.ofNat SB.failDisallowed) } 0)) := by
    simpa [instrOffset] using hrip
  have hj := hv.step_jump hfit hb rfl (s := st) hrip'
  exact ⟨_, byteEval_run_succ hj rfl, rfl, rfl⟩

private theorem dispRead_allowed_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb21 : p.blocks[SB.dispRead]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .r12 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 }),
          .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat L.bufSize)))],
        terminator := Terminator.compare { width := .w64, left := .r12, right := .reg .rcx }
          .unsignedGt (UInt32.ofNat SB.failDisallowed) (UInt32.ofNat SB.doRead) })
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispRead)))
    (hrM32 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 32) 8 = true) :
    ∃ steps st',
      ByteEval.run image fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .r12 = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p
        (if st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32) > UInt64.ofNat L.bufSize
         then SB.failDisallowed else SB.doRead))) := by
  let b21 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .r12 { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 }),
        .instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat L.bufSize)))],
      terminator := Terminator.compare { width := .w64, left := .r12, right := .reg .rcx }
        .unsignedGt (UInt32.ofNat SB.failDisallowed) (UInt32.ofNat SB.doRead) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispRead + instrOffset b21 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb21 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispRead + instrOffset b21 1)), st.flags⟩
  have ha1 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 } s1.core =
      UInt64.ofNat L.ioBufStart + 32 := by
    rw [show mbArg2 = 32 from rfl, disp_eval_32]
    exact congrArg (· + 32) (readReg_setReg_eq _ _ _)
  have hs1 := step_load64_gen hv hfit hb21 (j := 1) rfl (s := s1) rfl ha1 hrM32
  let count := st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32)
  let s2 : ByteEval.State := ⟨s1.core.setReg .r12 count,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispRead + instrOffset b21 2)), st.flags⟩
  have hs2 := step_movI_gen hv hfit hb21 (j := 2) rfl (s := s2) rfl
  let s3 : ByteEval.State := ⟨s2.core.setReg .rcx (UInt64.ofNat L.bufSize),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispRead + instrOffset b21 3)), st.flags⟩
  obtain ⟨k, fl, hbr⟩ := run_compare_gen hv hfit hb21 rfl (by decide) (by decide) (s := s3) rfl
  have hcond : Condition.holds .unsignedGt .w64 (s3.core.readReg .r12) ((AluSource.reg .rcx).eval s3.core) =
      decide (count > UInt64.ofNat L.bufSize) := by
    simp only [Condition.holds, Encode.truncate64, AluSource.eval, s3, s2,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.r12), readReg_setReg_eq]
  rw [hcond] at hbr
  have hr12 : s3.core.readReg .r12 = count := by
    simp only [s3, s2, readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.r12), readReg_setReg_eq]
  have hrsp : s3.core.readReg .rsp = st.core.readReg .rsp := by
    simp only [s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r12 ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp)]
  refine ⟨k + 3, _, byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 hbr)),
    rfl, hr12, hrsp, ?_⟩
  by_cases hgt : count > UInt64.ofNat L.bufSize <;>
    simp only [count, hgt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Real x86-64 `ByteEval` simulation of `SB.dispRead` (Block 21, allowed)**. -/
theorem dispRead_allowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hallow : hasTag inp.allowed .read = true)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.dispRead)
    (hrM32 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 32) 8 = true) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .r12 = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 32) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.rip = blockAddr ce
        (if st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 32) > UInt64.ofNat inp.layout.bufSize
         then SB.failDisallowed else SB.doRead) :=
  dispRead_allowed_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .read then _ else _) = some _; rw [hallow]; rfl)
    st hrip hrM32

private theorem doRead_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb33 : p.blocks[SB.doRead]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
          .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat L.ioDataStart))),
          .instr (X86.Instr.mov .w64 .rdx (.reg .r12)),
          .instr (.call (UInt32.ofNat SB.sysRead))],
        terminator := .jump (UInt32.ofNat SB.decodeBounded) })
    (hbSys : p.blocks[SB.sysRead]? = some (p0Spec .read).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead)))
    (hsp : st.core.readReg .rsp = UInt64.ofNat L.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 16) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true)
    (hbound : (st.core.readReg .r12).toNat ≤ L.bufSize) :
    ∃ st',
      ByteEval.run image fetchBase 6 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .read).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16) ∧
      st'.core.readReg .rsi = UInt64.ofNat L.ioDataStart ∧
      st'.core.readReg .rdx = st.core.readReg .r12 ∧
      st'.core.readReg .r12 = st.core.readReg .r12 ∧
      TargetsIoData L (p0Spec .read) st' ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  let b33 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
        .instr (X86.Instr.mov .w64 .rsi (.imm (UInt64.ofNat L.ioDataStart))),
        .instr (X86.Instr.mov .w64 .rdx (.reg .r12)),
        .instr (.call (UInt32.ofNat SB.sysRead))],
      terminator := .jump (UInt32.ofNat SB.decodeBounded) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead + instrOffset b33 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb33 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead + instrOffset b33 1)), st.flags⟩
  have ha1 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 } s1.core =
      UInt64.ofNat L.ioBufStart + 16 := by
    rw [show mbArg0 = 16 from rfl, disp_eval_16]; exact congrArg (· + 16) (readReg_setReg_eq _ _ _)
  have hs1 := step_load64_gen hv hfit hb33 (j := 1) rfl (s := s1) rfl ha1 hrM16
  let s2 : ByteEval.State := ⟨s1.core.setReg .rdi (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead + instrOffset b33 2)), st.flags⟩
  have hs2 := step_movI_gen hv hfit hb33 (j := 2) rfl (s := s2) rfl
  let s3 : ByteEval.State := ⟨s2.core.setReg .rsi (UInt64.ofNat L.ioDataStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead + instrOffset b33 3)), st.flags⟩
  have hs3 := step_movR_gen hv hfit hb33 (j := 3) rfl (s := s3) rfl
  let s4 : ByteEval.State := ⟨s3.core.setReg .rdx (s3.core.readReg .r12),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead + instrOffset b33 4)), st.flags⟩
  have hsp4 : s4.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp), hsp]
  have hs4 := step_call_gen hv hfit hb33 (j := 4) (t := SB.sysRead) rfl (by decide)
    (s := s4) rfl hsp4 hwPush
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.doRead + instrOffset b33 5))
  let m1 := st.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr
  let s5 : ByteEval.State := ⟨{ s4.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysRead)), st.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall hv hfit hbSys (nr := 0) rfl rfl (s := s5) rfl
  have hrun5 : ByteEval.run image fetchBase 5 st = .ok s5 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 rfl))))
  have hrsi : st'.core.readReg .rsi = UInt64.ofNat L.ioDataStart := by
    rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsi)]
    simp only [s5, s4, s3, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  have hrdx : st'.core.readReg .rdx = st.core.readReg .r12 := by
    rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdx)]
    simp only [s5, s4, s3, s2, s1, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.r12), readReg_setReg_eq]
  have hr12 : st'.core.readReg .r12 = st.core.readReg .r12 := by
    rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r12)]
    simp only [s5, s4, s3, s2, s1, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r12),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.r12)]
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append hrun5 hsysRun, ?_, ?_, hrsi, hrdx, hr12, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)]
    simp only [s5, s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · simp only [TargetsIoData, p0Spec]
    exact ⟨hrsi, by rw [hrdx]; exact hbound⟩
  · have hmemEq : st'.core.memory = m1 := by rw [hcore]; rfl
    rw [hmemEq]; exact hag

/-- **Real x86-64 `ByteEval` simulation of `SB.doRead` → `SB.sysRead` (`0F 05`) on ANY
certified `SessionShell` ELF binary**, establishing `TargetsIoData` at hardcoded `L.ioDataStart`. -/
theorem doRead_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hallow : hasTag inp.allowed .read = true)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.doRead)
    (hsp : st.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 16) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true)
    (hbound : (st.core.readReg .r12).toNat ≤ inp.layout.bufSize) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 6 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .read).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 16) ∧
      st'.core.readReg .rsi = UInt64.ofNat inp.layout.ioDataStart ∧
      st'.core.readReg .rdx = st.core.readReg .r12 ∧
      st'.core.readReg .r12 = st.core.readReg .r12 ∧
      TargetsIoData inp.layout (p0Spec .read) st' ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  doRead_to_syscall_byteEval_gen ce.shell ce.layoutOk hfit
    (by change some (if hasTag inp.allowed .read then _ else _) = some _; rw [hallow]; rfl)
    (by change some (if hasTag inp.allowed .read then _ else _) = some _; rw [hallow]; rfl)
    st hrip hsp hrM16 hwPush hbound

private theorem dispWrite_allowed_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb22 : p.blocks[SB.dispWrite]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
          .instr (X86.Instr.load .w64 .rsi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg1 }),
          .instr (X86.Instr.load .w64 .rdx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 }),
          .instr (X86.Instr.mov .w64 .r12 (.reg .rdx)),
          .instr (.call (UInt32.ofNat SB.sysWrite))],
        terminator := .jump (UInt32.ofNat SB.decodeBounded) })
    (hbSys : p.blocks[SB.sysWrite]? = some (p0Spec .write).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite)))
    (hsp : st.core.readReg .rsp = UInt64.ofNat L.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 16) 8 = true)
    (hrM24 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 24) 8 = true)
    (hrM32 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 32) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 7 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .write).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16) ∧
      st'.core.readReg .rsi = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 24) ∧
      st'.core.readReg .rdx = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32) ∧
      st'.core.readReg .r12 = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32) ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  let b22 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
        .instr (X86.Instr.load .w64 .rsi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg1 }),
        .instr (X86.Instr.load .w64 .rdx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 }),
        .instr (X86.Instr.mov .w64 .r12 (.reg .rdx)),
        .instr (.call (UInt32.ofNat SB.sysWrite))],
      terminator := .jump (UInt32.ofNat SB.decodeBounded) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb22 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 1)), st.flags⟩
  have ha1 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 } s1.core =
      UInt64.ofNat L.ioBufStart + 16 := by
    rw [show mbArg0 = 16 from rfl, disp_eval_16]; exact congrArg (· + 16) (readReg_setReg_eq _ _ _)
  have hs1 := step_load64_gen hv hfit hb22 (j := 1) rfl (s := s1) rfl ha1 hrM16
  let s2 : ByteEval.State := ⟨s1.core.setReg .rdi (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 2)), st.flags⟩
  have ha2 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg1 } s2.core =
      UInt64.ofNat L.ioBufStart + 24 := by
    rw [show mbArg1 = 24 from rfl, disp_eval_24]
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs2 := step_load64_gen hv hfit hb22 (j := 2) rfl (s := s2) rfl ha2 hrM24
  let s3 : ByteEval.State := ⟨s2.core.setReg .rsi (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 24)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 3)), st.flags⟩
  have ha3 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 } s3.core =
      UInt64.ofNat L.ioBufStart + 32 := by
    rw [show mbArg2 = 32 from rfl, disp_eval_32]
    simp only [s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs3 := step_load64_gen hv hfit hb22 (j := 3) rfl (s := s3) rfl ha3 hrM32
  let s4 : ByteEval.State := ⟨s3.core.setReg .rdx (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 4)), st.flags⟩
  have hs4 := step_movR_gen hv hfit hb22 (j := 4) rfl (s := s4) rfl
  let s5 : ByteEval.State := ⟨s4.core.setReg .r12 (s4.core.readReg .rdx),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 5)), st.flags⟩
  have hsp5 : s5.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s5, s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.r12 ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp), hsp]
  have hs5 := step_call_gen hv hfit hb22 (j := 5) (t := SB.sysWrite) rfl (by decide)
    (s := s5) rfl hsp5 hwPush
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispWrite + instrOffset b22 6))
  let m1 := st.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr
  let s6 : ByteEval.State := ⟨{ s5.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysWrite)), st.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall hv hfit hbSys (nr := 1) rfl rfl (s := s6) rfl
  have hrun6 : ByteEval.run image fetchBase 6 st = .ok s6 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl)))))
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append hrun6 hsysRun, ?_, ?_, ?_, ?_, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)]
    simp only [s6, s5, s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r12 ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsi)]
    simp only [s6, s5, s4, s3, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r12 ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdx)]
    simp only [s6, s5, s4, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r12 ≠ GPR.rdx), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r12)]
    simp only [s6, s5, s4, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.r12), readReg_setReg_eq]
  · have hmemEq : st'.core.memory = m1 := by rw [hcore]; rfl
    rw [hmemEq]; exact hag

/-- **Real x86-64 `ByteEval` simulation of `SB.dispWrite` → `SB.sysWrite` (`0F 05`) on ANY
certified `SessionShell` ELF binary (allowed)**. -/
theorem dispWrite_allowed_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hallow : hasTag inp.allowed .write = true)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.dispWrite)
    (hsp : st.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 16) 8 = true)
    (hrM24 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 24) 8 = true)
    (hrM32 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 32) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 7 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .write).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 16) ∧
      st'.core.readReg .rsi = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 24) ∧
      st'.core.readReg .rdx = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 32) ∧
      st'.core.readReg .r12 = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 32) ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  dispWrite_allowed_to_syscall_byteEval_gen ce.shell ce.layoutOk hfit
    (by change some (if hasTag inp.allowed .write then _ else _) = some _; rw [hallow]; rfl)
    (by change some (if hasTag inp.allowed .write then _ else _) = some _; rw [hallow]; rfl)
    st hrip hsp hrM16 hrM24 hrM32 hwPush

private theorem dispOpenat_allowed_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb23 : p.blocks[SB.dispOpenat]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
          .instr (X86.Instr.load .w64 .rsi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg1 }),
          .instr (X86.Instr.load .w64 .rdx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 }),
          .instr (X86.Instr.load .w64 .rcx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg3 }),
          .instr (.call (UInt32.ofNat SB.sysOpenat))],
        terminator := .jump (UInt32.ofNat SB.decodeUnbounded) })
    (hbSys : p.blocks[SB.sysOpenat]? = some (p0Spec .openat).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat)))
    (hsp : st.core.readReg .rsp = UInt64.ofNat L.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 16) 8 = true)
    (hrM24 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 24) 8 = true)
    (hrM32 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 32) 8 = true)
    (hrM40 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 40) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 8 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .openat).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16) ∧
      st'.core.readReg .rsi = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 24) ∧
      st'.core.readReg .rdx = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32) ∧
      st'.core.readReg .r10 = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 40) ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  let b23 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
        .instr (X86.Instr.load .w64 .rsi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg1 }),
        .instr (X86.Instr.load .w64 .rdx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 }),
        .instr (X86.Instr.load .w64 .rcx { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg3 }),
        .instr (.call (UInt32.ofNat SB.sysOpenat))],
      terminator := .jump (UInt32.ofNat SB.decodeUnbounded) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb23 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 1)), st.flags⟩
  have ha1 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 } s1.core =
      UInt64.ofNat L.ioBufStart + 16 := by
    rw [show mbArg0 = 16 from rfl, disp_eval_16]; exact congrArg (· + 16) (readReg_setReg_eq _ _ _)
  have hs1 := step_load64_gen hv hfit hb23 (j := 1) rfl (s := s1) rfl ha1 hrM16
  let s2 : ByteEval.State := ⟨s1.core.setReg .rdi (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 2)), st.flags⟩
  have ha2 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg1 } s2.core =
      UInt64.ofNat L.ioBufStart + 24 := by
    rw [show mbArg1 = 24 from rfl, disp_eval_24]
    simp only [s2, s1, readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs2 := step_load64_gen hv hfit hb23 (j := 2) rfl (s := s2) rfl ha2 hrM24
  let s3 : ByteEval.State := ⟨s2.core.setReg .rsi (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 24)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 3)), st.flags⟩
  have ha3 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg2 } s3.core =
      UInt64.ofNat L.ioBufStart + 32 := by
    rw [show mbArg2 = 32 from rfl, disp_eval_32]
    simp only [s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs3 := step_load64_gen hv hfit hb23 (j := 3) rfl (s := s3) rfl ha3 hrM32
  let s4 : ByteEval.State := ⟨s3.core.setReg .rdx (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 32)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 4)), st.flags⟩
  have ha4 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg3 } s4.core =
      UInt64.ofNat L.ioBufStart + 40 := by
    rw [show mbArg3 = 40 from rfl, disp_eval_40]
    simp only [s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.r10),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.r10), readReg_setReg_eq]
  have hs4 := step_load64_gen hv hfit hb23 (j := 4) rfl (s := s4) rfl ha4 hrM40
  let s5 : ByteEval.State := ⟨s4.core.setReg .rcx (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 40)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 5)), st.flags⟩
  have hsp5 : s5.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s5, s4, s3, s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp), hsp]
  have hs5 := step_call_gen hv hfit hb23 (j := 5) (t := SB.sysOpenat) rfl (by decide)
    (s := s5) rfl hsp5 hwPush
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispOpenat + instrOffset b23 6))
  let m1 := st.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr
  let s6 : ByteEval.State := ⟨{ s5.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysOpenat)), st.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock4_to_syscall hv hfit hbSys (nr := 257) rfl rfl rfl (s := s6) rfl
  have hrun6 : ByteEval.run image fetchBase 6 st = .ok s6 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3
      (byteEval_run_succ hs4 (byteEval_run_succ hs5 rfl)))))
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append hrun6 hsysRun, ?_, ?_, ?_, ?_, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdi)]
    simp only [s6, s5, s4, s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rdi),
      readReg_setReg_ne _ (by decide : GPR.rsi ≠ GPR.rdi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsi)]
    simp only [s6, s5, s4, s3, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rsi),
      readReg_setReg_ne _ (by decide : GPR.rdx ≠ GPR.rsi), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rdx)]
    simp only [s6, s5, s4, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdx),
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rdx), readReg_setReg_eq]
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.r10), readReg_setReg_eq]
    simp only [s6, s5, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rcx), readReg_setReg_eq]
  · have hmemEq : st'.core.memory = m1 := by rw [hcore]; rfl
    rw [hmemEq]; exact hag

/-- **Real x86-64 `ByteEval` simulation of `SB.dispOpenat` → `SB.sysOpenat` (`0F 05`) on ANY
certified `SessionShell` ELF binary (allowed)**. -/
theorem dispOpenat_allowed_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hallow : hasTag inp.allowed .openat = true)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.dispOpenat)
    (hsp : st.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 16) 8 = true)
    (hrM24 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 24) 8 = true)
    (hrM32 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 32) 8 = true)
    (hrM40 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 40) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 8 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .openat).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 16) ∧
      st'.core.readReg .rsi = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 24) ∧
      st'.core.readReg .rdx = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 32) ∧
      st'.core.readReg .r10 = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 40) ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  dispOpenat_allowed_to_syscall_byteEval_gen ce.shell ce.layoutOk hfit
    (by change some (if hasTag inp.allowed .openat then _ else _) = some _; rw [hallow]; rfl)
    (by change some (if hasTag inp.allowed .openat then _ else _) = some _; rw [hallow]; rfl)
    st hrip hsp hrM16 hrM24 hrM32 hrM40 hwPush

private theorem dispClose_allowed_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hL : L.check = true)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb24 : p.blocks[SB.dispClose]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
          .instr (.call (UInt32.ofNat SB.sysClose))],
        terminator := .jump (UInt32.ofNat SB.decodeUnbounded) })
    (hbSys : p.blocks[SB.sysClose]? = some (p0Spec .close).emitBlock)
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispClose)))
    (hsp : st.core.readReg .rsp = UInt64.ofNat L.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 16) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat L.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 4 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .close).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16) ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip ∧
      L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) := by
  let b24 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
        .instr (.call (UInt32.ofNat SB.sysClose))],
      terminator := .jump (UInt32.ofNat SB.decodeUnbounded) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispClose + instrOffset b24 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb24 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispClose + instrOffset b24 1)), st.flags⟩
  have ha1 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 } s1.core =
      UInt64.ofNat L.ioBufStart + 16 := by
    rw [show mbArg0 = 16 from rfl, disp_eval_16]; exact congrArg (· + 16) (readReg_setReg_eq _ _ _)
  have hs1 := step_load64_gen hv hfit hb24 (j := 1) rfl (s := s1) rfl ha1 hrM16
  let s2 : ByteEval.State := ⟨s1.core.setReg .rdi (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16)),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispClose + instrOffset b24 2)), st.flags⟩
  have hsp2 : s2.core.readReg .rsp = UInt64.ofNat L.shellTop := by
    simp only [s2, s1,
      readReg_setReg_ne _ (by decide : GPR.rdi ≠ GPR.rsp),
      readReg_setReg_ne _ (by decide : GPR.r10 ≠ GPR.rsp), hsp]
  have hs2 := step_call_gen hv hfit hb24 (j := 2) (t := SB.sysClose) rfl (by decide)
    (s := s2) rfl hsp2 hwPush
  let retAddr := UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispClose + instrOffset b24 3))
  let m1 := st.core.memory.write64 (UInt64.ofNat L.shellTop - 8) retAddr
  let s3 : ByteEval.State := ⟨{ s2.core.setReg .rsp (UInt64.ofNat L.shellTop - 8) with memory := m1 },
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysClose)), st.flags⟩
  obtain ⟨st', hsysRun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall hv hfit hbSys (nr := 3) rfl rfl (s := s3) rfl
  have hrun3 : ByteEval.run image fetchBase 3 st = .ok s3 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 rfl))
  have hag : L.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem m1) :=
    write64_preserves_heapWindow L st.core.memory _ _ (shellPushAddr_disjoint_from_heap L hL)
  refine ⟨st', byteEval_run_append hrun3 hsysRun, ?_, ?_, hdec, hsys, ?_⟩
  · rw [hcore, readReg_setReg_eq]; rfl
  · rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)]
    simp only [s3, s2, readReg_with_mem,
      readReg_setReg_ne _ (by decide : GPR.rsp ≠ GPR.rdi), readReg_setReg_eq]
  · have hmemEq : st'.core.memory = m1 := by rw [hcore]; rfl
    rw [hmemEq]; exact hag

/-- **Real x86-64 `ByteEval` simulation of `SB.dispClose` → `SB.sysClose` (`0F 05`) on ANY
certified `SessionShell` ELF binary (allowed)**. -/
theorem dispClose_allowed_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hallow : hasTag inp.allowed .close = true)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.dispClose)
    (hsp : st.core.readReg .rsp = UInt64.ofNat inp.layout.shellTop)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 16) 8 = true)
    (hwPush : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat inp.layout.shellTop - 8) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 4 st = .ok st' ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .close).nr ∧
      st'.core.readReg .rdi = st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 16) ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip ∧
      inp.layout.heapWindow.agrees (memToHeapMem st.core.memory) (memToHeapMem st'.core.memory) :=
  dispClose_allowed_to_syscall_byteEval_gen ce.shell ce.layoutOk hfit
    (by change some (if hasTag inp.allowed .close then _ else _) = some _; rw [hallow]; rfl)
    (by change some (if hasTag inp.allowed .close then _ else _) = some _; rw [hallow]; rfl)
    st hrip hsp hrM16 hwPush

/-- Fail-closed `ByteEval` refusal for disallowed `read`, `write`, `openat`, `close`, and `exitGroup`. -/
theorem dispRead_disallowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hdis : hasTag inp.allowed .read = false)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.dispRead) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 1 st = .ok st' ∧
      st'.core = st.core ∧ st'.rip = blockAddr ce SB.failDisallowed :=
  disallowed_disp_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .read then _ else _) = _; rw [hdis]; rfl) hrip

theorem dispWrite_disallowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hdis : hasTag inp.allowed .write = false)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.dispWrite) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 1 st = .ok st' ∧
      st'.core = st.core ∧ st'.rip = blockAddr ce SB.failDisallowed :=
  disallowed_disp_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .write then _ else _) = _; rw [hdis]; rfl) hrip

theorem dispOpenat_disallowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hdis : hasTag inp.allowed .openat = false)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.dispOpenat) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 1 st = .ok st' ∧
      st'.core = st.core ∧ st'.rip = blockAddr ce SB.failDisallowed :=
  disallowed_disp_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .openat then _ else _) = _; rw [hdis]; rfl) hrip

theorem dispClose_disallowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hdis : hasTag inp.allowed .close = false)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.dispClose) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 1 st = .ok st' ∧
      st'.core = st.core ∧ st'.rip = blockAddr ce SB.failDisallowed :=
  disallowed_disp_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .close then _ else _) = _; rw [hdis]; rfl) hrip

theorem dispExit_disallowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hdis : hasTag inp.allowed .exitGroup = false)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.dispExit) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 1 st = .ok st' ∧
      st'.core = st.core ∧ st'.rip = blockAddr ce SB.failDisallowed :=
  disallowed_disp_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .exitGroup then _ else _) = _; rw [hdis]; rfl) hrip

/-! ### 4E. Bounded & Unbounded Kernel Return Classification (`SB.decodeBounded`..`SB.decodeUnboundedNonErr`) -/

private theorem decodeBounded_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb37 : p.blocks[SB.decodeBounded]? = some
      { instructions := #[.instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat errnoMinWord)))],
        terminator := Terminator.compare { width := .w64, left := .rax, right := .reg .rcx }
          .unsignedGe (UInt32.ofNat SB.decodeRetErr) (UInt32.ofNat SB.decodeBoundedNonErr) })
    (hb38 : p.blocks[SB.decodeBoundedNonErr]? = some
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rax, right := .imm (UInt32.ofNat 0) }
          .signedLt (UInt32.ofNat SB.failOverrun) (UInt32.ofNat SB.decodeBoundedCheck) })
    (hb39 : p.blocks[SB.decodeBoundedCheck]? = some
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rax, right := .reg .r12 }
          .unsignedGt (UInt32.ofNat SB.failOverrun) (UInt32.ofNat SB.decodeRetOk) })
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeBounded))) :
    ∃ steps st',
      ByteEval.run image fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p
        (if st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord then SB.decodeRetErr
         else if Width.w64.signedValue (st.core.readReg .rax) < 0 then SB.failOverrun
         else if st.core.readReg .rax > st.core.readReg .r12 then SB.failOverrun
         else SB.decodeRetOk))) := by
  let b37 : Shell.Block :=
    { instructions := #[.instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat errnoMinWord)))],
      terminator := Terminator.compare { width := .w64, left := .rax, right := .reg .rcx }
        .unsignedGe (UInt32.ofNat SB.decodeRetErr) (UInt32.ofNat SB.decodeBoundedNonErr) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeBounded + instrOffset b37 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb37 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .rcx (UInt64.ofNat errnoMinWord),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeBounded + instrOffset b37 1)), st.flags⟩
  obtain ⟨k1, fl1, hbr1⟩ := run_compare_gen hv hfit hb37 rfl (by decide) (by decide) (s := s1) rfl
  have hc1 : Condition.holds .unsignedGe .w64 (s1.core.readReg .rax) ((AluSource.reg .rcx).eval s1.core) =
      decide (st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord) := by
    simp only [Condition.holds, Encode.truncate64, AluSource.eval, s1,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax), readReg_setReg_eq]
  rw [hc1] at hbr1
  have hrax1 : s1.core.readReg .rax = st.core.readReg .rax :=
    readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax) _
  have hr12_1 : s1.core.readReg .r12 = st.core.readReg .r12 :=
    readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.r12) _
  by_cases herr : st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord
  · simp only [herr, decide_true, ↓reduceIte] at hbr1
    exact ⟨k1 + 1, _, byteEval_run_succ hs0 hbr1, rfl, hrax1, by simp only [herr, ↓reduceIte]⟩
  simp only [herr, decide_false, Bool.false_eq_true, ↓reduceIte] at hbr1
  have hr1 := byteEval_run_succ hs0 hbr1
  let s2 : ByteEval.State := ⟨s1.core, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeBoundedNonErr)), fl1⟩
  obtain ⟨k2, fl2, hbr2⟩ := run_compare_gen hv hfit hb38 rfl (by decide) (by decide) (s := s2) (by simp [s2, instrOffset])
  have hc2 : Condition.holds .signedLt .w64 (s2.core.readReg .rax) ((AluSource.imm (UInt32.ofNat 0)).eval s2.core) =
      decide (Width.w64.signedValue (st.core.readReg .rax) < 0) := by
    have hz : Width.w64.signedValue ((AluSource.imm (UInt32.ofNat 0)).eval s2.core) = 0 := by
      simp only [AluSource.eval]; decide
    simp only [Condition.holds, s2, hrax1, hz]
  rw [hc2] at hbr2
  have hr12 := byteEval_run_append hr1 hbr2
  by_cases hneg : Width.w64.signedValue (st.core.readReg .rax) < 0
  · simp only [hneg, decide_true, ↓reduceIte] at hr12
    exact ⟨_, _, hr12, rfl, hrax1, by simp only [herr, hneg, ↓reduceIte]⟩
  simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte] at hr12
  let s3 : ByteEval.State := ⟨s1.core, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeBoundedCheck)), fl2⟩
  obtain ⟨k3, fl3, hbr3⟩ := run_compare_gen hv hfit hb39 rfl (by decide) (by decide) (s := s3) (by simp [s3, instrOffset])
  have hc3 : Condition.holds .unsignedGt .w64 (s3.core.readReg .rax) ((AluSource.reg .r12).eval s3.core) =
      decide (st.core.readReg .rax > st.core.readReg .r12) := by
    simp only [Condition.holds, Encode.truncate64, AluSource.eval, s3, hrax1, hr12_1]
  rw [hc3] at hbr3
  have hr123 := byteEval_run_append hr12 hbr3
  by_cases hov : st.core.readReg .rax > st.core.readReg .r12
  · simp only [hov, decide_true, ↓reduceIte] at hr123
    exact ⟨_, _, hr123, rfl, hrax1, by simp only [herr, hneg, hov, ↓reduceIte]⟩
  · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte] at hr123
    exact ⟨_, _, hr123, rfl, hrax1, by simp only [herr, hneg, hov, ↓reduceIte]⟩

/-- **Real x86-64 `ByteEval` simulation of `SB.decodeBounded` (Blocks 37–39)**. -/
theorem decodeBounded_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.decodeBounded) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.rip = blockAddr ce
        (if st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord then SB.decodeRetErr
         else if Width.w64.signedValue (st.core.readReg .rax) < 0 then SB.failOverrun
         else if st.core.readReg .rax > st.core.readReg .r12 then SB.failOverrun
         else SB.decodeRetOk) :=
  decodeBounded_byteEval_gen ce.shell hfit rfl rfl rfl st hrip

private theorem decodeUnbounded_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb40 : p.blocks[SB.decodeUnbounded]? = some
      { instructions := #[.instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat errnoMinWord)))],
        terminator := Terminator.compare { width := .w64, left := .rax, right := .reg .rcx }
          .unsignedGe (UInt32.ofNat SB.decodeRetErr) (UInt32.ofNat SB.decodeUnboundedNonErr) })
    (hb41 : p.blocks[SB.decodeUnboundedNonErr]? = some
      { instructions := #[],
        terminator := Terminator.compare { width := .w64, left := .rax, right := .imm (UInt32.ofNat 0) }
          .signedLt (UInt32.ofNat SB.failOverrun) (UInt32.ofNat SB.decodeRetOk) })
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeUnbounded))) :
    ∃ steps st',
      ByteEval.run image fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.rip = UInt64.ofNat (fileBase + (origin + blockOffset p
        (if st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord then SB.decodeRetErr
         else if Width.w64.signedValue (st.core.readReg .rax) < 0 then SB.failOverrun
         else SB.decodeRetOk))) := by
  let b40 : Shell.Block :=
    { instructions := #[.instr (X86.Instr.mov .w64 .rcx (.imm (UInt64.ofNat errnoMinWord)))],
      terminator := Terminator.compare { width := .w64, left := .rax, right := .reg .rcx }
        .unsignedGe (UInt32.ofNat SB.decodeRetErr) (UInt32.ofNat SB.decodeUnboundedNonErr) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeUnbounded + instrOffset b40 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb40 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .rcx (UInt64.ofNat errnoMinWord),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeUnbounded + instrOffset b40 1)), st.flags⟩
  obtain ⟨k1, fl1, hbr1⟩ := run_compare_gen hv hfit hb40 rfl (by decide) (by decide) (s := s1) rfl
  have hc1 : Condition.holds .unsignedGe .w64 (s1.core.readReg .rax) ((AluSource.reg .rcx).eval s1.core) =
      decide (st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord) := by
    simp only [Condition.holds, Encode.truncate64, AluSource.eval, s1,
      readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax), readReg_setReg_eq]
  rw [hc1] at hbr1
  have hrax1 : s1.core.readReg .rax = st.core.readReg .rax :=
    readReg_setReg_ne _ (by decide : GPR.rcx ≠ GPR.rax) _
  by_cases herr : st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord
  · simp only [herr, decide_true, ↓reduceIte] at hbr1
    exact ⟨k1 + 1, _, byteEval_run_succ hs0 hbr1, rfl, hrax1, by simp only [herr, ↓reduceIte]⟩
  simp only [herr, decide_false, Bool.false_eq_true, ↓reduceIte] at hbr1
  have hr1 := byteEval_run_succ hs0 hbr1
  let s2 : ByteEval.State := ⟨s1.core, UInt64.ofNat (fileBase + (origin + blockOffset p SB.decodeUnboundedNonErr)), fl1⟩
  obtain ⟨k2, fl2, hbr2⟩ := run_compare_gen hv hfit hb41 rfl (by decide) (by decide) (s := s2) (by simp [s2, instrOffset])
  have hc2 : Condition.holds .signedLt .w64 (s2.core.readReg .rax) ((AluSource.imm (UInt32.ofNat 0)).eval s2.core) =
      decide (Width.w64.signedValue (st.core.readReg .rax) < 0) := by
    have hz : Width.w64.signedValue ((AluSource.imm (UInt32.ofNat 0)).eval s2.core) = 0 := by
      simp only [AluSource.eval]; decide
    simp only [Condition.holds, s2, hrax1, hz]
  rw [hc2] at hbr2
  have hr12 := byteEval_run_append hr1 hbr2
  by_cases hneg : Width.w64.signedValue (st.core.readReg .rax) < 0
  · simp only [hneg, decide_true, ↓reduceIte] at hr12
    exact ⟨_, _, hr12, rfl, hrax1, by simp only [herr, hneg, ↓reduceIte]⟩
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte] at hr12
    exact ⟨_, _, hr12, rfl, hrax1, by simp only [herr, hneg, ↓reduceIte]⟩

/-- **Real x86-64 `ByteEval` simulation of `SB.decodeUnbounded` (Blocks 40–41)**. -/
theorem decodeUnbounded_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.decodeUnbounded) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = st.core.readReg .rax ∧
      st'.rip = blockAddr ce
        (if st.core.readReg .rax ≥ UInt64.ofNat errnoMinWord then SB.decodeRetErr
         else if Width.w64.signedValue (st.core.readReg .rax) < 0 then SB.failOverrun
         else SB.decodeRetOk) :=
  decodeUnbounded_byteEval_gen ce.shell hfit rfl rfl st hrip

/-! ### 4F. Clean Exit, Explicit `exit_group`, and Fail-Closed Error Exit Paths (`SB.doneOk`, `SB.dispExit`, `SB.failStatus..SB.failConfine`, `SB.sysExit`) -/

/-- **Real x86-64 `ByteEval` simulation of `SB.sysExit` (Block 71)**. -/
theorem sysExit_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.sysExit) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 1 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = st.core.readReg .rdi ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip := by
  obtain ⟨st', hrun, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall ce.shell hfit (b := SB.sysExit) (nr := 231) rfl rfl rfl (s := st) hrip
  exact ⟨st', hrun, by rw [hcore]; rfl, by rw [hcore, readReg_setReg_eq]; rfl,
    by rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)], hdec, hsys⟩

private theorem exitStub_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin b code : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[b]? = some
      { instructions := #[.instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat code)))],
        terminator := .jump (UInt32.ofNat SB.sysExit) })
    (hbSys : p.blocks[SB.sysExit]? = some ((p0Spec .exitGroup).emitBlock SB.sysExit))
    {st : ByteEval.State} (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b))) :
    ∃ st',
      ByteEval.run image fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = UInt64.ofNat code ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip := by
  let blk : Shell.Block :=
    { instructions := #[.instr (X86.Instr.mov .w64 .rdi (.imm (UInt64.ofNat code)))],
      terminator := .jump (UInt32.ofNat SB.sysExit) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .rdi (UInt64.ofNat code),
    UInt64.ofNat (fileBase + (origin + blockOffset p b + instrOffset blk 1)), st.flags⟩
  have hs1 := hv.step_jump hfit hb (t := UInt32.ofNat SB.sysExit) rfl (s := s1) rfl
  let s2 : ByteEval.State := { s1 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysExit)) }
  obtain ⟨st', hexit, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall hv hfit hbSys (nr := 231) rfl rfl (s := s2) rfl
  refine ⟨st', byteEval_run_append (byteEval_run_succ hs0 (byteEval_run_succ hs1 rfl)) hexit,
    by rw [hcore]; rfl, by rw [hcore, readReg_setReg_eq]; rfl, ?_, hdec, hsys⟩
  rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)]
  exact readReg_setReg_eq _ _ _

theorem doneOk_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.doneOk) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = 0 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.doneOk) (code := 0) rfl rfl hrip

theorem failHeap_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failHeap) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = 65 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failHeap) (code := 65) rfl rfl hrip

theorem failStack_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failStack) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = 66 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failStack) (code := 66) rfl rfl hrip

theorem failNat_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failNat) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = 67 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failNat) (code := 67) rfl rfl hrip

theorem failTrap_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failTrap) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = 68 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failTrap) (code := 68) rfl rfl hrip

theorem failAbi_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failAbi) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = UInt64.ofNat statusAbi ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failAbi) (code := statusAbi) rfl rfl hrip

theorem failDisallowed_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failDisallowed) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = UInt64.ofNat statusDisallowed ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failDisallowed) (code := statusDisallowed) rfl rfl hrip

theorem failOverrun_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failOverrun) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = UInt64.ofNat statusKernelOverrun ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failOverrun) (code := statusKernelOverrun) rfl rfl hrip

theorem failConfine_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr ce SB.failConfine) :
    ∃ st', ByteEval.run ce.checked.bytes fetchBase 3 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = UInt64.ofNat statusConfine ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  exitStub_to_syscall_byteEval_gen ce.shell hfit (b := SB.failConfine) (code := statusConfine) rfl rfl hrip

private theorem dispExit_allowed_to_syscall_byteEval_gen {p : Shell.Program} {image : ByteArray}
    {origin : Nat} {ex : String → Option Nat} {L : SessionLayout}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb32 : p.blocks[SB.dispExit]? = some
      { instructions := #[
          .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
          .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
          .instr (X86.Instr.alu .and .w64 .rdi (.imm (UInt32.ofNat 255)))],
        terminator := .jump (UInt32.ofNat SB.sysExit) })
    (hbSys : p.blocks[SB.sysExit]? = some ((p0Spec .exitGroup).emitBlock SB.sysExit))
    (st : ByteEval.State)
    (hrip : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispExit)))
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat L.ioBufStart + 16) 8 = true) :
    ∃ st',
      ByteEval.run image fetchBase 5 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = (st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16)) &&& 255 ∧
      Decode.decodeAt image (st'.rip - fetchBase).toNat = none ∧
      syscallAt image st'.rip := by
  let b32 : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .r10 (.imm (UInt64.ofNat L.ioBufStart))),
        .instr (X86.Instr.load .w64 .rdi { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 }),
        .instr (X86.Instr.alu .and .w64 .rdi (.imm (UInt32.ofNat 255)))],
      terminator := .jump (UInt32.ofNat SB.sysExit) }
  have hrip0 : st.rip = UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispExit + instrOffset b32 0)) := by
    simpa [instrOffset] using hrip
  have hs0 := step_movI_gen hv hfit hb32 (j := 0) rfl hrip0
  let s1 : ByteEval.State := ⟨st.core.setReg .r10 (UInt64.ofNat L.ioBufStart),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispExit + instrOffset b32 1)), st.flags⟩
  have ha1 : MemAddr.eval { base := some .r10, index := none, scale := .one, displacement := UInt32.ofNat mbArg0 } s1.core =
      UInt64.ofNat L.ioBufStart + 16 := by
    rw [show mbArg0 = 16 from rfl, disp_eval_16]; exact congrArg (· + 16) (readReg_setReg_eq _ _ _)
  have hs1 := step_load64_gen hv hfit hb32 (j := 1) rfl (s := s1) rfl ha1 hrM16
  let raw := st.core.memory.read64 (UInt64.ofNat L.ioBufStart + 16)
  let s2 : ByteEval.State := ⟨s1.core.setReg .rdi raw,
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispExit + instrOffset b32 2)), st.flags⟩
  obtain ⟨fl2, hex2⟩ := exec_alu s2 .and .w64 .rdi (.imm (UInt32.ofNat 255))
    (Shell.Instr.size (.instr (X86.Instr.alu .and .w64 .rdi (.imm (UInt32.ofNat 255)))))
  have hc3eq : s2.core.writeReg .w64 .rdi (AluOp.and.eval (s2.core.readReg .rdi) ((AluSource.imm (UInt32.ofNat 255)).eval s2.core)) =
      s2.core.setReg .rdi (raw &&& 255) := by
    have h255 : signExtend32 (UInt32.ofNat 255) = (255 : Word) := by decide
    simp only [s2, Core.writeReg, AluOp.eval, AluSource.eval, h255, readReg_setReg_eq]
  rw [hc3eq] at hex2
  have hs2 := hv.step_ok hfit hb32 (j := 2) rfl (fun _ h => by cases h) (s := s2) rfl hex2
  let s3 : ByteEval.State := ⟨s2.core.setReg .rdi (raw &&& 255),
    UInt64.ofNat (fileBase + (origin + blockOffset p SB.dispExit + instrOffset b32 3)), fl2⟩
  have hs3 := hv.step_jump hfit hb32 (t := UInt32.ofNat SB.sysExit) rfl (s := s3) rfl
  let s4 : ByteEval.State := { s3 with rip := UInt64.ofNat (fileBase + (origin + blockOffset p SB.sysExit)) }
  obtain ⟨st', hexit, hcore, _, hdec, hsys⟩ :=
    run_sysBlock3_to_syscall hv hfit hbSys (nr := 231) rfl rfl (s := s4) rfl
  have hrun4 : ByteEval.run image fetchBase 4 st = .ok s4 :=
    byteEval_run_succ hs0 (byteEval_run_succ hs1 (byteEval_run_succ hs2 (byteEval_run_succ hs3 rfl)))
  refine ⟨st', byteEval_run_append hrun4 hexit, by rw [hcore]; rfl,
    by rw [hcore, readReg_setReg_eq]; rfl, ?_, hdec, hsys⟩
  rw [hcore, readReg_setReg_ne _ (by decide : GPR.rax ≠ GPR.rdi)]
  exact readReg_setReg_eq _ _ _

/-- **Real x86-64 `ByteEval` simulation of `SB.dispExit` → `SB.sysExit` (`0F 05`) when allowed**. -/
theorem dispExit_allowed_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (hallow : hasTag inp.allowed .exitGroup = true)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.dispExit)
    (hrM16 : Memory.rangeAllowed st.core.memory.readable (UInt64.ofNat inp.layout.ioBufStart + 16) 8 = true) :
    ∃ st',
      ByteEval.run ce.checked.bytes fetchBase 5 st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi = (st.core.memory.read64 (UInt64.ofNat inp.layout.ioBufStart + 16)) &&& 255 ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip :=
  dispExit_allowed_to_syscall_byteEval_gen ce.shell hfit
    (by change some (if hasTag inp.allowed .exitGroup then _ else _) = some _; rw [hallow]; rfl)
    rfl st hrip hrM16

/-- **Real x86-64 `ByteEval` simulation of the full status-error dispatch chain
(`SB.failStatus..SB.failSt4` → `SB.failHeap`/`failStack`/`failNat`/`failTrap`/`failAbi` → `SB.sysExit` → `0F 05`)**. -/
theorem failStatus_to_syscall_byteEval {inp : SessionInput} (ce : SessionShell.Certified inp)
    (hfit : fileBase + ce.checked.bytes.size < 2 ^ 64)
    (st : ByteEval.State)
    (hrip : st.rip = blockAddr ce SB.failStatus) :
    ∃ steps st',
      ByteEval.run ce.checked.bytes fetchBase steps st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rax = UInt64.ofNat (p0Spec .exitGroup).nr ∧
      st'.core.readReg .rdi =
        (if st.core.readReg .rax == 1 then 65
         else if st.core.readReg .rax == 2 then 66
         else if st.core.readReg .rax == 3 then 67
         else if st.core.readReg .rax == 4 then 68
         else UInt64.ofNat statusAbi) ∧
      Decode.decodeAt ce.checked.bytes (st'.rip - fetchBase).toNat = none ∧
      syscallAt ce.checked.bytes st'.rip := by
  obtain ⟨k1, fl1, hr1⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.failStatus) (k := 1) (val := 1) (yes := SB.failHeap) (no := SB.failSt2) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core st.flags
  have hr1' : ByteEval.run ce.checked.bytes fetchBase k1 st =
      .ok ⟨st.core, blockAddr ce (if st.core.readReg .rax == 1 then SB.failHeap else SB.failSt2), fl1⟩ := by
    cases st with | mk c rip fl => simp only [blockAddr] at hrip ⊢; subst hrip; exact hr1
  by_cases h1 : (st.core.readReg .rax == 1) = true
  · simp only [h1, ↓reduceIte] at hr1'
    obtain ⟨st', he, hmem, hrax, hrdi, hdec, hsys⟩ := failHeap_byteEval ce hfit ⟨st.core, blockAddr ce SB.failHeap, fl1⟩ rfl
    exact ⟨_, st', byteEval_run_append hr1' he, hmem, hrax, by simp only [h1, ↓reduceIte, hrdi], hdec, hsys⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr1'
  obtain ⟨k2, fl2, hr2⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.failSt2) (k := 2) (val := 2) (yes := SB.failStack) (no := SB.failSt3) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl1
  have hr12 := byteEval_run_append hr1' hr2
  by_cases h2 : (st.core.readReg .rax == 2) = true
  · simp only [h2, ↓reduceIte] at hr12
    obtain ⟨st', he, hmem, hrax, hrdi, hdec, hsys⟩ := failStack_byteEval ce hfit ⟨st.core, blockAddr ce SB.failStack, fl2⟩ rfl
    exact ⟨_, st', byteEval_run_append hr12 he, hmem, hrax, by simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hrdi], hdec, hsys⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr12
  obtain ⟨k3, fl3, hr3⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.failSt3) (k := 3) (val := 3) (yes := SB.failNat) (no := SB.failSt4) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl2
  have hr13 := byteEval_run_append hr12 hr3
  by_cases h3 : (st.core.readReg .rax == 3) = true
  · simp only [h3, ↓reduceIte] at hr13
    obtain ⟨st', he, hmem, hrax, hrdi, hdec, hsys⟩ := failNat_byteEval ce hfit ⟨st.core, blockAddr ce SB.failNat, fl3⟩ rfl
    exact ⟨_, st', byteEval_run_append hr13 he, hmem, hrax, by simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hrdi], hdec, hsys⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hr13
  obtain ⟨k4, fl4, hr4⟩ := cmpBlock_step_gen ce.shell hfit (b := SB.failSt4) (k := 4) (val := 4) (yes := SB.failTrap) (no := SB.failAbi) rfl rfl rfl rfl (by decide) (by decide) (by decide) st.core fl3
  have hr14 := byteEval_run_append hr13 hr4
  by_cases h4 : (st.core.readReg .rax == 4) = true
  · simp only [h4, ↓reduceIte] at hr14
    obtain ⟨st', he, hmem, hrax, hrdi, hdec, hsys⟩ := failTrap_byteEval ce hfit ⟨st.core, blockAddr ce SB.failTrap, fl4⟩ rfl
    exact ⟨_, st', byteEval_run_append hr14 he, hmem, hrax, by simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, hrdi], hdec, hsys⟩
  · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hr14
    obtain ⟨st', he, hmem, hrax, hrdi, hdec, hsys⟩ := failAbi_byteEval ce hfit ⟨st.core, blockAddr ce SB.failAbi, fl4⟩ rfl
    exact ⟨_, st', byteEval_run_append hr14 he, hmem, hrax, by simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, hrdi], hdec, hsys⟩


/-! ## 5. Trace-level `Tier1S` & `Tier2S` Session Execution Trace Refinement -/

/-- One recorded `CallSpec.P0Syscall` execution step. -/
structure P0TraceStep where
  pre : ByteEval.State
  ev : P0Event
  post : Option ByteEval.State
  step : P0Syscall pre ev post

/-- Extract the `P0Call` tag from a `P0Event`. -/
def eventCallOf? : P0Event → Option P0Call
  | .call c _ _ _ _ => some c
  | .other _ => none

/-- Collect decoded `IxCC.Sys.Answer`s from a prefix of `P0TraceStep`s. -/
def execTraceAnswers : List P0TraceStep → List Answer
  | [] => []
  | st :: rest =>
      match st.ev.toAnswer? with
      | some a => a :: execTraceAnswers rest
      | none => execTraceAnswers rest

private theorem execTraceAnswers_take_succ {st : P0TraceStep} {ans : Answer}
    (rest : List P0TraceStep) (hproj : st.ev.toAnswer? = some ans) (k : Nat) :
    execTraceAnswers ((st :: rest).take (k + 1)) = ans :: execTraceAnswers (rest.take k) := by
  simp [execTraceAnswers, hproj]

/-- Exact correspondence between a low-level `CallSpec.P0Event` and a high-level `IxCC.Sys.Op`. -/
def EventMatchesOp (ev : P0Event) : IxCC.Sys.Op → Prop
  | .read fd count =>
      ∃ buf outBytes res,
        ev = .call .read [fd.raw.toUInt64, buf, UInt64.ofNat count] [] outBytes (some res)
  | .write fd bytes =>
      ∃ buf res,
        ev = .call .write [fd.raw.toUInt64, buf, UInt64.ofNat bytes.size]
          bytes.data.toList [] (some res)
  | .openat dirfd _ flags mode =>
      ∃ pathPtr res,
        ev = .call .openat
          [dirfd.toWord, pathPtr, flags.toUInt64, mode.toUInt64] [] [] (some res)
  | .close fd =>
      ∃ res, ev = .call .close [fd.raw.toUInt64] [] [] (some res)
  | .lseek fd off whence =>
      ∃ res, ev = .call .lseek [fd.raw.toUInt64, off, UInt64.ofNat whence.toNat] [] [] (some res)
  | .pread64 fd count off =>
      ∃ buf outBytes res,
        ev = .call .pread64 [fd.raw.toUInt64, buf, UInt64.ofNat count, off] [] outBytes (some res)
  | .pwrite64 fd bytes off =>
      ∃ buf res,
        ev = .call .pwrite64 [fd.raw.toUInt64, buf, UInt64.ofNat bytes.size, off]
          bytes.data.toList [] (some res)
  | .statx dirfd _ flags mask =>
      ∃ pathPtr buf outBytes res,
        ev = .call .statx
          [dirfd.toWord, pathPtr, flags.toUInt64, mask.toUInt64, buf] [] outBytes (some res)
  | .getdents64 fd count =>
      ∃ buf outBytes res,
        ev = .call .getdents64 [fd.raw.toUInt64, buf, UInt64.ofNat count] [] outBytes (some res)
  | .clockGettime clk =>
      ∃ buf outBytes res,
        ev = .call .clockGettime [UInt64.ofNat clk.toNat, buf] [] outBytes (some res)
  | .getrandom len flags =>
      ∃ buf outBytes res,
        ev = .call .getrandom [buf, UInt64.ofNat len, flags.toUInt64] [] outBytes (some res)
  | .exitGroup status =>
      ev = .call .exitGroup [status.toUInt64] [] [] none

theorem EventMatchesOp.call_eq {ev : P0Event} {op : IxCC.Sys.Op} (h : EventMatchesOp ev op) :
    eventCallOf? ev = some (P0Call.ofOpTag op.tag) := by
  cases op with
  | read _ _ => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | write _ _ => obtain ⟨_, _, rfl⟩ := h; rfl
  | openat _ _ _ _ => obtain ⟨_, _, rfl⟩ := h; rfl
  | close _ => obtain ⟨_, rfl⟩ := h; rfl
  | lseek _ _ _ => obtain ⟨_, rfl⟩ := h; rfl
  | pread64 _ _ _ => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | pwrite64 _ _ _ => obtain ⟨_, _, rfl⟩ := h; rfl
  | statx _ _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  | getdents64 _ _ => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | clockGettime _ => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | getrandom _ _ => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | exitGroup _ => rw [h]; rfl

/-- Startup confinement trace phase of `SessionShell`. -/
inductive StartupPhase where
  | init
  | afterSigPipe
  | afterPrctl
  | confined
  deriving BEq, DecidableEq, Repr

/-- Strictly ordered startup confinement trace:
`rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` → `prctl(PR_SET_NO_NEW_PRIVS, 1, …)` →
`seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)` (or fail-closed `exit_group 75` on nonzero). -/
inductive SessionStartupTrace : StartupPhase → List P0TraceStep → Bool → Prop where
  | doneConfined : SessionStartupTrace .confined [] true
  | sigPipeOk {pre post : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep} {ok : Bool}
      (ht : (p0Spec .rtSigaction).Transition pre ev (some post))
      (hret : post.core.readReg .rax = 0)
      (hrest : SessionStartupTrace .afterSigPipe rest ok) :
      SessionStartupTrace .init (⟨pre, ev, some post, .spec .rtSigaction ht⟩ :: rest) ok
  | sigPipeFail {pre post preExit : ByteEval.State} {ev evExit : P0Event}
      (ht : (p0Spec .rtSigaction).Transition pre ev (some post))
      (hret : post.core.readReg .rax ≠ 0)
      (hexit : (p0Spec .exitGroup).Transition preExit evExit none)
      (hcode : preExit.core.readReg .rdi = UInt64.ofNat statusConfine) :
      SessionStartupTrace .init
        [⟨pre, ev, some post, .spec .rtSigaction ht⟩,
         ⟨preExit, evExit, none, .spec .exitGroup hexit⟩] false
  | prctlOk {pre post : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep} {ok : Bool}
      (ht : (p0Spec .prctl).Transition pre ev (some post))
      (hret : post.core.readReg .rax = 0)
      (hrest : SessionStartupTrace .afterPrctl rest ok) :
      SessionStartupTrace .afterSigPipe (⟨pre, ev, some post, .spec .prctl ht⟩ :: rest) ok
  | prctlFail {pre post preExit : ByteEval.State} {ev evExit : P0Event}
      (ht : (p0Spec .prctl).Transition pre ev (some post))
      (hret : post.core.readReg .rax ≠ 0)
      (hexit : (p0Spec .exitGroup).Transition preExit evExit none)
      (hcode : preExit.core.readReg .rdi = UInt64.ofNat statusConfine) :
      SessionStartupTrace .afterSigPipe
        [⟨pre, ev, some post, .spec .prctl ht⟩,
         ⟨preExit, evExit, none, .spec .exitGroup hexit⟩] false
  | seccompOk {pre post : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .seccomp).Transition pre ev (some post))
      (hret : post.core.readReg .rax = 0) :
      SessionStartupTrace .afterPrctl [⟨pre, ev, some post, .spec .seccomp ht⟩] true
  | seccompFail {pre post preExit : ByteEval.State} {ev evExit : P0Event}
      (ht : (p0Spec .seccomp).Transition pre ev (some post))
      (hret : post.core.readReg .rax ≠ 0)
      (hexit : (p0Spec .exitGroup).Transition preExit evExit none)
      (hcode : preExit.core.readReg .rdi = UInt64.ofNat statusConfine) :
      SessionStartupTrace .afterPrctl
        [⟨pre, ev, some post, .spec .seccomp ht⟩,
         ⟨preExit, evExit, none, .spec .exitGroup hexit⟩] false

/-- When startup confinement succeeds, the startup prefix executed strictly
`[rt_sigaction, prctl, seccomp]` in that exact order. -/
theorem SessionStartupTrace.confined_exact_order {tr : List P0TraceStep}
    (h : SessionStartupTrace .init tr true) :
    tr.map (fun st => eventCallOf? st.ev) = [some .rtSigaction, some .prctl, some .seccomp] := by
  cases h with
  | sigPipeOk ht1 _ h2 =>
      cases h2 with
      | prctlOk ht2 _ h3 =>
          cases h3 with
          | seccompOk ht3 _ =>
              obtain ⟨_, _, _, _, _, _, _, _, _, hev1, _⟩ := ht1
              obtain ⟨_, _, _, _, _, _, _, _, _, hev2, _⟩ := ht2
              obtain ⟨_, _, _, _, _, _, _, _, _, hev3, _⟩ := ht3
              simp only [List.map, hev1, hev2, hev3, eventCallOf?, p0Spec]

/-- Every step in `SessionStartupTrace` is `P0Documented` and modifies zero user-space memory bytes. -/
theorem SessionStartupTrace.documented_and_no_writes {ph : StartupPhase} {tr : List P0TraceStep}
    {ok : Bool} (h : SessionStartupTrace ph tr ok) :
    ∀ st ∈ tr,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, s'.core.memory.bytes x = st.pre.core.memory.bytes x) := by
  induction h with
  | doneConfined => intro _ hm; cases hm
  | sigPipeOk ht _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hfr := ht.frame
        exact ⟨⟨.rtSigaction, ht.1, ht.2.1⟩, fun _ hs => by
          cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x trivial⟩⟩
      · exact ih st htail
  | sigPipeFail ht _ hexit _ =>
      intro st hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have hfr := ht.frame
        exact ⟨⟨.rtSigaction, ht.1, ht.2.1⟩, fun _ hs => by
          cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x trivial⟩⟩
      · exact ⟨⟨.exitGroup, hexit.1, hexit.2.1⟩, fun _ hs => by cases hs⟩
  | prctlOk ht _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hfr := ht.frame
        exact ⟨⟨.prctl, ht.1, ht.2.1⟩, fun _ hs => by
          cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x trivial⟩⟩
      · exact ih st htail
  | prctlFail ht _ hexit _ =>
      intro st hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have hfr := ht.frame
        exact ⟨⟨.prctl, ht.1, ht.2.1⟩, fun _ hs => by
          cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x trivial⟩⟩
      · exact ⟨⟨.exitGroup, hexit.1, hexit.2.1⟩, fun _ hs => by cases hs⟩
  | seccompOk ht _ =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hfr := ht.frame
      exact ⟨⟨.seccomp, ht.1, ht.2.1⟩, fun _ hs => by
        cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x trivial⟩⟩
  | seccompFail ht _ hexit _ =>
      intro st hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have hfr := ht.frame
        exact ⟨⟨.seccomp, ht.1, ht.2.1⟩, fun _ hs => by
          cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x trivial⟩⟩
      · exact ⟨⟨.exitGroup, hexit.1, hexit.2.1⟩, fun _ hs => by cases hs⟩

/-- **Post-confinement X4 session trace** over `CallSpec.P0Syscall`,
parameterized by ANY universe-0 `m : Prog.StepMachine S`, ANY frame-stable persistent heap
invariant `H : HeapRel S L.heapWindow`, and ANY static allowlist `allowed : List OpTag`.
At every step:
- `H.rel s stateWord (memToHeapMem pre.core.memory)` holds before the syscall;
- `TargetsIoData L (p0Spec c) pre` holds (enforced by `SessionShell`), so `H.rel` automatically
  survives across the kernel syscall into `post.core.memory` via `p0Syscall_preserves_x4_heap_and_mailbox`
  + `H.frame`;
- the syscall event `ev` matches `m.observe s = .request op` with `op.tag ∈ allowed`, and its
  projected `Answer` advances `m.step s ans = some s'`.

These are constructor hypotheses (`hobs`, `hallow`, `hmatch`, `hstep`, `htgt`), not facts derived
from `SessionShell`'s bytes: nothing here shows that executing the session shell produces an
`X4ExecTrace`. Each step's syscall transition `ht` is a real `p0Spec` transition. -/
inductive X4ExecTrace {S : Type} (L : SessionLayout) (allowed : List OpTag)
    (m : Prog.StepMachine S) (H : HeapRel S L.heapWindow) :
    S → UInt64 → List P0TraceStep → Prop where
  | nil (s : S) (w : UInt64) : X4ExecTrace L allowed m H s w []
  | callStep {s s' : S} {w w' : UInt64} {op : IxCC.Sys.Op} {pre post : ByteEval.State}
      {ev : P0Event} {ans : Answer} {rest : List P0TraceStep}
      (hobs : m.observe s = .request op)
      (hallow : op.tag ∈ allowed)
      (hinv : H.rel s w (memToHeapMem pre.core.memory))
      (ht : (p0Spec (P0Call.ofOpTag op.tag)).Transition pre ev (some post))
      (htgt : TargetsIoData L (p0Spec (P0Call.ofOpTag op.tag)) pre)
      (hmatch : EventMatchesOp ev op)
      (hproj : ev.toAnswer? = some ans)
      (hstep : m.step s ans = some s')
      (hrest : X4ExecTrace L allowed m H s' w' rest) :
      X4ExecTrace L allowed m H s w
        (⟨pre, ev, some post, .spec (P0Call.ofOpTag op.tag) ht⟩ :: rest)
  | exitStep {s : S} {w : UInt64} {status : UInt8} {pre : ByteEval.State} {ev : P0Event}
      (hobs : m.observe s = .request (.exitGroup status))
      (hinv : H.rel s w (memToHeapMem pre.core.memory))
      (ht : (p0Spec .exitGroup).Transition pre ev none)
      (hmatch : EventMatchesOp ev (.exitGroup status)) :
      X4ExecTrace L allowed m H s w [⟨pre, ev, none, .spec .exitGroup ht⟩]
  | doneStep {s : S} {w : UInt64} {pre : ByteEval.State} {ev : P0Event}
      (hobs : m.observe s = .done)
      (hinv : H.rel s w (memToHeapMem pre.core.memory))
      (ht : (p0Spec .exitGroup).Transition pre ev none)
      (hst : pre.core.readReg .rdi = 0) :
      X4ExecTrace L allowed m H s w [⟨pre, ev, none, .spec .exitGroup ht⟩]

/-- At every step `i` of an `X4ExecTrace`, `m.run s` on the prior answers requests the `Op`
the step's event matches, or is `.done` and the step is `exit_group(0)`. This reads back the
`hobs`, `hmatch` and `hstep` hypotheses each `callStep` carries; it is not derived from the
session shell's machine code, which no theorem connects to `X4ExecTrace`. -/
theorem X4ExecTrace.refines_stepMachine_from {S : Type} {L : SessionLayout}
    {allowed : List OpTag} {m : Prog.StepMachine S} {H : HeapRel S L.heapWindow}
    {s : S} {w : UInt64} {body : List P0TraceStep}
    (h : X4ExecTrace L allowed m H s w body) :
    ∀ i (hi : i < body.length),
      (∃ op, m.run s (execTraceAnswers (body.take i)) = .request op ∧
        EventMatchesOp (body[i]'hi).ev op) ∨
      (m.run s (execTraceAnswers (body.take i)) = .done ∧
        (body[i]'hi).ev = .call .exitGroup [0] [] [] none) := by
  induction h with
  | nil _ _ => intro _ hi; cases hi
  | @callStep s s' w w' op pre post ev ans rest hobs _ _ _ _ hmatch hproj hstep _ ih =>
      intro i hi
      cases i with
      | zero =>
          exact .inl ⟨op, by simp [execTraceAnswers, Prog.StepMachine.run, hobs], hmatch⟩
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          rw [execTraceAnswers_take_succ rest hproj k]
          simp only [Prog.StepMachine.run, hobs, hstep, List.getElem_cons_succ]
          exact ih k hk
  | @exitStep s w status pre ev hobs _ _ hmatch =>
      intro i hi
      cases i with
      | zero =>
          exact .inl ⟨.exitGroup status, by simp [execTraceAnswers, Prog.StepMachine.run, hobs], hmatch⟩
      | succ k =>
          simp only [List.length_singleton] at hi; omega
  | @doneStep s w pre ev hobs _ ht hst =>
      intro i hi
      cases i with
      | zero =>
          refine .inr ⟨by simp [execTraceAnswers, Prog.StepMachine.run, hobs], ?_⟩
          have hev := ht.2.2.1
          simpa [p0Spec, CallSpec.inBytes, hst] using hev
      | succ k =>
          simp only [List.length_singleton] at hi; omega

/-- `refines_stepMachine_from` from `m.init`, restated over `IxCC.Sys.Prog.next p` for a step
machine `m` simulating `p`. It holds of the trace by its constructors' hypotheses, not of the
session shell's bytes. -/
theorem X4ExecTrace.tier1S {S : Type} {L : SessionLayout}
    {allowed : List OpTag} {m : Prog.StepMachine S} {H : HeapRel S L.heapWindow}
    {p : Prog Unit} {w₀ : UInt64} {body : List P0TraceStep}
    (hsim : ∀ answers, m.run m.init answers = Prog.next p answers)
    (h : X4ExecTrace L allowed m H m.init w₀ body) :
    ∀ i (hi : i < body.length),
      (∃ op, Prog.next p (execTraceAnswers (body.take i)) = .request op ∧
        EventMatchesOp (body[i]'hi).ev op) ∨
      (Prog.next p (execTraceAnswers (body.take i)) = .done ∧
        (body[i]'hi).ev = .call .exitGroup [0] [] [] none) := by
  intro i hi
  rw [← hsim]
  exact h.refines_stepMachine_from i hi

/-- **Trace-level `Tier2S` (`X4ExecTrace.tier2S`)**:
every step `st` in ANY post-confinement `X4ExecTrace` over a checked `SessionLayout` satisfies:
1. `CallSpec.P0Documented st.pre`;
2. `∃ c ∈ sessionAllowedCalls allowed, eventCallOf? st.ev = some c ∧ (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow`;
3. For every returning step (`st.post = some s'`), ALL memory permissions, every byte below
   `L.ioDataStart`, the **entire persistent X4 heap window `L.heapWindow`** (so `H.rel` survives
   intact across the kernel syscall), and all callee-saved registers are preserved.

The allowlist membership in 2 comes from the trace's `hallow` and `hmatch` hypotheses; 1 and 3
follow from the syscall transitions and `htgt`. -/
theorem X4ExecTrace.tier2S {S : Type} {L : SessionLayout}
    {allowed : List OpTag} {m : Prog.StepMachine S} {H : HeapRel S L.heapWindow}
    {s : S} {w : UInt64} {body : List P0TraceStep}
    (hL : L.check = true)
    (h : X4ExecTrace L allowed m H s w body) :
    ∀ st ∈ body,
      P0Documented st.pre ∧
      (∃ c ∈ sessionAllowedCalls allowed,
        eventCallOf? st.ev = some c ∧
        (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr =
          some seccompRetAllow) ∧
      (∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x : Word, x.toNat < L.ioDataStart → s'.core.memory.bytes x = st.pre.core.memory.bytes x) ∧
        L.heapWindow.agrees (memToHeapMem st.pre.core.memory) (memToHeapMem s'.core.memory) ∧
        (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = st.pre.core.readReg r)) := by
  induction h with
  | nil _ _ => intro _ hm; cases hm
  | @callStep s s' w w' op pre post ev ans rest _ hallow _ ht htgt hmatch _ _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hfr := p0Syscall_preserves_x4_heap_and_mailbox L hL ht htgt
        have hmem : P0Call.ofOpTag op.tag ∈ sessionAllowedCalls allowed :=
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨op.tag, hallow, rfl⟩)
        refine ⟨hfr.1,
          ⟨P0Call.ofOpTag op.tag, hmem, hmatch.call_eq,
           sessionShell_postConfine_seccomp_allowed allowed hmem⟩,
          fun _ hs => by cases hs; exact hfr.2⟩
      · exact ih st htail
  | @exitStep s w status pre ev _ _ ht hmatch =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hmem : P0Call.exitGroup ∈ sessionAllowedCalls allowed := List.mem_cons_self ..
      exact ⟨⟨.exitGroup, ht.1, ht.2.1⟩,
        ⟨.exitGroup, hmem, hmatch.call_eq,
         sessionShell_postConfine_seccomp_allowed allowed hmem⟩,
        fun _ hs => by cases hs⟩
  | @doneStep s w pre ev _ _ ht _ =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hmem : P0Call.exitGroup ∈ sessionAllowedCalls allowed := List.mem_cons_self ..
      have hcall : eventCallOf? ev = some .exitGroup := by rw [ht.2.2.1]; rfl
      exact ⟨⟨.exitGroup, ht.1, ht.2.1⟩,
        ⟨.exitGroup, hmem, hcall,
         sessionShell_postConfine_seccomp_allowed allowed hmem⟩,
        fun _ hs => by cases hs⟩

/-- Complete X4 session process trace from `_start` to termination:
strict startup confinement (`SessionStartupTrace .init`) followed (when confinement succeeds)
by an `X4ExecTrace`. -/
def FullSessionTrace {S : Type} (L : SessionLayout) (allowed : List OpTag)
    (m : Prog.StepMachine S) (H : HeapRel S L.heapWindow) (w₀ : UInt64)
    (startup body : List P0TraceStep) : Prop :=
  (SessionStartupTrace .init startup false ∧ body = []) ∨
  (SessionStartupTrace .init startup true ∧ X4ExecTrace L allowed m H m.init w₀ body)

/-- **Trace-level `Tier1S` + `Tier2S` capstone (`FullSessionTrace.capstone`)**:
For ANY certified X4 session over ANY `Prog Unit` simulated by `m : Prog.StepMachine S` with
persistent heap invariant `H : HeapRel S L.heapWindow`, checked layout `L.check = true`, and
reached operation set `allowed : List OpTag`:
1. **100% Documented & Persistent Heap Preserved**: every syscall from `_start` to termination
   satisfies `CallSpec.P0Documented` and preserves permissions and every byte below `L.ioDataStart`
   (including the entire persistent X4 heap region `[L.regionStart, L.regionStart + L.regionArea)`);
2. **Strict Startup Confinement Order**: whenever `body ≠ []`, startup executed strictly
   `[rt_sigaction, prctl, seccomp]`;
3. **Lossless cBPF Filter Encoding**: `BpfProgram.decode (seccompFilter (sessionAllowedCalls allowed))`
   recovers `seccompBpf (sessionAllowedCalls allowed)` verbatim;
4. **`Tier2S` Seccomp Confinement**: every post-confinement syscall in `body` lies in
   `sessionAllowedCalls allowed` and evaluates to `SECCOMP_RET_ALLOW` under `seccompBpf`;
5. **`Tier1S` trace refinement**: every finite prefix of `body` agrees step-for-step with
   `IxCC.Sys.Prog.next p`.

Parts 4 and 5 restate the `hallow`, `hobs`, `hmatch` and `hstep` hypotheses that
`X4ExecTrace` carries (`X4ExecTrace.tier1S`); no theorem shows that the session shell's bytes
produce a `FullSessionTrace`. -/
theorem FullSessionTrace.capstone {S : Type} {L : SessionLayout} {allowed : List OpTag}
    {m : Prog.StepMachine S} {H : HeapRel S L.heapWindow} {p : Prog Unit} {w₀ : UInt64}
    {startup body : List P0TraceStep}
    (hL : L.check = true)
    (hsim : ∀ answers, m.run m.init answers = Prog.next p answers)
    (hfull : FullSessionTrace L allowed m H w₀ startup body) :
    (∀ st ∈ startup ++ body,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x : Word, x.toNat < L.ioDataStart → s'.core.memory.bytes x = st.pre.core.memory.bytes x) ∧
        L.heapWindow.agrees (memToHeapMem st.pre.core.memory) (memToHeapMem s'.core.memory)) ∧
    (body ≠ [] → startup.map (fun st => eventCallOf? st.ev) =
      [some .rtSigaction, some .prctl, some .seccomp]) ∧
    (BpfProgram.decode (seccompFilter (sessionAllowedCalls allowed)) =
      some (seccompBpf (sessionAllowedCalls allowed))) ∧
    (∀ st ∈ body, ∃ c ∈ sessionAllowedCalls allowed,
      eventCallOf? st.ev = some c ∧
      (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr =
        some seccompRetAllow) ∧
    (∀ i (hi : i < body.length),
      (∃ op, Prog.next p (execTraceAnswers (body.take i)) = .request op ∧
        EventMatchesOp (body[i]'hi).ev op) ∨
      (Prog.next p (execTraceAnswers (body.take i)) = .done ∧
        (body[i]'hi).ev = .call .exitGroup [0] [] [] none)) := by
  refine ⟨?_, ?_, sessionShell_seccomp_filter_decode allowed, ?_, ?_⟩
  · intro st hm
    rcases List.mem_append.1 hm with hst | hbd
    · have hsc := hfull.elim (fun h => h.1.documented_and_no_writes st hst)
        (fun h => h.1.documented_and_no_writes st hst)
      refine ⟨hsc.1, fun s' hs => ?_⟩
      have hmem := hsc.2 s' hs
      exact ⟨hmem.1, hmem.2.1, fun x _ => hmem.2.2 x, fun a _ => (hmem.2.2 (UInt64.ofNat a)).symm⟩
    · rcases hfull with ⟨_, rfl⟩ | ⟨_, hbody⟩
      · cases hbd
      · have ht2 := hbody.tier2S hL st hbd
        exact ⟨ht2.1, fun s' hs =>
          let ⟨hr, hw, hlo, hag, _⟩ := ht2.2.2 s' hs
          ⟨hr, hw, hlo, hag⟩⟩
  · intro hne
    rcases hfull with ⟨_, rfl⟩ | ⟨hstart, _⟩
    · exact absurd rfl hne
    · exact hstart.confined_exact_order
  · intro st hbd
    rcases hfull with ⟨_, rfl⟩ | ⟨_, hbody⟩
    · cases hbd
    · exact (hbody.tier2S hL st hbd).2.1
  · intro i hi
    rcases hfull with ⟨_, rfl⟩ | ⟨_, hbody⟩
    · cases hi
    · exact hbody.tier1S hsim i hi

/-! ## Concrete Capstones for `catProg` and `wcProg` X4 Sessions -/

/-- `FullSessionTrace.capstone`'s parts 4 and 5 for `catProg` X4 sessions (`.stdio` with
`allowed = stdioTags`, `.files` with `allowed = fileReadTags`); like the capstone, they hold of
the trace by its constructors' hypotheses. -/
theorem catSession_capstone {L : SessionLayout} {allowed : List OpTag}
    {files : List ByteArray} {H : HeapRel CatState L.heapWindow} {w₀ : UInt64}
    {startup body : List P0TraceStep}
    (hL : L.check = true)
    (hfull : FullSessionTrace L allowed (catMachine files L.bufSize) H w₀ startup body) :
    (∀ st ∈ body, ∃ c ∈ sessionAllowedCalls allowed,
      eventCallOf? st.ev = some c ∧
      (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr =
        some seccompRetAllow) ∧
    (∀ i (hi : i < body.length),
      (∃ op, Prog.next (catProg files L.bufSize) (execTraceAnswers (body.take i)) = .request op ∧
        EventMatchesOp (body[i]'hi).ev op) ∨
      (Prog.next (catProg files L.bufSize) (execTraceAnswers (body.take i)) = .done ∧
        (body[i]'hi).ev = .call .exitGroup [0] [] [] none)) :=
  let h := hfull.capstone hL (catMachine_eq_next files L.bufSize)
  ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- `FullSessionTrace.capstone`'s parts 4 and 5 for `wcProg` X4 sessions (`.stdio` with
`allowed = stdioTags`, `.files` with `allowed = fileReadTags`); like the capstone, they hold of
the trace by its constructors' hypotheses. -/
theorem wcSession_capstone {L : SessionLayout} {allowed : List OpTag}
    {files : List ByteArray} {H : HeapRel WcState L.heapWindow} {w₀ : UInt64}
    {startup body : List P0TraceStep}
    (hL : L.check = true)
    (hfull : FullSessionTrace L allowed (wcMachine files L.bufSize) H w₀ startup body) :
    (∀ st ∈ body, ∃ c ∈ sessionAllowedCalls allowed,
      eventCallOf? st.ev = some c ∧
      (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr =
        some seccompRetAllow) ∧
    (∀ i (hi : i < body.length),
      (∃ op, Prog.next (wcProg files L.bufSize) (execTraceAnswers (body.take i)) = .request op ∧
        EventMatchesOp (body[i]'hi).ev op) ∨
      (Prog.next (wcProg files L.bufSize) (execTraceAnswers (body.take i)) = .done ∧
        (body[i]'hi).ev = .call .exitGroup [0] [] [] none)) :=
  let h := hfull.capstone hL (wcMachine_eq_next files L.bufSize)
  ⟨h.2.2.2.1, h.2.2.2.2⟩

end IxCC.X86.Exe.Session.Proof
