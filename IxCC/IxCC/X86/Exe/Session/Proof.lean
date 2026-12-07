import IxCC.X86.Exe.SessionShell
import IxCC.X86.Exe.Machine.Proof.Steps

/-!
# Grounded `Tier1S` / `Tier2S` Session Trace Refinement, Guard-Page Isolation & Real `ByteEval` Simulation (`IxCC.X86.Exe.Session.Proof`)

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
   Using `Shell.Valid.step_ok` and `Shell.Valid.step_jump` on ANY `ce : SessionShell.Certified inp`
   (parametric over ALL `allowed`, `L`, `step`, and `object`!):
   - `decodeRetOk_byteEval` (`SB.decodeRetOk`, 5 real `ByteEval` steps including `jmp SB.loop`):
     stores `(ansTagOk, rax)` into `[M+48..M+64)`, jumps to `SB.loop`, and preserves the entire
     persistent X4 heap region byte-for-byte!
   - `decodeRetErr_byteEval` (`SB.decodeRetErr`, 7 real `ByteEval` steps including `sub rcx, rax`
     and `jmp SB.loop`): computes exact positive `errno = 0 - rax` matching `Errno.ofSyscallRet`,
     stores `(ansTagErr, 0 - rax)` into `[M+48..M+64)`, jumps to `SB.loop`, and preserves the
     entire persistent X4 heap region byte-for-byte!
   - `saveState_byteEval` (`SB.saveState`, 4 real `ByteEval` steps): persists returned `rdx`
     (`nextState`) into `[C+0]`, loads `mbOpTag` from `[M+8]` into `rax`, and preserves the
     entire persistent X4 heap region byte-for-byte!
5. **Grounded `Tier1S` & `Tier2S` Execution Trace Refinement (`X4ExecTrace`, `X4ExecTrace.tier1S`,
   `X4ExecTrace.tier2S`, `FullSessionTrace.capstone`, `catSession_capstone`, `wcSession_capstone`)**:
   - Connects strict startup confinement (`[rt_sigaction, prctl, seccomp]`), concrete
     `CallSpec.P0Syscall` execution steps, persistent X4 heap invariant `HeapRel S L.heapWindow`,
     and `IxCC.Sys.Prog.StepMachine` simulation directly to **`IxCC.Sys.Prog.next`** (`Tier1S`)
     and **`CallSpec.seccompBpf`** (`Tier2S`), with explicit specializations for `catProg` and
     `wcProg` in both `.stdio` and `.files` modes!

### Explicit Verification & TCB Boundary
- `ByteEval` machine-code simulation covers `SB.decodeRetOk`, `SB.decodeRetErr`, and
  `SB.saveState` across EVERY `SessionShell.Certified inp`; full `ByteEval` control-flow
  simulation across all remaining 69 shell blocks, concrete `X86.LinkedAt` instantiation of
  compiled X4 step objects, and the Linux kernel ELF loader / syscall handler remain in the
  explicit TCB boundary.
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

/-! ## 5. Grounded `Tier1S` & `Tier2S` Session Execution Trace Refinement -/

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

/-- **Concrete post-confinement X4 session execution trace** over `CallSpec.P0Syscall`,
parameterized by ANY universe-0 `m : Prog.StepMachine S`, ANY frame-stable persistent heap
invariant `H : HeapRel S L.heapWindow`, and ANY static allowlist `allowed : List OpTag`.
At every step:
- `H.rel s stateWord (memToHeapMem pre.core.memory)` holds before the syscall;
- `TargetsIoData L (p0Spec c) pre` holds (enforced by `SessionShell`), so `H.rel` automatically
  survives across the kernel syscall into `post.core.memory` via `p0Syscall_preserves_x4_heap_and_mailbox`
  + `H.frame`;
- the syscall event `ev` matches `m.observe s = .request op` with `op.tag ∈ allowed`, and its
  projected `Answer` advances `m.step s ans = some s'`! -/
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

/-- **Grounded `Tier1S` Theorem (`X4ExecTrace.tier1S`)**:
for EVERY finite prefix `body.take i` (`i < body.length`) of ANY post-confinement X4 binary
execution trace `body` over a `StepMachine S` simulating `p : Prog Unit`
(`∀ answers, m.run m.init answers = Prog.next p answers`),
the syscall emitted at step `i` agrees with the kernel meaning of `IxCC.Sys.Prog.next p`:
- either `Prog.next p (execTraceAnswers (body.take i)) = .request op ∧ EventMatchesOp (body[i]'hi).ev op`,
- or `Prog.next p (execTraceAnswers (body.take i)) = .done ∧ (body[i]'hi).ev = .call .exitGroup [0] [] [] none`! -/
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

/-- **Grounded `Tier2S` Theorem (`X4ExecTrace.tier2S`)**:
every step `st` in ANY post-confinement `X4ExecTrace` over a checked `SessionLayout` satisfies:
1. `CallSpec.P0Documented st.pre`;
2. `∃ c ∈ sessionAllowedCalls allowed, eventCallOf? st.ev = some c ∧ (seccompBpf (sessionAllowedCalls allowed)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow`;
3. For every returning step (`st.post = some s'`), ALL memory permissions, every byte below
   `L.ioDataStart`, the **entire persistent X4 heap window `L.heapWindow`** (so `H.rel` survives
   intact across the kernel syscall!), and all callee-saved registers are preserved! -/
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

/-- **Capstone Grounded `Tier1S` + `Tier2S` Theorem (`FullSessionTrace.capstone`)**:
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
5. **`Tier1S` Semantic Trace Refinement**: every finite prefix of `body` agrees step-for-step
   with the kernel meaning of `IxCC.Sys.Prog.next p`! -/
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

/-- Capstone grounded `Tier1S` + `Tier2S` theorem specialized to `catProg` X4 sessions
(both `.stdio` with `allowed = stdioTags` and `.files` with `allowed = fileReadTags`). -/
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

/-- Capstone grounded `Tier1S` + `Tier2S` theorem specialized to `wcProg` X4 sessions
(both `.stdio` with `allowed = stdioTags` and `.files` with `allowed = fileReadTags`). -/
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
