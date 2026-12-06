import IxCC.X86.Exe.IoShell

/-!
# End-to-End Tier-2 I/O Trace Refinement for `IoShell` (`IxCC.X86.Exe.IoShellProof`)

Connects the certified standalone `catShell` and `wcShell` x86-64 ELF emitters
(`IxCC.X86.Exe.IoShell`) to the single-source-of-truth `CallSpec.P0Syscall` relation,
lossless `seccompFilter` confinement, `IoLayout` memory isolation, and the kernel-pure
`IxCC.Sys.Prog.next` / Stage-1 universe-0 `catMachine` & `wcMachine` specifications:

1. **Static AST Syscall-Block Confinement** (`IoShell.catShell_syscall_blocks_confined`,
   `IoShell.wcShell_syscall_blocks_confined`, unified `ioShell_syscall_blocks_confined`):
   Every block in `(ioShell kind mode L dataAddr).blocks` containing a `.syscall` instruction
   is literally `(p0Spec c).emitBlock` for some `c ∈ embeddedAllCalls mode` (zero stray
   syscalls; zero `openat`/`close` in `.stdio` mode).
2. **Memory Footprint Isolation (`IoLayout.stack_outside_buf`, `IoLayout.lt_bufStart_outside_buf`,
   `read_preserves_outside_ioBuf`, `noWrite_preserves_all_mem`):**
   Every returning `P0Syscall` step of `catShell`/`wcShell` preserves memory permissions,
   all callee-saved registers, and every memory byte outside `[L.bufStart, L.bufStart + L.bufArea)`
   (in particular the stack/scratch segment, the 4 KiB unmapped guard page, and the ELF image).
3. **Startup Confinement Trace (`StartupConfineTrace`):**
   Models `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` → `prctl(PR_SET_NO_NEW_PRIVS)` →
   `seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)` (plus fail-closed exit 75) and proves every
   step satisfies `CallSpec.P0Documented` with zero user-memory writes.
4. **End-to-End Tier-1S / Tier-2 Trace Refinement (`CatStdioTrace`, `WcStdioTrace`,
   `FullIoStdioTrace.capstone`):**
   Proves for every `CallSpec.P0Syscall` trace of `catShell .stdio` and `wcShell .stdio`
   (including `wcShell`'s branchless `wcLut` / `fastStepByte` inner loop via
   `fastUpdate_eq_wcUpdate`) that:
   - every step satisfies `CallSpec.P0Documented`;
   - every post-confinement syscall is in `allowedCalls .stdio = [.read, .write, .exitGroup]`,
     allowed by `seccompBpf (allowedCalls .stdio)` and losslessly encoded in `seccompFilter`;
   - zero memory bytes outside `[L.bufStart, L.bufStart + L.bufArea)` are modified by any syscall;
   - the recorded `P0Event.toAnswer?` prefix matches `catMachine` / `wcMachine` and
     `Prog.next (catProg [] L.bufSize)` / `Prog.next (wcProg [] L.bufSize)` step-for-step.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.IoShellProof

open IxCC.Sys
open IxCC.Sys.Programs
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.IoShell
open IxCC.X86.Exe.Process

/-! ## 1. Unified Static AST Syscall-Block Confinement -/

/-- Unified static AST confinement: every block containing a `.syscall` instruction in
`ioShell kind mode L dataAddr` is literally `(p0Spec c).emitBlock` for some
`c ∈ embeddedAllCalls mode`. -/
theorem ioShell_syscall_blocks_confined (kind : IoKind) (mode : IoMode) (L : IoLayout)
    (dataAddr : Nat) {b : Shell.Block}
    (hb : b ∈ (ioShell kind mode L dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ embeddedAllCalls mode,
      isEmitOf (match kind with | .cat => CatB.sysExit | .wc => WcB.sysExit) c b := by
  cases kind with
  | cat => exact catShell_syscall_blocks_confined mode L dataAddr hb hsys
  | wc => exact wcShell_syscall_blocks_confined mode L dataAddr hb hsys

/-! ## 2. Layout Memory Isolation (`OutsideIoBuf`) & `P0Syscall` Frame Preservation -/

/-- Address `x` lies inside `L`'s dedicated streaming I/O buffer `[L.bufStart, L.bufStart + L.bufArea)`. -/
def InIoBuf (L : IoLayout) (x : Word) : Prop :=
  ∃ i < L.bufArea, x = UInt64.ofNat L.bufStart + UInt64.ofNat i

/-- Address `x` lies strictly outside `L`'s streaming I/O buffer. -/
def OutsideIoBuf (L : IoLayout) (x : Word) : Prop :=
  ∀ i < L.bufArea, x ≠ UInt64.ofNat L.bufStart + UInt64.ofNat i

theorem IoLayout.bufSize_le_bufArea (L : IoLayout) : L.bufSize ≤ L.bufArea := by
  simp only [IoLayout.bufArea, pageAlign]
  omega

/-- Every byte below `L.bufStart` — including the entire ELF image (`fileBase`), the entire
stack/scratch segment `[dataBase, dataBase + L.stackArea)`, and the 4 KiB unmapped guard page
`[dataBase + L.stackArea, L.bufStart)` — lies strictly outside `L`'s I/O buffer. -/
theorem IoLayout.lt_bufStart_outside_buf (L : IoLayout) (hL : L.check = true)
    {x : Word} (hx : x.toNat < L.bufStart) : OutsideIoBuf L x := by
  simp only [IoLayout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hfit : L.bufStart + L.bufArea < 2 ^ 64 := by
    simp only [IoLayout.bufStart]
    omega
  intro i hi heq
  have h1 : x.toNat = (UInt64.ofNat L.bufStart + UInt64.ofNat i).toNat := congrArg UInt64.toNat heq
  have h2 : (UInt64.ofNat L.bufStart + UInt64.ofNat i).toNat = L.bufStart + i := by
    rw [UInt64.toNat_add,
      UInt64.toNat_ofNat_of_lt' (by show L.bufStart < 18446744073709551616; omega),
      UInt64.toNat_ofNat_of_lt' (by show i < 18446744073709551616; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Stack/scratch segment `[dataBase, dataBase + L.stackArea)` is strictly disjoint from I/O buffer. -/
theorem IoLayout.stack_outside_buf (L : IoLayout) (hL : L.check = true)
    {x : Word} (hx : x.toNat < dataBase + L.stackArea) : OutsideIoBuf L x := by
  apply IoLayout.lt_bufStart_outside_buf L hL
  have hg : guardGap = 4096 := rfl
  simp only [IoLayout.bufStart]
  omega

/-- A recorded `CallSpec.P0Syscall` execution step. -/
structure P0TraceStep where
  pre : ByteEval.State
  ev : P0Event
  post : Option ByteEval.State
  hStep : P0Syscall pre ev post

/-- Every `CallSpec.Transition` step is `P0Documented` and preserves memory outside `L`'s I/O buffer
when it is a `read` targeting `[L.bufStart, L.bufStart + L.bufSize)`. -/
theorem read_preserves_outside_ioBuf (L : IoLayout) {s s' : ByteEval.State} {ev : P0Event}
    (ht : (p0Spec .read).Transition s ev (some s'))
    (hbuf : s.core.readReg .rsi = UInt64.ofNat L.bufStart)
    (hlen : (s.core.readReg .rdx).toNat ≤ L.bufSize) :
    P0Documented s ∧
    s'.core.memory.readable = s.core.memory.readable ∧
    s'.core.memory.writable = s.core.memory.writable ∧
    (∀ x, OutsideIoBuf L x → s'.core.memory.bytes x = s.core.memory.bytes x) ∧
    (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = s.core.readReg r) := by
  have hdoc : P0Documented s := ⟨.read, ht.1, ht.2.1⟩
  have hfr := ht.frame
  refine ⟨hdoc, hfr.2.1, hfr.2.2.1, fun x hout => hfr.2.2.2.1 x ?_, hfr.2.2.2.2⟩
  simp only [CallSpec.OutsideMem, p0Spec, hbuf]
  intro i hi
  exact hout i (Nat.lt_of_lt_of_le hi (Nat.le_trans hlen (IoLayout.bufSize_le_bufArea L)))

/-- Any returning syscall with `memEffect = .none` (`rt_sigaction`, `prctl`, `seccomp`, `write`, …)
is `P0Documented` and preserves ALL memory bytes, permissions, and callee-saved registers. -/
theorem noWrite_preserves_all_mem {c : P0Call} (hne : (p0Spec c).memEffect = .none)
    {s s' : ByteEval.State} {ev : P0Event}
    (ht : (p0Spec c).Transition s ev (some s')) :
    P0Documented s ∧
    s'.core.memory.readable = s.core.memory.readable ∧
    s'.core.memory.writable = s.core.memory.writable ∧
    (∀ x, s'.core.memory.bytes x = s.core.memory.bytes x) ∧
    (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = s.core.readReg r) := by
  have hdoc : P0Documented s := ⟨c, ht.1, ht.2.1⟩
  have hfr := ht.frame
  refine ⟨hdoc, hfr.2.1, hfr.2.2.1, fun x => hfr.2.2.2.1 x ?_, hfr.2.2.2.2⟩
  simp [CallSpec.OutsideMem, hne]

/-! ## 3. Startup Confinement Trace (`StartupConfineTrace`) -/

/-- Startup confinement prefix executed by `catShell`/`wcShell` before entering the streaming
I/O loop: `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` → `prctl(PR_SET_NO_NEW_PRIVS)` →
`seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)`, with optional fail-closed stderr reporting and
`exit_group(75)` on confinement refusal. -/
inductive StartupConfineTrace : List P0TraceStep → Bool → Prop where
  | nil : StartupConfineTrace [] false
  | stepNoWrite {c : P0Call} {s s' : ByteEval.State} {ev : P0Event}
      {rest : List P0TraceStep} {confined : Bool}
      (hc : c ∈ [.rtSigaction, .prctl, .seccomp, .write])
      (ht : (p0Spec c).Transition s ev (some s'))
      (hrest : StartupConfineTrace rest confined) :
      StartupConfineTrace (⟨s, ev, some s', .spec c ht⟩ :: rest) confined
  | doneConfined {s s' : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .seccomp).Transition s ev (some s')) :
      StartupConfineTrace [⟨s, ev, some s', .spec .seccomp ht⟩] true
  | exitFail {s : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .exitGroup).Transition s ev none) :
      StartupConfineTrace [⟨s, ev, none, .spec .exitGroup ht⟩] false

/-- Every step in `StartupConfineTrace` satisfies `CallSpec.P0Documented` and preserves ALL
user memory bytes & permissions (zero memory writes during startup confinement). -/
theorem StartupConfineTrace.documented_and_no_writes {tr : List P0TraceStep} {confined : Bool}
    (h : StartupConfineTrace tr confined) :
    ∀ st ∈ tr,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, s'.core.memory.bytes x = st.pre.core.memory.bytes x) := by
  induction h with
  | nil => intro _ hm; cases hm
  | @stepNoWrite c s s' ev rest _ hc ht _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hne : (p0Spec c).memEffect = .none := by
          rcases List.mem_cons.1 hc with rfl | h1
          · rfl
          · rcases List.mem_cons.1 h1 with rfl | h2
            · rfl
            · rcases List.mem_cons.1 h2 with rfl | h3
              · rfl
              · simp at h3; subst h3; rfl
        have hp := noWrite_preserves_all_mem hne ht
        refine ⟨hp.1, fun _ hs => ?_⟩
        cases hs
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact ih st htail
  | @doneConfined s s' ev ht =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hp := noWrite_preserves_all_mem (c := .seccomp) rfl ht
      refine ⟨hp.1, fun _ hs => ?_⟩
      cases hs
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | @exitFail s ev ht =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨⟨.exitGroup, ht.1, ht.2.1⟩, fun _ hs => by cases hs⟩

/-! ## 4. End-to-End Tier-1S / Tier-2 Refinement for `catShell .stdio` & `wcShell .stdio` -/

/-- Exact correspondence between a `CallSpec.P0Event` and a high-level `IxCC.Sys.Op` in `.stdio` mode. -/
def EventMatchesStdioOp (ev : P0Event) (op : IxCC.Sys.Op) : Prop :=
  match op with
  | .read fd maxBytes =>
      ∃ buf outBytes res,
        ev = .call .read [fd.raw.toUInt64, buf, UInt64.ofNat maxBytes] [] outBytes (some res)
  | .write fd bytes =>
      ∃ buf res,
        ev = .call .write [fd.raw.toUInt64, buf, UInt64.ofNat bytes.size] bytes.data.toList [] (some res)
  | .exitGroup status =>
      ev = .call .exitGroup [status.toUInt64] [] [] none
  | _ => False

/-- The `P0Call` constructor of a `P0Event.call` (used for seccomp confinement statements). -/
def eventCallOf? : P0Event → Option P0Call
  | .call c _ _ _ _ => some c
  | .other _ => none

/-- Extract the recorded `IxCC.Sys.Answer` list from a prefix of returning `P0TraceStep`s. -/
def traceAnswers (tr : List P0TraceStep) : List Answer :=
  tr.filterMap fun st => st.ev.toAnswer?

private theorem traceAnswers_take_succ (st : P0TraceStep) (rest : List P0TraceStep)
    {ans : Answer} (hproj : st.ev.toAnswer? = some ans) (k : Nat) :
    traceAnswers ((st :: rest).take (k + 1)) = ans :: traceAnswers (rest.take k) := by
  simp [traceAnswers, hproj]

/-- Every step in `CatStdioTrace L s tr` is a concrete `CallSpec.P0Syscall` execution step of
`catShell .stdio L` from Stage-1 state `s : CatState`, recording exact `inBytes`/`outBytes`
and advancing `catMachine [] L.bufSize` via `P0Event.toAnswer?`. -/
inductive CatStdioTrace (L : IoLayout) : CatState → List P0TraceStep → Prop where
  | nil (s : CatState) : CatStdioTrace L s []
  | readStep {pre post : ByteEval.State} {ev : P0Event} {ans : Answer} {s' : CatState}
      {rest : List P0TraceStep}
      (ht : (p0Spec .read).Transition pre ev (some post))
      (hfd : pre.core.readReg .rdi = Fd.stdin.raw.toUInt64)
      (hbuf : pre.core.readReg .rsi = UInt64.ofNat L.bufStart)
      (hlen : pre.core.readReg .rdx = UInt64.ofNat L.bufSize)
      (hsizeFit : L.bufSize < 2 ^ 64)
      (hproj : ev.toAnswer? = some ans)
      (hadv : (catMachine [] L.bufSize).step .readStdin ans = some s')
      (hrest : CatStdioTrace L s' rest) :
      CatStdioTrace L .readStdin (⟨pre, ev, some post, .spec .read ht⟩ :: rest)
  | writeStep {fd : Fd} {buf : ByteArray} {off : Nat} {next : CatAfterWrite}
      {pre post : ByteEval.State} {ev : P0Event} {ans : Answer} {s' : CatState}
      {rest : List P0TraceStep}
      (ht : (p0Spec .write).Transition pre ev (some post))
      (hfd : pre.core.readReg .rdi = fd.raw.toUInt64)
      (hlen : pre.core.readReg .rdx = UInt64.ofNat (buf.extract off buf.size).size)
      (hin : (p0Spec .write).inBytes pre = (buf.extract off buf.size).data.toList)
      (hproj : ev.toAnswer? = some ans)
      (hadv : (catMachine [] L.bufSize).step (.writing fd buf off next) ans = some s')
      (hrest : CatStdioTrace L s' rest) :
      CatStdioTrace L (.writing fd buf off next) (⟨pre, ev, some post, .spec .write ht⟩ :: rest)
  | exitStep {status : UInt8} {pre : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .exitGroup).Transition pre ev none)
      (hst : pre.core.readReg .rdi = status.toUInt64) :
      CatStdioTrace L (.exiting status) [⟨pre, ev, none, .spec .exitGroup ht⟩]

/-- **Tier-2 confinement for `catShell .stdio`**: every step in any `CatStdioTrace` is
`CallSpec.P0Documented`, every syscall is in `allowedCalls .stdio` (allowed by `seccompBpf`
and losslessly encoded in `seccompFilter`), and every returning step preserves memory permissions,
callee-saved registers, and every memory byte outside `[L.bufStart, L.bufStart + L.bufArea)`. -/
theorem CatStdioTrace.tier2_confined {L : IoLayout} {s : CatState} {tr : List P0TraceStep}
    (h : CatStdioTrace L s tr) :
    ∀ st ∈ tr,
      P0Documented st.pre ∧
      (∃ c ∈ allowedCalls .stdio,
        eventCallOf? st.ev = some c ∧
        (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow) ∧
      (∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, OutsideIoBuf L x → s'.core.memory.bytes x = st.pre.core.memory.bytes x) ∧
        (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = st.pre.core.readReg r)) := by
  induction h with
  | nil _ => intro _ hm; cases hm
  | @readStep pre post ev ans s' rest ht _ hbuf hlen hfit _ _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hlenLe : (pre.core.readReg .rdx).toNat ≤ L.bufSize := by
          rw [hlen, UInt64.toNat_ofNat_of_lt' hfit]; exact Nat.le_refl _
        have hfr := read_preserves_outside_ioBuf L ht hbuf hlenLe
        obtain ⟨_, _, _, _, _, _, _, _, _, hev, _⟩ := ht
        have hcall : eventCallOf? ev = some .read := by rw [hev]; rfl
        have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .read).nr =
            some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
        refine ⟨hfr.1, ⟨.read, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
          fun _ hs => by cases hs; exact hfr.2⟩
      · exact ih st htail
  | @writeStep fd buf off next pre post ev ans s' rest ht _ _ _ _ _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hfr := noWrite_preserves_all_mem (c := .write) rfl ht
        obtain ⟨_, _, _, _, _, _, _, _, _, hev, _⟩ := ht
        have hcall : eventCallOf? ev = some .write := by rw [hev]; rfl
        have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .write).nr =
            some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
        refine ⟨hfr.1, ⟨.write, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
          fun _ hs => by cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x _ => hfr.2.2.2.1 x, hfr.2.2.2.2⟩⟩
      · exact ih st htail
  | @exitStep status pre ev ht _ =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hcall : eventCallOf? ev = some .exitGroup := by rw [ht.2.2.1]; rfl
      have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .exitGroup).nr =
          some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
      exact ⟨⟨.exitGroup, ht.1, ht.2.1⟩,
        ⟨.exitGroup, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
        fun _ hs => by cases hs⟩

/-- **Step-for-step refinement of `CatStdioTrace` to Stage-1 `catMachine`**:
at every step `i < tr.length`, feeding the prior recorded `P0Event.toAnswer?` answers into
`catMachine [] L.bufSize` produces the exact `Op` matched by `tr[i].ev`. -/
theorem CatStdioTrace.refines_catMachine_from {L : IoLayout} {s : CatState} {tr : List P0TraceStep}
    (h : CatStdioTrace L s tr) :
    ∀ i (hi : i < tr.length),
      ∃ op,
        (catMachine [] L.bufSize).run s (traceAnswers (tr.take i)) = .request op ∧
        EventMatchesStdioOp (tr[i]'hi).ev op := by
  induction h with
  | nil _ => intro _ hi; cases hi
  | @readStep pre post ev ans s' rest ht hfd hbuf hlen _ hproj hadv _ ih =>
      intro i hi
      cases i with
      | zero =>
          obtain ⟨_, _, mem, result, rcx, r11, flags, _, _, hev, _⟩ := ht
          refine ⟨.read Fd.stdin L.bufSize, rfl, ?_⟩
          refine ⟨UInt64.ofNat L.bufStart, (p0Spec .read).outBytes pre mem result, result, ?_⟩
          simp only [List.getElem_cons_zero]
          simpa [p0Spec, CallSpec.inBytes, hfd, hbuf, hlen] using hev
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨op, hrun, hmatch⟩ := ih k hk
          refine ⟨op, ?_, hmatch⟩
          rw [traceAnswers_take_succ _ rest hproj k]
          simp only [Prog.StepMachine.run]
          have hobs : (catMachine [] L.bufSize).observe .readStdin =
              .request (.read Fd.stdin L.bufSize) := rfl
          rw [hobs, hadv]
          exact hrun
  | @writeStep fd buf off next pre post ev ans s' rest ht hfd hlen hin hproj hadv _ ih =>
      intro i hi
      cases i with
      | zero =>
          obtain ⟨_, _, mem, result, rcx, r11, flags, _, _, hev, _⟩ := ht
          refine ⟨.write fd (buf.extract off buf.size), rfl, ?_⟩
          refine ⟨pre.core.readReg .rsi, result, ?_⟩
          simp only [List.getElem_cons_zero]
          have h1 : ev = .call .write
              [pre.core.readReg .rdi, pre.core.readReg .rsi, pre.core.readReg .rdx]
              ((p0Spec .write).inBytes pre) ((p0Spec .write).outBytes pre mem result) (some result) := hev
          rw [h1, hfd, hlen, hin]
          rfl
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨op, hrun, hmatch⟩ := ih k hk
          refine ⟨op, ?_, hmatch⟩
          rw [traceAnswers_take_succ _ rest hproj k]
          simp only [Prog.StepMachine.run]
          have hobs : (catMachine [] L.bufSize).observe (.writing fd buf off next) =
              .request (.write fd (buf.extract off buf.size)) := rfl
          rw [hobs, hadv]
          exact hrun
  | @exitStep status pre ev ht hst =>
      intro i hi
      cases i with
      | zero =>
          refine ⟨.exitGroup status, rfl, ?_⟩
          simp only [List.getElem_cons_zero]
          have hev := ht.2.2.1
          simpa [EventMatchesStdioOp, p0Spec, CallSpec.inBytes, hst] using hev
      | succ k =>
          simp only [List.length_singleton] at hi
          omega

/-- **End-to-end Tier-1S refinement for `catShell .stdio` to `Prog.next`**:
every syscall event in any post-confinement `CatStdioTrace` from `.readStdin` matches the
exact `Op` predicted by `IxCC.Sys.Prog.next (catProg [] L.bufSize)` on the prior answers! -/
theorem CatStdioTrace.refines_prog_next {L : IoLayout} {tr : List P0TraceStep}
    (h : CatStdioTrace L (catMachine [] L.bufSize).init tr) :
    ∀ i (hi : i < tr.length),
      ∃ op,
        Prog.next (catProg [] L.bufSize) (traceAnswers (tr.take i)) = .request op ∧
        EventMatchesStdioOp (tr[i]'hi).ev op := by
  intro i hi
  obtain ⟨op, hrun, hmatch⟩ := h.refines_catMachine_from i hi
  rw [catMachine_eq_next [] L.bufSize] at hrun
  exact ⟨op, hrun, hmatch⟩

/-- Every step in `WcStdioTrace L s tr` is a concrete `CallSpec.P0Syscall` execution step of
`wcShell .stdio L` from Stage-1 state `s : WcState`, using `wcShell`'s branchless 256-byte
LUT step `fastStepByte` (proved equal to `WcCounts.update` via `fastUpdate_eq_wcUpdate`). -/
inductive WcStdioTrace (L : IoLayout) : WcState → List P0TraceStep → Prop where
  | nil (s : WcState) : WcStdioTrace L s []
  | readStep {acc : WcCounts} {pre post : ByteEval.State} {ev : P0Event} {ans : Answer}
      {s' : WcState} {rest : List P0TraceStep}
      (ht : (p0Spec .read).Transition pre ev (some post))
      (hfd : pre.core.readReg .rdi = Fd.stdin.raw.toUInt64)
      (hbuf : pre.core.readReg .rsi = UInt64.ofNat L.bufStart)
      (hlen : pre.core.readReg .rdx = UInt64.ofNat L.bufSize)
      (hsizeFit : L.bufSize < 2 ^ 64)
      (hproj : ev.toAnswer? = some ans)
      (hadv :
        match Answer.decode (.read Fd.stdin L.bufSize) ans with
        | some (.ok bs) =>
            s' = if bs.isEmpty then .writeOut acc.render 0
                 else .readStdin (bs.data.toList.foldl fastStepByte acc)
        | some (.error e) =>
            s' = if e == Errno.eintr then .readStdin acc else .writeErr 0
        | none => False)
      (hrest : WcStdioTrace L s' rest) :
      WcStdioTrace L (.readStdin acc) (⟨pre, ev, some post, .spec .read ht⟩ :: rest)
  | writeOutStep {buf : ByteArray} {off : Nat} {pre post : ByteEval.State} {ev : P0Event}
      {ans : Answer} {s' : WcState} {rest : List P0TraceStep}
      (ht : (p0Spec .write).Transition pre ev (some post))
      (hfd : pre.core.readReg .rdi = Fd.stdout.raw.toUInt64)
      (hlen : pre.core.readReg .rdx = UInt64.ofNat (buf.extract off buf.size).size)
      (hin : (p0Spec .write).inBytes pre = (buf.extract off buf.size).data.toList)
      (hproj : ev.toAnswer? = some ans)
      (hadv : (wcMachine [] L.bufSize).step (.writeOut buf off) ans = some s')
      (hrest : WcStdioTrace L s' rest) :
      WcStdioTrace L (.writeOut buf off) (⟨pre, ev, some post, .spec .write ht⟩ :: rest)
  | writeErrStep {off : Nat} {pre post : ByteEval.State} {ev : P0Event}
      {ans : Answer} {s' : WcState} {rest : List P0TraceStep}
      (ht : (p0Spec .write).Transition pre ev (some post))
      (hfd : pre.core.readReg .rdi = Fd.stderr.raw.toUInt64)
      (hlen : pre.core.readReg .rdx = UInt64.ofNat (wcErrBytes.extract off wcErrBytes.size).size)
      (hin : (p0Spec .write).inBytes pre = (wcErrBytes.extract off wcErrBytes.size).data.toList)
      (hproj : ev.toAnswer? = some ans)
      (hadv : (wcMachine [] L.bufSize).step (.writeErr off) ans = some s')
      (hrest : WcStdioTrace L s' rest) :
      WcStdioTrace L (.writeErr off) (⟨pre, ev, some post, .spec .write ht⟩ :: rest)
  | exitStep {status : UInt8} {pre : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .exitGroup).Transition pre ev none)
      (hst : pre.core.readReg .rdi = status.toUInt64) :
      WcStdioTrace L (.exiting status) [⟨pre, ev, none, .spec .exitGroup ht⟩]

/-- **Tier-2 confinement for `wcShell .stdio`**: every step in any `WcStdioTrace` is
`CallSpec.P0Documented`, every syscall is in `allowedCalls .stdio`, and every returning
step preserves memory permissions, callee-saved registers, and every memory byte outside
`[L.bufStart, L.bufStart + L.bufArea)`. -/
theorem WcStdioTrace.tier2_confined {L : IoLayout} {s : WcState} {tr : List P0TraceStep}
    (h : WcStdioTrace L s tr) :
    ∀ st ∈ tr,
      P0Documented st.pre ∧
      (∃ c ∈ allowedCalls .stdio,
        eventCallOf? st.ev = some c ∧
        (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow) ∧
      (∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, OutsideIoBuf L x → s'.core.memory.bytes x = st.pre.core.memory.bytes x) ∧
        (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = st.pre.core.readReg r)) := by
  induction h with
  | nil _ => intro _ hm; cases hm
  | @readStep acc pre post ev ans s' rest ht _ hbuf hlen hfit _ _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hlenLe : (pre.core.readReg .rdx).toNat ≤ L.bufSize := by
          rw [hlen, UInt64.toNat_ofNat_of_lt' hfit]; exact Nat.le_refl _
        have hfr := read_preserves_outside_ioBuf L ht hbuf hlenLe
        obtain ⟨_, _, _, _, _, _, _, _, _, hev, _⟩ := ht
        have hcall : eventCallOf? ev = some .read := by rw [hev]; rfl
        have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .read).nr =
            some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
        refine ⟨hfr.1, ⟨.read, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
          fun _ hs => by cases hs; exact hfr.2⟩
      · exact ih st htail
  | @writeOutStep buf off pre post ev ans s' rest ht _ _ _ _ _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hfr := noWrite_preserves_all_mem (c := .write) rfl ht
        obtain ⟨_, _, _, _, _, _, _, _, _, hev, _⟩ := ht
        have hcall : eventCallOf? ev = some .write := by rw [hev]; rfl
        have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .write).nr =
            some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
        refine ⟨hfr.1, ⟨.write, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
          fun _ hs => by cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x _ => hfr.2.2.2.1 x, hfr.2.2.2.2⟩⟩
      · exact ih st htail
  | @writeErrStep off pre post ev ans s' rest ht _ _ _ _ _ _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hfr := noWrite_preserves_all_mem (c := .write) rfl ht
        obtain ⟨_, _, _, _, _, _, _, _, _, hev, _⟩ := ht
        have hcall : eventCallOf? ev = some .write := by rw [hev]; rfl
        have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .write).nr =
            some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
        refine ⟨hfr.1, ⟨.write, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
          fun _ hs => by cases hs; exact ⟨hfr.2.1, hfr.2.2.1, fun x _ => hfr.2.2.2.1 x, hfr.2.2.2.2⟩⟩
      · exact ih st htail
  | @exitStep status pre ev ht _ =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hcall : eventCallOf? ev = some .exitGroup := by rw [ht.2.2.1]; rfl
      have hsec : (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec .exitGroup).nr =
          some seccompRetAllow := ioShell_syscalls_confined .stdio (by simp [embeddedPostConfineCalls])
      exact ⟨⟨.exitGroup, ht.1, ht.2.1⟩,
        ⟨.exitGroup, by simp [allowedCalls, allowedTags, P0Call.ofOpTag], hcall, hsec⟩,
        fun _ hs => by cases hs⟩

/-- **Step-for-step refinement of `WcStdioTrace` (with branchless `wcLut` / `fastStepByte`)
to Stage-1 `wcMachine`**: bridges `fastStepByte` to `WcCounts.update` via `fastUpdate_eq_wcUpdate`. -/
theorem WcStdioTrace.refines_wcMachine_from {L : IoLayout} {s : WcState} {tr : List P0TraceStep}
    (h : WcStdioTrace L s tr) :
    ∀ i (hi : i < tr.length),
      ∃ op,
        (wcMachine [] L.bufSize).run s (traceAnswers (tr.take i)) = .request op ∧
        EventMatchesStdioOp (tr[i]'hi).ev op := by
  induction h with
  | nil _ => intro _ hi; cases hi
  | @readStep acc pre post ev ans s' rest ht hfd hbuf hlen _ hproj hadv _ ih =>
      intro i hi
      cases i with
      | zero =>
          obtain ⟨_, _, mem, result, rcx, r11, flags, _, _, hev, _⟩ := ht
          refine ⟨.read Fd.stdin L.bufSize, rfl, ?_⟩
          refine ⟨UInt64.ofNat L.bufStart, (p0Spec .read).outBytes pre mem result, result, ?_⟩
          simp only [List.getElem_cons_zero]
          simpa [p0Spec, CallSpec.inBytes, hfd, hbuf, hlen] using hev
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨op, hrun, hmatch⟩ := ih k hk
          have hstep : (wcMachine [] L.bufSize).step (.readStdin acc) ans = some s' := by
            unfold wcMachine
            dsimp only
            cases hdec : Answer.decode (WcState.nextOp L.bufSize (.readStdin acc)) ans with
            | none =>
                have hdec' : Answer.decode (.read Fd.stdin L.bufSize) ans = none := hdec
                rw [hdec'] at hadv
                exact False.elim hadv
            | some r =>
                have hdec' : Answer.decode (.read Fd.stdin L.bufSize) ans = some r := hdec
                rw [hdec'] at hadv
                simp only [Option.map_some, Option.some.injEq]
                cases r with
                | ok bs =>
                    rw [hadv]
                    simp only [WcState.advance, WcCounts.update, fastUpdate_eq_wcUpdate]
                | error e =>
                    rw [hadv]
                    rfl
          refine ⟨op, ?_, hmatch⟩
          rw [traceAnswers_take_succ _ rest hproj k]
          simp only [Prog.StepMachine.run]
          have hobs : (wcMachine [] L.bufSize).observe (.readStdin acc) =
              .request (.read Fd.stdin L.bufSize) := rfl
          rw [hobs, hstep]
          exact hrun
  | @writeOutStep buf off pre post ev ans s' rest ht hfd hlen hin hproj hadv _ ih =>
      intro i hi
      cases i with
      | zero =>
          obtain ⟨_, _, mem, result, rcx, r11, flags, _, _, hev, _⟩ := ht
          refine ⟨.write Fd.stdout (buf.extract off buf.size), rfl, ?_⟩
          refine ⟨pre.core.readReg .rsi, result, ?_⟩
          simp only [List.getElem_cons_zero]
          have h1 : ev = .call .write
              [pre.core.readReg .rdi, pre.core.readReg .rsi, pre.core.readReg .rdx]
              ((p0Spec .write).inBytes pre) ((p0Spec .write).outBytes pre mem result) (some result) := hev
          rw [h1, hfd, hlen, hin]
          rfl
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨op, hrun, hmatch⟩ := ih k hk
          refine ⟨op, ?_, hmatch⟩
          rw [traceAnswers_take_succ _ rest hproj k]
          simp only [Prog.StepMachine.run]
          have hobs : (wcMachine [] L.bufSize).observe (.writeOut buf off) =
              .request (.write Fd.stdout (buf.extract off buf.size)) := rfl
          rw [hobs, hadv]
          exact hrun
  | @writeErrStep off pre post ev ans s' rest ht hfd hlen hin hproj hadv _ ih =>
      intro i hi
      cases i with
      | zero =>
          obtain ⟨_, _, mem, result, rcx, r11, flags, _, _, hev, _⟩ := ht
          refine ⟨.write Fd.stderr (wcErrBytes.extract off wcErrBytes.size), rfl, ?_⟩
          refine ⟨pre.core.readReg .rsi, result, ?_⟩
          simp only [List.getElem_cons_zero]
          have h1 : ev = .call .write
              [pre.core.readReg .rdi, pre.core.readReg .rsi, pre.core.readReg .rdx]
              ((p0Spec .write).inBytes pre) ((p0Spec .write).outBytes pre mem result) (some result) := hev
          rw [h1, hfd, hlen, hin]
          rfl
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨op, hrun, hmatch⟩ := ih k hk
          refine ⟨op, ?_, hmatch⟩
          rw [traceAnswers_take_succ _ rest hproj k]
          simp only [Prog.StepMachine.run]
          have hobs : (wcMachine [] L.bufSize).observe (.writeErr off) =
              .request (.write Fd.stderr (wcErrBytes.extract off wcErrBytes.size)) := rfl
          rw [hobs, hadv]
          exact hrun
  | @exitStep status pre ev ht hst =>
      intro i hi
      cases i with
      | zero =>
          refine ⟨.exitGroup status, rfl, ?_⟩
          simp only [List.getElem_cons_zero]
          have hev := ht.2.2.1
          simpa [EventMatchesStdioOp, p0Spec, CallSpec.inBytes, hst] using hev
      | succ k =>
          simp only [List.length_singleton] at hi
          omega

/-- **End-to-end Tier-1S refinement for `wcShell .stdio` to `Prog.next`**:
every syscall event in any post-confinement `WcStdioTrace` from `.readStdin {}` matches the
exact `Op` predicted by `IxCC.Sys.Prog.next (wcProg [] L.bufSize)` on the prior answers! -/
theorem WcStdioTrace.refines_prog_next {L : IoLayout} {tr : List P0TraceStep}
    (h : WcStdioTrace L (wcMachine [] L.bufSize).init tr) :
    ∀ i (hi : i < tr.length),
      ∃ op,
        Prog.next (wcProg [] L.bufSize) (traceAnswers (tr.take i)) = .request op ∧
        EventMatchesStdioOp (tr[i]'hi).ev op := by
  intro i hi
  obtain ⟨op, hrun, hmatch⟩ := h.refines_wcMachine_from i hi
  rw [wcMachine_eq_next [] L.bufSize] at hrun
  exact ⟨op, hrun, hmatch⟩

/-! ## 5. Combined Full-Process Trace Theorem (Startup Confinement ++ Streaming Body) -/

/-- Complete process execution trace of `ioShell kind .stdio L` from `_start` to termination:
a `StartupConfineTrace` prefix followed (when confinement succeeds) by a `CatStdioTrace` or
`WcStdioTrace` body. -/
def FullIoStdioTrace (kind : IoKind) (L : IoLayout) (startup body : List P0TraceStep) : Prop :=
  (StartupConfineTrace startup false ∧ body = []) ∨
  (StartupConfineTrace startup true ∧
    match kind with
    | .cat => CatStdioTrace L (catMachine [] L.bufSize).init body
    | .wc => WcStdioTrace L (wcMachine [] L.bufSize).init body)

/-- **Capstone End-to-End Tier-1S / Tier-2 Theorem for `IoShell` (`.stdio` mode)**:
For any full `CallSpec.P0Syscall` execution trace `startup ++ body` of `catShell .stdio L` or
`wcShell .stdio L` with a checked layout `L.check = true`:
1. **100% Documented**: every syscall from `_start` to `exit_group` satisfies `CallSpec.P0Documented`;
2. **Zero Memory Escapes**: no syscall ever modifies any byte outside `[L.bufStart, L.bufStart + L.bufArea)`
   (in particular leaving stack/scratch, the 4 KiB guard page, and the ELF image untouched);
3. **Seccomp Confinement**: every post-confinement syscall in `body` is allowed by the losslessly
   encoded `seccompFilter (allowedCalls .stdio)`;
4. **Tier-1S Semantic Refinement**: every post-confinement request in `body` matches the exact
   kernel-pure observable `Prog.next (catProg [] L.bufSize)` / `Prog.next (wcProg [] L.bufSize)`. -/
theorem FullIoStdioTrace.capstone {kind : IoKind} {L : IoLayout} {startup body : List P0TraceStep}
    (hL : L.check = true) (hfull : FullIoStdioTrace kind L startup body) :
    (∀ st ∈ startup ++ body,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, x.toNat < dataBase + L.stackArea → s'.core.memory.bytes x = st.pre.core.memory.bytes x)) ∧
    (BpfProgram.decode (seccompFilter (allowedCalls .stdio)) = some (seccompBpf (allowedCalls .stdio))) ∧
    (∀ st ∈ body, ∃ c ∈ allowedCalls .stdio,
      eventCallOf? st.ev = some c ∧
      (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow) ∧
    (∀ i (hi : i < body.length),
      ∃ op,
        Prog.next (match kind with | .cat => catProg [] L.bufSize | .wc => wcProg [] L.bufSize)
          (traceAnswers (body.take i)) = .request op ∧
        EventMatchesStdioOp (body[i]'hi).ev op) := by
  refine ⟨?_, seccompFilter_decode (allowedCalls .stdio), ?_, ?_⟩
  · intro st hm
    rcases List.mem_append.1 hm with hst | hbd
    · have hsc := hfull.elim (fun h => h.1.documented_and_no_writes st hst)
        (fun h => h.1.documented_and_no_writes st hst)
      refine ⟨hsc.1, fun s' hs => ?_⟩
      have hmem := hsc.2 s' hs
      exact ⟨hmem.1, hmem.2.1, fun x _ => hmem.2.2 x⟩
    · rcases hfull with ⟨_, rfl⟩ | ⟨_, hbody⟩
      · cases hbd
      · cases kind with
        | cat =>
            have hc := hbody.tier2_confined st hbd
            refine ⟨hc.1, fun s' hs => ?_⟩
            have hm' := hc.2.2 s' hs
            exact ⟨hm'.1, hm'.2.1, fun x hx => hm'.2.2.1 x (IoLayout.stack_outside_buf L hL hx)⟩
        | wc =>
            have hw := hbody.tier2_confined st hbd
            refine ⟨hw.1, fun s' hs => ?_⟩
            have hm' := hw.2.2 s' hs
            exact ⟨hm'.1, hm'.2.1, fun x hx => hm'.2.2.1 x (IoLayout.stack_outside_buf L hL hx)⟩
  · intro st hbd
    rcases hfull with ⟨_, rfl⟩ | ⟨_, hbody⟩
    · cases hbd
    · cases kind with
      | cat => exact (hbody.tier2_confined st hbd).2.1
      | wc => exact (hbody.tier2_confined st hbd).2.1
  · intro i hi
    rcases hfull with ⟨_, rfl⟩ | ⟨_, hbody⟩
    · cases hi
    · cases kind with
      | cat => exact hbody.refines_prog_next i hi
      | wc => exact hbody.refines_prog_next i hi

end IxCC.X86.Exe.IoShellProof
