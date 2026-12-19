import IxCC.X86.Exe.IoShell

/-!
# Tier-1S / Tier-2 I/O Confinement, `wcByteLoop` Machine-Code Simulation & Trace Refinement (`IxCC.X86.Exe.IoShellProof`)

Connects the certified standalone `catShell` and `wcShell` x86-64 ELF emitters
(`IxCC.X86.Exe.IoShell`) to `X86.ByteEval`, the single-source-of-truth `CallSpec.P0Syscall`
relation, lossless `seccompFilter` confinement, `IoLayout` memory isolation, and the
kernel-pure `IxCC.Sys.Prog.next` / Stage-1 universe-0 `catMachine` & `wcMachine` specifications.

### Explicit Verification Boundary
- **Emitted Shell AST & Real x86-64 Machine-Code Level (zero abstract trace assumptions):**
  1. **Static AST Syscall-Block Confinement** (`ioShell_syscall_blocks_confined`):
     Inspects `(ioShell kind mode L dataAddr).blocks` directly and proves every block containing
     `.syscall` is literally `(p0Spec c).emitBlock` for some `c ∈ embeddedAllCalls mode` (zero
     stray syscalls; zero `openat`/`close` in `.stdio` mode).
  2. **Real x86-64 `ByteEval` Simulation of `wcShell.blocks[13]` (`wcByteLoop`)**
     (`wcByteLoop_byteEval_step`, `wcByteLoop_byteEval_matches_wcUpdate`):
     Decodes and executes the actual 41 encoded x86-64 machine-code bytes of
     `(wcShell mode L dataAddr).blocks[13].instructions` through `ByteEval.run`
     (`Decode.decodeAt` → `ByteEval.execute` → `Op.exec`) and proves exact register-level
     equivalence with `WcCounts.stepByte` / `fastStepByte` and `WcCounts.update`, with
     zero memory writes and exact pointer/RIP advancement.
- **Abstract `CallSpec.P0Syscall` Trace Level (pending full ELF-byte `ByteEval` control-flow
  simulation across all `catShell`/`wcShell` blocks in E3):**
  3. **Memory Footprint Isolation** (`IoLayout.stack_outside_buf`, `read_preserves_outside_ioBuf`,
     `noWrite_preserves_all_mem`): Every returning `P0Syscall` step preserves memory permissions,
     callee-saved registers, and every memory byte outside `[L.bufStart, L.bufStart + L.bufArea)`.
  4. **Strict Startup Confinement Trace** (`StartupConfineTrace`,
     `StartupConfineTrace.confined_exact_order`, `StartupConfineTrace.documented_and_no_writes`):
     Enforces the exact linear sequence `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` →
     `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` → `seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)`
     (or fail-closed exit on error) with `P0Documented` and zero user-memory writes.
  5. **Tier-1S / Tier-2 Trace Refinement** (`CatStdioTrace`, `WcStdioTrace`,
     `FullIoStdioTrace.capstone`): Proves for any `CallSpec.P0Syscall` execution trace obeying
     the `.stdio` transition model that every step is `P0Documented`, zero bytes outside
     `[L.bufStart, L.bufStart + L.bufArea)` are modified, confined startup executes strictly
     `[rt_sigaction, prctl, seccomp]`, every post-confinement syscall is allowed by the
     losslessly encoded `seccompFilter (allowedCalls .stdio)`, and the recorded
     `P0Event.toAnswer?` prefix matches `Prog.next (catProg [] L.bufSize)` /
     `Prog.next (wcProg [] L.bufSize)` step-for-step.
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

/-! ## 1b. Real x86-64 `ByteEval` Machine-Code Simulation of `wcShell.blocks[13]` (`wcByteLoop`) -/

/-- The exact encoded x86-64 machine-code bytes of `wcShell`'s branchless inner byte-counting loop
body (`(wcShell mode L dataAddr).blocks[13].instructions`, 11 instructions = 41 bytes). -/
def wcByteLoopBodyBytes (mode : IoMode) (L : IoLayout) (dataAddr : Nat) : ByteArray :=
  ((((wcShell mode L dataAddr).blocks[13]'(by cases mode <;> simp [wcShell])).instructions).foldl
    (fun (c : Shell.Chunk) i => c.append (Shell.encodeInstr i))
    ({ bytes := .empty, fixups := #[] } : Shell.Chunk)).bytes

private def wcLoopRaw : ByteArray :=
  ⟨#[0x41, 0x0f, 0xb6, 0x04, 0x24,
     0x41, 0x0f, 0xb6, 0x0c, 0x00,
     0x48, 0x89, 0xca,
     0x48, 0xc1, 0xea, 0x01,
     0x48, 0x01, 0xd3,
     0x48, 0x83, 0xe1, 0x01,
     0x49, 0x83, 0xf7, 0x01,
     0x49, 0x21, 0xcf,
     0x4c, 0x01, 0xfd,
     0x49, 0x89, 0xcf,
     0x49, 0x83, 0xc4, 0x01]⟩

private theorem wcByteLoopBodyBytes_eq (mode : IoMode) (L : IoLayout) (dataAddr : Nat) :
    wcByteLoopBodyBytes mode L dataAddr = wcLoopRaw := by
  have h1 : ∀ (x : Array Shell.Instr),
      x = ((wcShell .stdio {} fileBase).blocks[13]'(by simp [wcShell])).instructions →
      (x.foldl (fun (c : Shell.Chunk) i => c.append (Shell.encodeInstr i))
        ({ bytes := .empty, fixups := #[] } : Shell.Chunk)).bytes = wcLoopRaw := by
    rintro _ rfl
    decide +kernel
  cases mode with
  | stdio => exact h1 _ (by simp [wcShell])
  | files => exact h1 _ (by simp [wcShell])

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

private theorem wcDec0 : Decode.decodeAt wcLoopRaw 0 = some {
  length := 5
  operation := .op { mn := .movzx, w := .w32, form := .RM, src := .w8 }
    [.reg .rax, .mem { base := some .r12, index := none, scale := .one, displacement := 0 }] } := by decide +kernel
private theorem wcDec1 : Decode.decodeAt wcLoopRaw 5 = some {
  length := 5
  operation := .op { mn := .movzx, w := .w32, form := .RM, src := .w8 }
    [.reg .rcx, .mem { base := some .r8, index := some .rax, scale := .one, displacement := 0 }] } := by decide +kernel
private theorem wcDec2 : Decode.decodeAt wcLoopRaw 10 = some {
  length := 3
  operation := .op { mn := .mov, w := .w64, form := .MR, src := .w64 } [.reg .rdx, .reg .rcx] } := by decide +kernel
private theorem wcDec3 : Decode.decodeAt wcLoopRaw 13 = some {
  length := 4
  operation := .op { mn := .shr, w := .w64, form := .MI, src := .w64 } [.reg .rdx, .imm 1] } := by decide +kernel
private theorem wcDec4 : Decode.decodeAt wcLoopRaw 17 = some {
  length := 3
  operation := .op { mn := .add, w := .w64, form := .MR, src := .w64 } [.reg .rbx, .reg .rdx] } := by decide +kernel
private theorem wcDec5 : Decode.decodeAt wcLoopRaw 20 = some {
  length := 4
  operation := .op { mn := .and, w := .w64, form := .MI8, src := .w64 } [.reg .rcx, .imm 1] } := by decide +kernel
private theorem wcDec6 : Decode.decodeAt wcLoopRaw 24 = some {
  length := 4
  operation := .op { mn := .xor, w := .w64, form := .MI8, src := .w64 } [.reg .r15, .imm 1] } := by decide +kernel
private theorem wcDec7 : Decode.decodeAt wcLoopRaw 28 = some {
  length := 3
  operation := .op { mn := .and, w := .w64, form := .MR, src := .w64 } [.reg .r15, .reg .rcx] } := by decide +kernel
private theorem wcDec8 : Decode.decodeAt wcLoopRaw 31 = some {
  length := 3
  operation := .op { mn := .add, w := .w64, form := .MR, src := .w64 } [.reg .rbp, .reg .r15] } := by decide +kernel
private theorem wcDec9 : Decode.decodeAt wcLoopRaw 34 = some {
  length := 3
  operation := .op { mn := .mov, w := .w64, form := .MR, src := .w64 } [.reg .r15, .reg .rcx] } := by decide +kernel
private theorem wcDec10 : Decode.decodeAt wcLoopRaw 37 = some {
  length := 4
  operation := .op { mn := .add, w := .w64, form := .MI8, src := .w64 } [.reg .r12, .imm 1] } := by decide +kernel

private theorem read8_ok (m : Memory) (a : Word) (hr : m.readable a = true) :
    m.read? .w8 a = .ok (m.bytes a).toUInt64 := by
  simp only [Memory.read?, Memory.rangeAllowed, Memory.read, Memory.readLittle, Width.bytes]
  have h0 : a + UInt64.ofNat 0 = a := UInt64.add_zero a
  rw [h0, hr]
  simp

private theorem u8_trunc_w32 (b : UInt8) :
    Width.w32.truncate (Width.w8.truncate b.toUInt64) = b.toUInt64 := by
  have hall : ∀ n : Fin 256,
      Width.w32.truncate (Width.w8.truncate (UInt8.ofNat n.val).toUInt64) =
        (UInt8.ofNat n.val).toUInt64 := by
    decide +kernel
  simpa [UInt8.ofNat_toNat] using hall ⟨b.toNat, b.toBitVec.isLt⟩

private theorem movzx_w32_w8_mem_exec (dst : GPR) (addr : MemAddr) (core : Core)
    (flags : ByteEval.Flags) (hr : core.memory.readable (addr.eval core) = true) :
    ∃ fl', ({ mn := .movzx, w := .w32, form := .RM, src := .w8 } : Op).exec
        [.reg dst, .mem addr] core flags =
      .ok (core.setReg dst (core.memory.bytes (addr.eval core)).toUInt64, fl') := by
  simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.movzxDesc, Table.regSlot, Table.rmSlot,
    Table.zeroExtendSem, readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits,
    writeImplicits, read8_ok _ _ hr, bind, Except.bind, Except.mapError, pure, Except.pure,
    List.headD, List.filterMap, List.append_nil, u8_trunc_w32]
  exact ⟨_, rfl⟩

private theorem readReg_setReg_eq (c : Core) (r : GPR) (v : Word) :
    (c.setReg r v).readReg r = v := by
  simp [Core.readReg, Core.setReg, Registers.set]

private theorem readReg_setReg_ne (c : Core) {r₁ r₂ : GPR} (h : r₁ ≠ r₂) (v : Word) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by
  simp [Core.readReg, Core.setReg, Registers.set, Ne.symm h]

private theorem wcLutBit_lines (b : UInt8) :
    (wcLutByte b).toUInt64 >>> 1 = UInt64.ofNat (if b == 0x0a then 1 else 0) := by
  have hall : ∀ n : Fin 256,
      (wcLutByte (UInt8.ofNat n.val)).toUInt64 >>> 1 =
        UInt64.ofNat (if UInt8.ofNat n.val == 0x0a then 1 else 0) := by decide +kernel
  simpa [UInt8.ofNat_toNat] using hall ⟨b.toNat, b.toBitVec.isLt⟩

private theorem wcLutBit_nonSpace (b : UInt8) :
    (wcLutByte b).toUInt64 &&& 1 = UInt64.ofNat (if !isAsciiSpace b then 1 else 0) := by
  have hall : ∀ n : Fin 256,
      (wcLutByte (UInt8.ofNat n.val)).toUInt64 &&& 1 =
        UInt64.ofNat (if !isAsciiSpace (UInt8.ofNat n.val) then 1 else 0) := by decide +kernel
  simpa [UInt8.ofNat_toNat] using hall ⟨b.toNat, b.toBitVec.isLt⟩

private theorem wcLutBit_wordInc (b : UInt8) (inWord : Bool) :
    (((if inWord then (1 : Word) else 0) ^^^ 1) &&& ((wcLutByte b).toUInt64 &&& 1)) =
      UInt64.ofNat (if !inWord && !isAsciiSpace b then 1 else 0) := by
  have hall : ∀ (inW : Bool) (n : Fin 256),
      (((if inW then (1 : Word) else 0) ^^^ 1) &&& ((wcLutByte (UInt8.ofNat n.val)).toUInt64 &&& 1)) =
        UInt64.ofNat (if !inW && !isAsciiSpace (UInt8.ofNat n.val) then 1 else 0) := by decide +kernel
  simpa [UInt8.ofNat_toNat] using hall inWord ⟨b.toNat, b.toBitVec.isLt⟩

/-- **Real x86-64 `ByteEval` single-byte simulation of `(wcShell mode L dataAddr).blocks[13]`**:
decoding and executing all 11 encoded x86-64 instructions of `wcByteLoop` (41 bytes) from
`st.rip = textBase` on byte `b := st.core.memory.bytes (st.core.readReg .r12)` with `wcLut`
readable at `r8` updates `(rbx, rbp, r15)` to match `fastStepByte c b` (`= WcCounts.stepByte c b`),
advances `r12` by 1 and `rip` by 41, preserves memory identically, and preserves `r8`/`r13`/`r14`. -/
theorem wcByteLoop_byteEval_step (mode : IoMode) (L : IoLayout) (dataAddr : Nat)
    (textBase : Word) (st : ByteEval.State) (c : WcCounts)
    (hrip : st.rip = textBase)
    (hlines : st.core.readReg .rbx = UInt64.ofNat c.lines)
    (hwords : st.core.readReg .rbp = UInt64.ofNat c.words)
    (hinWord : st.core.readReg .r15 = if c.inWord then 1 else 0)
    (hreadByte : st.core.memory.readable (st.core.readReg .r12) = true)
    (hreadLut : st.core.memory.readable
      (st.core.readReg .r8 + (st.core.memory.bytes (st.core.readReg .r12)).toUInt64) = true)
    (hlutVal : st.core.memory.bytes
      (st.core.readReg .r8 + (st.core.memory.bytes (st.core.readReg .r12)).toUInt64) =
      wcLutByte (st.core.memory.bytes (st.core.readReg .r12))) :
    ∃ st',
      ByteEval.run (wcByteLoopBodyBytes mode L dataAddr) textBase 11 st = .ok st' ∧
      let b := st.core.memory.bytes (st.core.readReg .r12)
      let c' := fastStepByte c b
      st'.rip = textBase + UInt64.ofNat (wcByteLoopBodyBytes mode L dataAddr).size ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rbx = UInt64.ofNat c'.lines ∧
      st'.core.readReg .rbp = UInt64.ofNat c'.words ∧
      st'.core.readReg .r15 = (if c'.inWord then 1 else 0) ∧
      st'.core.readReg .r12 = st.core.readReg .r12 + 1 ∧
      st'.core.readReg .r8 = st.core.readReg .r8 ∧
      st'.core.readReg .r13 = st.core.readReg .r13 ∧
      st'.core.readReg .r14 = st.core.readReg .r14 := by
  rw [wcByteLoopBodyBytes_eq]
  let b := st.core.memory.bytes (st.core.readReg .r12)
  let lut := wcLutByte b
  have hrip0 : st.rip = textBase + UInt64.ofNat 0 := by rw [hrip]; exact (UInt64.add_zero textBase).symm
  have hr0 : st.core.memory.readable (MemAddr.eval { base := some .r12 } st.core) = true := by
    simpa [MemAddr.eval, signExtend32, UInt64.add_zero] using hreadByte
  obtain ⟨fl0, hop0⟩ := movzx_w32_w8_mem_exec .rax { base := some .r12 } st.core st.flags hr0
  have hb0 : st.core.memory.bytes (MemAddr.eval { base := some .r12 } st.core) = b := by
    simp [MemAddr.eval, signExtend32, UInt64.add_zero, b]
  rw [hb0] at hop0
  have hs0 : ByteEval.step wcLoopRaw textBase st =
      .ok { core := st.core.setReg .rax b.toUInt64, rip := textBase + UInt64.ofNat 5, flags := fl0 } := by
    simp only [ByteEval.step, hrip0, rip_sub_toNat textBase 0 (by decide), wcDec0, ByteEval.execute,
      rip_add_ofNat, hop0, Except.mapError, bind, Except.bind, pure, Except.pure]
  let c1 := st.core.setReg .rax b.toUInt64
  have haddr1 : MemAddr.eval { base := some .r8, index := some .rax } c1 =
      st.core.readReg .r8 + b.toUInt64 := by
    simp [MemAddr.eval, IndexReg.gpr, Scale.word, signExtend32, c1,
      readReg_setReg_eq, readReg_setReg_ne, UInt64.mul_one, UInt64.add_zero]
  have hr1 : c1.memory.readable (MemAddr.eval { base := some .r8, index := some .rax } c1) = true := by
    rw [haddr1]; exact hreadLut
  obtain ⟨fl1, hop1⟩ := movzx_w32_w8_mem_exec .rcx { base := some .r8, index := some .rax } c1 fl0 hr1
  have hb1 : c1.memory.bytes (MemAddr.eval { base := some .r8, index := some .rax } c1) = lut := by
    rw [haddr1]; exact hlutVal
  rw [hb1] at hop1
  have hs1 : ByteEval.step wcLoopRaw textBase { core := c1, rip := textBase + UInt64.ofNat 5, flags := fl0 } =
      .ok { core := c1.setReg .rcx lut.toUInt64, rip := textBase + UInt64.ofNat 10, flags := fl1 } := by
    simp only [ByteEval.step, rip_sub_toNat textBase 5 (by decide), wcDec1, ByteEval.execute,
      rip_add_ofNat, hop1, Except.mapError, bind, Except.bind, pure, Except.pure]
  let c2 := c1.setReg .rcx lut.toUInt64
  let c3 := c2.setReg .rdx lut.toUInt64
  let c4 := c3.setReg .rdx (lut.toUInt64 >>> 1)
  let c5 := c4.setReg .rbx (st.core.readReg .rbx + (lut.toUInt64 >>> 1))
  let c6 := c5.setReg .rcx (lut.toUInt64 &&& 1)
  let c7 := c6.setReg .r15 (st.core.readReg .r15 ^^^ 1)
  let c8 := c7.setReg .r15 ((st.core.readReg .r15 ^^^ 1) &&& (lut.toUInt64 &&& 1))
  let c9 := c8.setReg .rbp (st.core.readReg .rbp + ((st.core.readReg .r15 ^^^ 1) &&& (lut.toUInt64 &&& 1)))
  let c10 := c9.setReg .r15 (lut.toUInt64 &&& 1)
  let c11 := c10.setReg .r12 (st.core.readReg .r12 + 1)
  have hs2 : ∃ fl2, ByteEval.step wcLoopRaw textBase { core := c2, rip := textBase + UInt64.ofNat 10, flags := fl1 } =
      .ok { core := c3, rip := textBase + UInt64.ofNat 13, flags := fl2 } := by
    have hc2_rcx : c2.readReg .rcx = lut.toUInt64 := readReg_setReg_eq c1 .rcx _
    have hstep : ∃ fl', ({ mn := .mov, w := .w64, form := .MR, src := .w64 } : Op).exec [.reg .rdx, .reg .rcx] c2 fl1 =
        .ok (c2.setReg .rdx (c2.readReg .rcx), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 10 (by decide), wcDec2, ByteEval.execute,
      rip_add_ofNat, hstep, hc2_rcx, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl2, hs2⟩ := hs2
  have hs3 : ∃ fl3, ByteEval.step wcLoopRaw textBase { core := c3, rip := textBase + UInt64.ofNat 13, flags := fl2 } =
      .ok { core := c4, rip := textBase + UInt64.ofNat 17, flags := fl3 } := by
    have hc3_rdx : c3.readReg .rdx = lut.toUInt64 := readReg_setReg_eq c2 .rdx _
    have hstep : ∃ fl', ({ mn := .shr, w := .w64, form := .MI, src := .w64 } : Op).exec [.reg .rdx, .imm 1] c3 fl2 =
        .ok (c3.setReg .rdx (c3.readReg .rdx >>> 1), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 13 (by decide), wcDec3, ByteEval.execute,
      rip_add_ofNat, hstep, hc3_rdx, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl3, hs3⟩ := hs3
  have hs4 : ∃ fl4, ByteEval.step wcLoopRaw textBase { core := c4, rip := textBase + UInt64.ofNat 17, flags := fl3 } =
      .ok { core := c5, rip := textBase + UInt64.ofNat 20, flags := fl4 } := by
    have hc4_rbx : c4.readReg .rbx = st.core.readReg .rbx := by
      simp [c4, c3, c2, c1, readReg_setReg_ne]
    have hc4_rdx : c4.readReg .rdx = lut.toUInt64 >>> 1 := readReg_setReg_eq c3 .rdx _
    have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MR, src := .w64 } : Op).exec [.reg .rbx, .reg .rdx] c4 fl3 =
        .ok (c4.setReg .rbx (c4.readReg .rbx + c4.readReg .rdx), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 17 (by decide), wcDec4, ByteEval.execute,
      rip_add_ofNat, hstep, hc4_rbx, hc4_rdx, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl4, hs4⟩ := hs4
  have hs5 : ∃ fl5, ByteEval.step wcLoopRaw textBase { core := c5, rip := textBase + UInt64.ofNat 20, flags := fl4 } =
      .ok { core := c6, rip := textBase + UInt64.ofNat 24, flags := fl5 } := by
    have hc5_rcx : c5.readReg .rcx = lut.toUInt64 := by
      simp [c5, c4, c3, c2, readReg_setReg_eq, readReg_setReg_ne]
    have hstep : ∃ fl', ({ mn := .and, w := .w64, form := .MI8, src := .w64 } : Op).exec [.reg .rcx, .imm 1] c5 fl4 =
        .ok (c5.setReg .rcx (c5.readReg .rcx &&& 1), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 20 (by decide), wcDec5, ByteEval.execute,
      rip_add_ofNat, hstep, hc5_rcx, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl5, hs5⟩ := hs5
  have hs6 : ∃ fl6, ByteEval.step wcLoopRaw textBase { core := c6, rip := textBase + UInt64.ofNat 24, flags := fl5 } =
      .ok { core := c7, rip := textBase + UInt64.ofNat 28, flags := fl6 } := by
    have hc6_r15 : c6.readReg .r15 = st.core.readReg .r15 := by
      simp [c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
    have hstep : ∃ fl', ({ mn := .xor, w := .w64, form := .MI8, src := .w64 } : Op).exec [.reg .r15, .imm 1] c6 fl5 =
        .ok (c6.setReg .r15 (c6.readReg .r15 ^^^ 1), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 24 (by decide), wcDec6, ByteEval.execute,
      rip_add_ofNat, hstep, hc6_r15, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl6, hs6⟩ := hs6
  have hs7 : ∃ fl7, ByteEval.step wcLoopRaw textBase { core := c7, rip := textBase + UInt64.ofNat 28, flags := fl6 } =
      .ok { core := c8, rip := textBase + UInt64.ofNat 31, flags := fl7 } := by
    have hc7_r15 : c7.readReg .r15 = st.core.readReg .r15 ^^^ 1 := readReg_setReg_eq c6 .r15 _
    have hc7_rcx : c7.readReg .rcx = lut.toUInt64 &&& 1 := by
      simp [c7, c6, readReg_setReg_eq, readReg_setReg_ne]
    have hstep : ∃ fl', ({ mn := .and, w := .w64, form := .MR, src := .w64 } : Op).exec [.reg .r15, .reg .rcx] c7 fl6 =
        .ok (c7.setReg .r15 (c7.readReg .r15 &&& c7.readReg .rcx), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 28 (by decide), wcDec7, ByteEval.execute,
      rip_add_ofNat, hstep, hc7_r15, hc7_rcx, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl7, hs7⟩ := hs7
  have hs8 : ∃ fl8, ByteEval.step wcLoopRaw textBase { core := c8, rip := textBase + UInt64.ofNat 31, flags := fl7 } =
      .ok { core := c9, rip := textBase + UInt64.ofNat 34, flags := fl8 } := by
    have hc8_rbp : c8.readReg .rbp = st.core.readReg .rbp := by
      simp [c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
    have hc8_r15 : c8.readReg .r15 = (st.core.readReg .r15 ^^^ 1) &&& (lut.toUInt64 &&& 1) :=
      readReg_setReg_eq c7 .r15 _
    have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MR, src := .w64 } : Op).exec [.reg .rbp, .reg .r15] c8 fl7 =
        .ok (c8.setReg .rbp (c8.readReg .rbp + c8.readReg .r15), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 31 (by decide), wcDec8, ByteEval.execute,
      rip_add_ofNat, hstep, hc8_rbp, hc8_r15, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl8, hs8⟩ := hs8
  have hs9 : ∃ fl9, ByteEval.step wcLoopRaw textBase { core := c9, rip := textBase + UInt64.ofNat 34, flags := fl8 } =
      .ok { core := c10, rip := textBase + UInt64.ofNat 37, flags := fl9 } := by
    have hc9_rcx : c9.readReg .rcx = lut.toUInt64 &&& 1 := by
      simp [c9, c8, c7, c6, readReg_setReg_eq, readReg_setReg_ne]
    have hstep : ∃ fl', ({ mn := .mov, w := .w64, form := .MR, src := .w64 } : Op).exec [.reg .r15, .reg .rcx] c9 fl8 =
        .ok (c9.setReg .r15 (c9.readReg .rcx), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 34 (by decide), wcDec9, ByteEval.execute,
      rip_add_ofNat, hstep, hc9_rcx, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl9, hs9⟩ := hs9
  have hs10 : ∃ fl10, ByteEval.step wcLoopRaw textBase { core := c10, rip := textBase + UInt64.ofNat 37, flags := fl9 } =
      .ok { core := c11, rip := textBase + UInt64.ofNat 41, flags := fl10 } := by
    have hc10_r12 : c10.readReg .r12 = st.core.readReg .r12 := by
      simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
    have hstep : ∃ fl', ({ mn := .add, w := .w64, form := .MI8, src := .w64 } : Op).exec [.reg .r12, .imm 1] c10 fl9 =
        .ok (c10.setReg .r12 (c10.readReg .r12 + 1), fl') := ⟨_, rfl⟩
    obtain ⟨fl', hstep⟩ := hstep
    refine ⟨fl', ?_⟩
    simp only [ByteEval.step, rip_sub_toNat textBase 37 (by decide), wcDec10, ByteEval.execute,
      rip_add_ofNat, hstep, hc10_r12, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨fl10, hs10⟩ := hs10
  have hrun : ByteEval.run wcLoopRaw textBase 11 st =
      .ok { core := c11, rip := textBase + UInt64.ofNat 41, flags := fl10 } :=
    byteEval_run_succ hs0 <| byteEval_run_succ hs1 <| byteEval_run_succ hs2 <|
    byteEval_run_succ hs3 <| byteEval_run_succ hs4 <| byteEval_run_succ hs5 <|
    byteEval_run_succ hs6 <| byteEval_run_succ hs7 <| byteEval_run_succ hs8 <|
    byteEval_run_succ hs9 <| byteEval_run_succ hs10 rfl
  refine ⟨{ core := c11, rip := textBase + UInt64.ofNat 41, flags := fl10 }, hrun, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : c11.readReg .rbx = st.core.readReg .rbx + (lut.toUInt64 >>> 1) := by
      simp [c11, c10, c9, c8, c7, c6, c5, readReg_setReg_eq, readReg_setReg_ne]
    rw [h1, hlines, wcLutBit_lines, ← UInt64.ofNat_add, fastStepByte_eq_stepByte]
    simp only [WcCounts.stepByte]
    cases hsp : isAsciiSpace b <;> cases hnl : (b == 0x0a) <;> simp
  · have h1 : c11.readReg .rbp =
        st.core.readReg .rbp + ((st.core.readReg .r15 ^^^ 1) &&& (lut.toUInt64 &&& 1)) := by
      simp [c11, c10, c9, readReg_setReg_eq, readReg_setReg_ne]
    rw [h1, hwords, hinWord, wcLutBit_wordInc, ← UInt64.ofNat_add, fastStepByte_eq_stepByte]
    simp only [WcCounts.stepByte]
    cases c.inWord <;> cases hsp : isAsciiSpace b <;> simp
  · have h1 : c11.readReg .r15 = lut.toUInt64 &&& 1 := by
      simp [c11, c10, readReg_setReg_eq, readReg_setReg_ne]
    rw [h1, wcLutBit_nonSpace, fastStepByte_eq_stepByte]
    simp only [WcCounts.stepByte]
    by_cases hsp : isAsciiSpace b = true
    · simp [b, hsp]
    · simp [b, hsp]
  · simp [c11, readReg_setReg_eq]
  · simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
  · simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]
  · simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, readReg_setReg_ne]

/-- Iterated execution of `wcByteLoopBodyBytes` over `n` consecutive bytes (re-entering
`textBase` on each loop backedge, as driven by block 13's `cmpR .r12 .r13 .unsignedLt`
terminator). -/
def runWcByteLoopBytes (mode : IoMode) (L : IoLayout) (dataAddr : Nat) (textBase : Word) :
    Nat → ByteEval.State → Except ByteEval.Fault ByteEval.State
  | 0, st => .ok st
  | n + 1, st => do
      let st1 ← ByteEval.run (wcByteLoopBodyBytes mode L dataAddr) textBase 11 { st with rip := textBase }
      runWcByteLoopBytes mode L dataAddr textBase n st1

/-- **Multi-byte `ByteEval` simulation of `wcShell.blocks[13]`**: iterating the actual encoded
x86-64 machine-code bytes of `(wcShell mode L dataAddr).blocks[13].instructions` over a slice
`bs` readable in memory at `r12` with `wcLut` loaded at `r8` computes the exact `(lines, words,
inWord)` state of `WcCounts.update c ⟨bs.toArray⟩` (via `fastUpdate_eq_wcUpdate`), preserves
memory identically, and advances `r12` by `bs.length`. -/
theorem wcByteLoop_byteEval_matches_wcUpdate (mode : IoMode) (L : IoLayout) (dataAddr : Nat)
    (textBase : Word) (bs : List UInt8) :
    ∀ (st : ByteEval.State) (c : WcCounts),
      st.core.readReg .rbx = UInt64.ofNat c.lines →
      st.core.readReg .rbp = UInt64.ofNat c.words →
      st.core.readReg .r15 = (if c.inWord then 1 else 0) →
      (∀ i (hi : i < bs.length),
        st.core.memory.readable (st.core.readReg .r12 + UInt64.ofNat i) = true ∧
        st.core.memory.bytes (st.core.readReg .r12 + UInt64.ofNat i) = bs[i]'hi) →
      (∀ b : UInt8,
        st.core.memory.readable (st.core.readReg .r8 + b.toUInt64) = true ∧
        st.core.memory.bytes (st.core.readReg .r8 + b.toUInt64) = wcLutByte b) →
      ∃ st',
        runWcByteLoopBytes mode L dataAddr textBase bs.length st = .ok st' ∧
        let c' := c.update ⟨bs.toArray⟩
        st'.core.memory = st.core.memory ∧
        st'.core.readReg .rbx = UInt64.ofNat c'.lines ∧
        st'.core.readReg .rbp = UInt64.ofNat c'.words ∧
        st'.core.readReg .r15 = (if c'.inWord then 1 else 0) ∧
        st'.core.readReg .r12 = st.core.readReg .r12 + UInt64.ofNat bs.length := by
  induction bs with
  | nil =>
      intro st c hl hw hiw _ _
      refine ⟨st, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simpa [WcCounts.update, WcCounts.updateList] using hl
      · simpa [WcCounts.update, WcCounts.updateList] using hw
      · have hupd : c.update ⟨[].toArray⟩ = c := by simp [WcCounts.update, WcCounts.updateList]
        rw [hiw, hupd]
      · exact (UInt64.add_zero _).symm
  | cons b rest ih =>
      intro st c hl hw hiw hbuf hlut
      have h0 := hbuf 0 (by simp)
      have hr0 : st.core.memory.readable (st.core.readReg .r12) = true := by
        simpa [UInt64.add_zero] using h0.1
      have hb0 : st.core.memory.bytes (st.core.readReg .r12) = b := by
        simpa [UInt64.add_zero] using h0.2
      have hlut0 := hlut b
      obtain ⟨st1, hstep1, _, hmem1, hl1, hw1, hiw1, hr12_1, hr8_1, _, _⟩ :=
        wcByteLoop_byteEval_step mode L dataAddr textBase { st with rip := textBase } c
          rfl hl hw hiw hr0 (by rw [hb0]; exact hlut0.1) (by rw [hb0]; exact hlut0.2)
      rw [hb0] at hl1 hw1 hiw1
      have hbuf1 : ∀ i (hi : i < rest.length),
          st1.core.memory.readable (st1.core.readReg .r12 + UInt64.ofNat i) = true ∧
          st1.core.memory.bytes (st1.core.readReg .r12 + UInt64.ofNat i) = rest[i]'hi := by
        intro i hi
        have haddr : st1.core.readReg .r12 + UInt64.ofNat i =
            st.core.readReg .r12 + UInt64.ofNat (i + 1) := by
          rw [hr12_1, UInt64.add_assoc, UInt64.ofNat_add, UInt64.add_comm 1 (UInt64.ofNat i)]
          rfl
        rw [hmem1, haddr]
        exact hbuf (i + 1) (Nat.succ_lt_succ hi)
      have hlut1 : ∀ x : UInt8,
          st1.core.memory.readable (st1.core.readReg .r8 + x.toUInt64) = true ∧
          st1.core.memory.bytes (st1.core.readReg .r8 + x.toUInt64) = wcLutByte x := by
        intro x
        rw [hmem1, hr8_1]
        exact hlut x
      obtain ⟨st2, hrun2, hmem2, hl2, hw2, hiw2, hr12_2⟩ :=
        ih st1 (fastStepByte c b) hl1 hw1 hiw1 hbuf1 hlut1
      refine ⟨st2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, runWcByteLoopBytes, hstep1, bind, Except.bind, hrun2]
      · rw [hmem2, hmem1]
      · simpa [WcCounts.update, WcCounts.updateList, fastStepByte_eq_stepByte] using hl2
      · simpa [WcCounts.update, WcCounts.updateList, fastStepByte_eq_stepByte] using hw2
      · rw [hiw2]
        have hupd : (fastStepByte c b).update ⟨rest.toArray⟩ = c.update ⟨(b :: rest).toArray⟩ := by
          simp [WcCounts.update, WcCounts.updateList, fastStepByte_eq_stepByte]
        rw [hupd]
      · rw [hr12_2, hr12_1, UInt64.add_assoc, List.length_cons, UInt64.ofNat_add,
            UInt64.add_comm 1 (UInt64.ofNat rest.length)]
        rfl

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

/-! ## 3. Strict Startup Confinement Trace (`StartupConfineTrace`) -/

/-- The `P0Call` constructor of a `P0Event.call` (used for startup ordering & seccomp confinement). -/
def eventCallOf? : P0Event → Option P0Call
  | .call c _ _ _ _ => some c
  | .other _ => none

/-- Fail-closed error tail executed if `rt_sigaction`, `prctl`, or `seccomp` returns an error
during startup: optional stderr `write` steps followed by `exit_group(75)` (never enters the
streaming body). -/
inductive StartupFailTrace : List P0TraceStep → Prop where
  | writeErr {s s' : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep}
      (ht : (p0Spec .write).Transition s ev (some s'))
      (hrest : StartupFailTrace rest) :
      StartupFailTrace (⟨s, ev, some s', .spec .write ht⟩ :: rest)
  | exitFail {s : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .exitGroup).Transition s ev none) :
      StartupFailTrace [⟨s, ev, none, .spec .exitGroup ht⟩]

theorem StartupFailTrace.documented_and_no_writes {tr : List P0TraceStep}
    (h : StartupFailTrace tr) :
    ∀ st ∈ tr,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, s'.core.memory.bytes x = st.pre.core.memory.bytes x) := by
  induction h with
  | @writeErr s s' ev rest ht _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hp := noWrite_preserves_all_mem (c := .write) rfl ht
        refine ⟨hp.1, fun _ hs => ?_⟩
        cases hs
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact ih st htail
  | @exitFail s ev ht =>
      intro st hm
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨⟨.exitGroup, ht.1, ht.2.1⟩, fun _ hs => by cases hs⟩

/-- Staged startup confinement state machine mirroring `catShell`/`wcShell` blocks `0..2`. -/
inductive StartupStage where
  | init
  | afterSigpipe
  | afterPrctl
  deriving BEq, DecidableEq, Repr

/-- Strictly ordered startup confinement prefix executed by `catShell`/`wcShell` before entering
the streaming I/O loop:
1. `.init`: `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` → `.afterSigpipe` (or fail-closed)
2. `.afterSigpipe`: `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` → `.afterPrctl` (or fail-closed)
3. `.afterPrctl`: `seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)` → `confined = true` (or fail-closed)

A trace reaching `confined = true` from `.init` cannot skip or reorder any of the three calls. -/
inductive StartupConfineTrace : StartupStage → List P0TraceStep → Bool → Prop where
  | sigpipeOk {s s' : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep} {confined : Bool}
      (ht : (p0Spec .rtSigaction).Transition s ev (some s'))
      (hrest : StartupConfineTrace .afterSigpipe rest confined) :
      StartupConfineTrace .init (⟨s, ev, some s', .spec .rtSigaction ht⟩ :: rest) confined
  | sigpipeFail {s s' : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep}
      (ht : (p0Spec .rtSigaction).Transition s ev (some s'))
      (hfail : StartupFailTrace rest) :
      StartupConfineTrace .init (⟨s, ev, some s', .spec .rtSigaction ht⟩ :: rest) false
  | prctlOk {s s' : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep} {confined : Bool}
      (ht : (p0Spec .prctl).Transition s ev (some s'))
      (hrest : StartupConfineTrace .afterPrctl rest confined) :
      StartupConfineTrace .afterSigpipe (⟨s, ev, some s', .spec .prctl ht⟩ :: rest) confined
  | prctlFail {s s' : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep}
      (ht : (p0Spec .prctl).Transition s ev (some s'))
      (hfail : StartupFailTrace rest) :
      StartupConfineTrace .afterSigpipe (⟨s, ev, some s', .spec .prctl ht⟩ :: rest) false
  | seccompOk {s s' : ByteEval.State} {ev : P0Event}
      (ht : (p0Spec .seccomp).Transition s ev (some s')) :
      StartupConfineTrace .afterPrctl [⟨s, ev, some s', .spec .seccomp ht⟩] true
  | seccompFail {s s' : ByteEval.State} {ev : P0Event} {rest : List P0TraceStep}
      (ht : (p0Spec .seccomp).Transition s ev (some s'))
      (hfail : StartupFailTrace rest) :
      StartupConfineTrace .afterPrctl (⟨s, ev, some s', .spec .seccomp ht⟩ :: rest) false

/-- Any startup trace from `.init` that reaches `confined = true` executed **strictly**
`rt_sigaction → prctl → seccomp` in that exact 3-step order (no skipping, no reordering). -/
theorem StartupConfineTrace.confined_exact_order {tr : List P0TraceStep}
    (h : StartupConfineTrace .init tr true) :
    tr.map (fun st => eventCallOf? st.ev) = [some .rtSigaction, some .prctl, some .seccomp] := by
  cases h with
  | @sigpipeOk _ _ ev1 _ _ ht1 h1 =>
      cases h1 with
      | @prctlOk _ _ ev2 _ _ ht2 h2 =>
          cases h2 with
          | @seccompOk _ _ ev3 ht3 =>
              obtain ⟨_, _, _, _, _, _, _, _, _, hev1, _⟩ := ht1
              obtain ⟨_, _, _, _, _, _, _, _, _, hev2, _⟩ := ht2
              obtain ⟨_, _, _, _, _, _, _, _, _, hev3, _⟩ := ht3
              simp [hev1, hev2, hev3, eventCallOf?, p0Spec]

/-- Every step in `StartupConfineTrace` satisfies `CallSpec.P0Documented` and preserves ALL
user memory bytes & permissions (zero memory writes during startup confinement). -/
theorem StartupConfineTrace.documented_and_no_writes {st0 : StartupStage} {tr : List P0TraceStep}
    {confined : Bool} (h : StartupConfineTrace st0 tr confined) :
    ∀ st ∈ tr,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, s'.core.memory.bytes x = st.pre.core.memory.bytes x) := by
  induction h with
  | @sigpipeOk _ _ _ _ _ ht _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hp := noWrite_preserves_all_mem (c := .rtSigaction) rfl ht
        refine ⟨hp.1, fun _ hs => ?_⟩; cases hs; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact ih st htail
  | @sigpipeFail _ _ _ _ ht hfail =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hp := noWrite_preserves_all_mem (c := .rtSigaction) rfl ht
        refine ⟨hp.1, fun _ hs => ?_⟩; cases hs; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact hfail.documented_and_no_writes st htail
  | @prctlOk _ _ _ _ _ ht _ ih =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hp := noWrite_preserves_all_mem (c := .prctl) rfl ht
        refine ⟨hp.1, fun _ hs => ?_⟩; cases hs; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact ih st htail
  | @prctlFail _ _ _ _ ht hfail =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hp := noWrite_preserves_all_mem (c := .prctl) rfl ht
        refine ⟨hp.1, fun _ hs => ?_⟩; cases hs; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact hfail.documented_and_no_writes st htail
  | @seccompOk _ _ _ ht =>
      intro st hm
      simp only [List.mem_singleton] at hm; subst hm
      have hp := noWrite_preserves_all_mem (c := .seccomp) rfl ht
      refine ⟨hp.1, fun _ hs => ?_⟩; cases hs; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | @seccompFail _ _ _ _ ht hfail =>
      intro st hm
      rcases List.mem_cons.1 hm with rfl | htail
      · have hp := noWrite_preserves_all_mem (c := .seccomp) rfl ht
        refine ⟨hp.1, fun _ hs => ?_⟩; cases hs; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      · exact hfail.documented_and_no_writes st htail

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

/-- Extract the recorded `IxCC.Sys.Answer` list from a prefix of returning `P0TraceStep`s. -/
def traceAnswers (tr : List P0TraceStep) : List Answer :=
  tr.filterMap fun st => st.ev.toAnswer?

private theorem traceAnswers_take_succ (st : P0TraceStep) (rest : List P0TraceStep)
    {ans : Answer} (hproj : st.ev.toAnswer? = some ans) (k : Nat) :
    traceAnswers ((st :: rest).take (k + 1)) = ans :: traceAnswers (rest.take k) := by
  simp [traceAnswers, hproj]

/-- A sequence of `CallSpec.P0Syscall` steps shaped like `catShell .stdio L`'s, from Stage-1
state `s : CatState`. Each step's syscall transition `ht` is a real `p0Spec` transition, but its
register arguments (`hfd`, `hbuf`, `hlen`, `hin`) and the Stage-1 machine's advance on its
answer (`hadv`) are constructor hypotheses: nothing here shows that executing `catShell .stdio L`
produces such a trace. Theorems that read these hypotheses back (`refines_catMachine_from`,
`refines_prog_next`) therefore hold of the trace by construction, not of the shell's bytes;
`tier2_confined` uses only `ht`. -/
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

/-- At every step `i < tr.length` of a `CatStdioTrace`, feeding the prior recorded
`P0Event.toAnswer?` answers into `catMachine [] L.bufSize` produces the `Op` matched by
`tr[i].ev`. This unfolds the trace's `hadv` and register hypotheses step by step; it says
nothing about `catShell`'s machine code, which no theorem connects to `CatStdioTrace`. -/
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

/-- `refines_catMachine_from` restated over `IxCC.Sys.Prog.next (catProg [] L.bufSize)`: every
syscall event in a `CatStdioTrace` from `.readStdin` matches the `Op` that `Prog.next` predicts
on the prior answers. Like `refines_catMachine_from`, this holds of the trace by its
constructors' hypotheses, not of `catShell .stdio`'s bytes. -/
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

/-- A sequence of `CallSpec.P0Syscall` steps shaped like `wcShell .stdio L`'s, from Stage-1
state `s : WcState`, counting with the branchless 256-byte LUT step `fastStepByte` (equal to
`WcCounts.update` by `fastUpdate_eq_wcUpdate`). As with `CatStdioTrace`, each step's syscall
transition is a real `p0Spec` transition while its register arguments and the Stage-1 machine's
advance are constructor hypotheses; nothing here shows that executing `wcShell .stdio L`
produces such a trace. -/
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

/-- At every step of a `WcStdioTrace`, the prior answers fed into `wcMachine [] L.bufSize`
produce the `Op` matched by the step's event; `fastUpdate_eq_wcUpdate` bridges `fastStepByte`
to `WcCounts.update`. This unfolds the trace's constructor hypotheses; it says nothing about
`wcShell`'s machine code, which no theorem connects to `WcStdioTrace`. -/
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

/-- `refines_wcMachine_from` restated over `IxCC.Sys.Prog.next (wcProg [] L.bufSize)`: every
syscall event in a `WcStdioTrace` from `.readStdin {}` matches the `Op` that `Prog.next`
predicts on the prior answers, by the trace's constructor hypotheses rather than by
`wcShell .stdio`'s bytes. -/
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

/-- Complete abstract `P0Syscall` process trace of `ioShell kind .stdio L` from `_start` to
termination: a strictly ordered `StartupConfineTrace .init` prefix followed (when confinement
succeeds) by a `CatStdioTrace` or `WcStdioTrace` body. -/
def FullIoStdioTrace (kind : IoKind) (L : IoLayout) (startup body : List P0TraceStep) : Prop :=
  (StartupConfineTrace .init startup false ∧ body = []) ∨
  (StartupConfineTrace .init startup true ∧
    match kind with
    | .cat => CatStdioTrace L (catMachine [] L.bufSize).init body
    | .wc => WcStdioTrace L (wcMachine [] L.bufSize).init body)

/-- **Capstone Abstract `P0Syscall` Trace Theorem for `IoShell` (`.stdio` mode)**:
For any full `CallSpec.P0Syscall` execution trace `startup ++ body` obeying `FullIoStdioTrace`
with a checked layout `L.check = true` (paired with the machine-code / AST theorems
`ioShell_syscall_blocks_confined`, `wcByteLoop_byteEval_step`, and
`wcByteLoop_byteEval_matches_wcUpdate`; full ELF-byte `ByteEval` control-flow simulation across
all blocks is deferred to E3):
1. **100% Documented**: every syscall from `_start` to `exit_group` satisfies `CallSpec.P0Documented`;
2. **Zero Memory Escapes**: no syscall ever modifies any byte outside `[L.bufStart, L.bufStart + L.bufArea)`
   (leaving stack/scratch, the 4 KiB guard page, and the ELF image untouched);
3. **Strict Startup Order**: whenever any post-confinement step executes (`body ≠ []`), the startup
   prefix executed strictly `[rt_sigaction, prctl, seccomp]` in that exact order;
4. **Seccomp Confinement**: every post-confinement syscall in `body` is allowed by the losslessly
   encoded `seccompFilter (allowedCalls .stdio)`;
5. **Tier-1S Semantic Refinement**: every post-confinement request in `body` matches the exact
   kernel-pure observable `Prog.next (catProg [] L.bufSize)` / `Prog.next (wcProg [] L.bufSize)`. -/
theorem FullIoStdioTrace.capstone {kind : IoKind} {L : IoLayout} {startup body : List P0TraceStep}
    (hL : L.check = true) (hfull : FullIoStdioTrace kind L startup body) :
    (∀ st ∈ startup ++ body,
      P0Documented st.pre ∧
      ∀ s', st.post = some s' →
        s'.core.memory.readable = st.pre.core.memory.readable ∧
        s'.core.memory.writable = st.pre.core.memory.writable ∧
        (∀ x, x.toNat < dataBase + L.stackArea → s'.core.memory.bytes x = st.pre.core.memory.bytes x)) ∧
    (body ≠ [] → startup.map (fun st => eventCallOf? st.ev) =
      [some .rtSigaction, some .prctl, some .seccomp]) ∧
    (BpfProgram.decode (seccompFilter (allowedCalls .stdio)) = some (seccompBpf (allowedCalls .stdio))) ∧
    (∀ st ∈ body, ∃ c ∈ allowedCalls .stdio,
      eventCallOf? st.ev = some c ∧
      (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow) ∧
    (∀ i (hi : i < body.length),
      ∃ op,
        Prog.next (match kind with | .cat => catProg [] L.bufSize | .wc => wcProg [] L.bufSize)
          (traceAnswers (body.take i)) = .request op ∧
        EventMatchesStdioOp (body[i]'hi).ev op) := by
  refine ⟨?_, ?_, seccompFilter_decode (allowedCalls .stdio), ?_, ?_⟩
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
  · intro hne
    rcases hfull with ⟨_, hnil⟩ | ⟨hstart, _⟩
    · exact False.elim (hne hnil)
    · exact hstart.confined_exact_order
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
