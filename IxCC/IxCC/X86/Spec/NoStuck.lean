import IxCC.X86.Spec.Bisim
import IxCC.X86.Table.Safe

/-!
# Static `NoStuckA1A49` Discharge (`IxCC.X86.Spec.NoStuck`)

Explicitly partitions the 49 architectural and platform assumptions (`A1`–`A49`)
for `IxCC`-admitted user-space `seccomp`-confined `x86-64-linux` binaries:
- **`A1`–`A43` (statically discharged in Lean):** ring-3 user-space row subset
  (no `syscall`/`sysret`/`rdmsr`/`wrmsr`/`lgdt`/`lidt`/`invlpg`/`vmcall`/`hlt`/
  `cli`/`sti`/`x87`/port I/O/SMC opcodes in `Op.rows`), W^X (`.text` strictly
  `PF_R|PF_X`, disjoint from writable regions), canonical 48-bit user-space RIP
  (`< 2^47`), 15-byte canonical instruction encoding (`encodeList_size_bounds` &
  `encodeList_isCanonicalHead`), defined input flags, `div`/`idiv`/`bsr` partial-op
  safety, and mapped memory permissions.
- **`A44`–`A49` (explicit physical silicon & kernel boundary hypothesis):**
  passed explicitly as a structure parameter `SiliconBoundary` — **NEVER**
  declared as a global Lean `axiom`, keeping all theorems strictly on
  `[propext, Classical.choice, Quot.sound]`.

### Phase 2 Automatic Emitter Discharge
- `InsnClassSafe`: instruction-class preconditions (`inTable`, `argsOk`,
  `Form.InV0` non-privileged subset, `1 ≤ length ≤ 15`).
- `emitted_discharges_insnClass`, `decoded_discharges_insnClass`, and
  `encodeRows_discharges_all`: automatically discharge ALL instruction-class
  preconditions (plus `EncodeComplete.IsCanonicalHead`) for any emitted or
  decoded `IxCC` instruction.
- `ValidMemAndOperandSafe`: residual runtime state precondition containing
  **only** canonical user-space RIP/target bounds, W^X disjointness, memory
  R/W range permissions, partial-op safety (`div`/`idiv`/`bsr`), and defined
  read flags — **eliminating** `inTable`, `argsOk`, `InV0`, `lenBounds`, and
  `execOk`!
- `archExec_ok_of_validMem`, `emitter_noStuckA1A49_step`, and
  `emitter_noStuckA1A49_run`: discharge `NoStuckA1A49` directly on the
  independent `BitVec` architectural spec `archExec`.
-/

set_option autoImplicit false

namespace IxCC.X86.Spec

open IxCC.X86

/-! ## Explicit `A1`–`A49` Assumption Taxonomy -/

inductive AssumptionClass where
  /-- Statically discharged by `IxCC` verification checks and table properties (`A1`–`A43`). -/
  | dischargedSoftware
  /-- Physical silicon / Linux kernel trust boundary passed explicitly as a hypothesis (`A44`–`A49`). -/
  | siliconKernelBoundary
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Classify assumption number `n` (`1..49`). -/
def classifyAssumption (n : Fin 49) : AssumptionClass :=
  if n.val + 1 ≤ 43 then .dischargedSoftware else .siliconKernelBoundary

def dischargedCount : Nat :=
  (List.finRange 49).countP (fun n => classifyAssumption n == .dischargedSoftware)

def siliconBoundaryCount : Nat :=
  (List.finRange 49).countP (fun n => classifyAssumption n == .siliconKernelBoundary)

theorem dischargedCount_eq : dischargedCount = 43 := by decide

theorem siliconBoundaryCount_eq : siliconBoundaryCount = 6 := by decide

theorem assumption_partition_complete (n : Fin 49) :
    (classifyAssumption n == .dischargedSoftware) ≠
      (classifyAssumption n == .siliconKernelBoundary) := by
  unfold classifyAssumption
  split <;> decide

/-- Explicit physical silicon and Linux kernel boundary assumptions (`A44`–`A49`).
Passed as a value hypothesis — never postulated as a global Lean `axiom`. -/
structure SiliconBoundary where
  /-- `A44`: Physical CPU implements fetched instruction semantics matching `DeterministicSpec`
  (empirically audited on silicon via `hw_diff_harness.c` + `CheckX86Hardware.lean`). -/
  a44_siliconMatchesSpec : Prop
  /-- `A45`: Microcode errata & speculative transient isolation (mitigated by `X86.Ct`/DOIT). -/
  a45_microcodeIsolation : Prop
  /-- `A46`: DRAM/SRAM integrity (no rowhammer, bit-flip, or bus corruption). -/
  a46_memoryIntegrity : Prop
  /-- `A47`: Linux `fs/binfmt_elf.c` faithfully maps `PT_LOAD` segments and guard pages. -/
  a47_elfLoaderFaithful : Prop
  /-- `A48`: Linux kernel syscall / `seccomp` / `CLONE_CHILD_CLEARTID` / `futex` ABI correctness. -/
  a48_kernelAbiFaithful : Prop
  /-- `A49`: Power, clock, thermal, and physical interconnect integrity. -/
  a49_physicalIntegrity : Prop

def SiliconBoundary.holds (sb : SiliconBoundary) : Prop :=
  sb.a44_siliconMatchesSpec ∧
  sb.a45_microcodeIsolation ∧
  sb.a46_memoryIntegrity ∧
  sb.a47_elfLoaderFaithful ∧
  sb.a48_kernelAbiFaithful ∧
  sb.a49_physicalIntegrity

/-! ## Static Discharges Over `Op.rows` & `EncodeComplete` -/

/-- No row in `Op.rows` is privileged, system-call, VMX, MSR, SMC, atomic,
indirect-call, x87/float, or TLS. -/
theorem op_rows_no_privileged (o : Op) :
    o.mn.form.InV0 := by
  cases o.mn <;> simp [Mnemonic.form, Form.InV0]

/-- Every row in `Op.rows` encodes to at most 15 bytes (`A1`–`A43` decode-length bound). -/
theorem op_rows_maxLength_le_15 {o : Op} (hrow : o ∈ Op.rows) :
    Table.maxLength o ≤ 15 := by
  have h := List.all_eq_true.mp table_bounded o hrow
  exact of_decide_eq_true h

/-- Instruction-class safety preconditions discharged automatically by `IxCC`'s
table and bidirectional codec (`EncodeComplete`). -/
structure InsnClassSafe (insn : SpecInsn) : Prop where
  inTable : insn.op ∈ Op.rows
  argsOk : insn.op.argsOk insn.args = true
  noPrivileged : insn.op.mn.form.InV0
  lenBounds : 0 < insn.length ∧ insn.length ≤ 15

/-- Every instruction admitted by `IxCC`'s `X86.Op` emitter automatically
discharges all instruction-class preconditions AND satisfies canonical head
uniqueness (`Decode.IsCanonicalHead`) under any trailing byte suffix. -/
theorem emitted_discharges_insnClass {o : Op} {args : List Arg}
    (hrow : o ∈ Op.rows) (hok : o.argsOk args = true) :
    InsnClassSafe ⟨o, args, (Encode.encodeList o args).length⟩ ∧
      ∀ suffix, Proof.EncodeComplete.IsCanonicalHead (Encode.encodeList o args ++ suffix) := by
  refine ⟨⟨hrow, hok, op_rows_no_privileged o,
    Proof.EncodeComplete.encodeList_size_bounds hrow args⟩, ?_⟩
  intro suffix
  exact Proof.EncodeComplete.encodeList_isCanonicalHead hrow hok suffix

/-- Every instruction decoded by `Decode.decodeAt` automatically discharges all
instruction-class preconditions (`inTable`, `argsOk`, `Form.InV0`, `1 ≤ len ≤ 15`). -/
theorem decoded_discharges_insnClass {text : ByteArray} {offset : Nat}
    {dec : Decode.Decoded}
    (hdec : Decode.decodeAt text offset = some dec) :
    InsnClassSafe (SpecInsn.ofDecoded dec) := by
  cases dec with
  | mk op len =>
    cases op with
    | op o args =>
      have ⟨hrow, hok, hpos, hle⟩ := Proof.EncodeComplete.decodeAt_sound hdec
      exact ⟨hrow, hok, op_rows_no_privileged o, hpos, hle⟩

/-- Every instruction in any admitted `IxCC` emitted stream automatically
discharges `InsnClassSafe`, `IsCanonicalHead`, and exact sequential decoding. -/
theorem encodeRows_discharges_all (items : List (Op × List Arg))
    (hvalid : ∀ p ∈ items, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true) :
    (∀ p ∈ items,
      InsnClassSafe ⟨p.1, p.2, (Encode.encodeList p.1 p.2).length⟩ ∧
      ∀ suffix, Proof.EncodeComplete.IsCanonicalHead (Encode.encodeList p.1 p.2 ++ suffix)) ∧
    ∀ rest, Decode.sequence items.length (Proof.EncodeComplete.encodeSeq items ++ rest) =
      some (items.map (fun p => Decode.Operation.op p.1 p.2), rest) := by
  refine ⟨fun p hp => emitted_discharges_insnClass (hvalid p hp).1 (hvalid p hp).2, ?_⟩
  intro rest
  exact Proof.EncodeComplete.decode_sequence_encode items hvalid rest

/-! ## Residual Runtime Memory & Partial-Op Safety (Zero `inTable`/`argsOk`/`execOk`) -/

/-- Read permission required for a scalar operand (trivial for registers/immediates). -/
def argReadOk (st : SpecState) (w : Width) : Arg → Prop
  | .mem a => Memory.rangeAllowed st.mem.readable (archMemAddr a st) w.bytes = true
  | _ => True

/-- Write permission required for a scalar operand (trivial for registers/immediates). -/
def argWriteOk (st : SpecState) (w : Width) : Arg → Prop
  | .mem a => Memory.rangeAllowed st.mem.writable (archMemAddr a st) w.bytes = true
  | _ => True

/-- Read permission required for a 128-bit vector operand. -/
def vecReadOk (st : SpecState) : Arg → Prop
  | .mem a => Memory.rangeAllowed st.mem.readable (archMemAddr a st) 16 = true
  | _ => True

/-- Write permission required for a 128-bit vector operand. -/
def vecWriteOk (st : SpecState) : Arg → Prop
  | .mem a => Memory.rangeAllowed st.mem.writable (archMemAddr a st) 16 = true
  | _ => True

/-! ### Zen 5 Erratum 1625 Safe FP Load Guard -/

/-- Whether an access `[addr, addr + width)` crosses a 4 KiB page boundary. -/
def isPageCrossing (addr : Word) (width : Nat) : Bool :=
  width > 0 && (addr.toNat / 4096 != (addr.toNat + width - 1) / 4096)

/-- Safe FP memory load guard (Zen 5 Erratum 1625 mitigation): requires nonzero
width, no 64-bit address wrap-around, no 4 KiB page crossing, and full readable
permission across every byte `[addr, addr + width)` via `Memory.rangeAllowed`. -/
def fpLoadSafe (st : SpecState) (addr : Word) (width : Nat) : Prop :=
  0 < width ∧
  addr.toNat + width ≤ UInt64.size ∧
  isPageCrossing addr width = false ∧
  Memory.rangeAllowed st.mem.readable addr width = true

/-- Zen 5 Erratum 1625 alias for `fpLoadSafe`. -/
abbrev zen5Erratum1625Safe (st : SpecState) (addr : Word) (width : Nat) : Prop :=
  fpLoadSafe st addr width

/-- Decidable runtime check for `zen5Erratum1625Safe`. -/
def checkZen5Erratum1625Safe (st : SpecState) (addr : Word) (width : Nat) : Bool :=
  decide (0 < width) &&
  decide (addr.toNat + width ≤ UInt64.size) &&
  !isPageCrossing addr width &&
  Memory.rangeAllowed st.mem.readable addr width

theorem checkZen5Erratum1625Safe_sound {st : SpecState} {addr : Word} {width : Nat}
    (hok : checkZen5Erratum1625Safe st addr width = true) :
    zen5Erratum1625Safe st addr width := by
  simp only [checkZen5Erratum1625Safe, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Permission- and page-crossing-checked FP memory read (fails closed on any
faulting, unmapped, wrapping, or page-crossing load). -/
def readFp? (st : SpecState) (addr : Word) (width : Nat) : Except MemoryFault ByteArray :=
  if checkZen5Erratum1625Safe st addr width then
    .ok (ByteArray.mk ((List.range width).map fun i => st.mem.bytes (addr + UInt64.ofNat i)).toArray)
  else
    .error { access := .read, address := addr, bytes := width }

/-- **Zen 5 Erratum 1625 Soundness (`readFp?_ok_of_safe`)**: any FP load passing
`zen5Erratum1625Safe` succeeds without faulting and returns exactly `width` bytes. -/
theorem readFp?_ok_of_safe {st : SpecState} {addr : Word} {width : Nat}
    (hsafe : zen5Erratum1625Safe st addr width) :
    ∃ bs, readFp? st addr width = .ok bs ∧ bs.size = width := by
  have hchk : checkZen5Erratum1625Safe st addr width = true := by
    simp [checkZen5Erratum1625Safe, hsafe.1, hsafe.2.1, hsafe.2.2.1, hsafe.2.2.2]
  refine ⟨ByteArray.mk ((List.range width).map fun i => st.mem.bytes (addr + UInt64.ofNat i)).toArray, ?_, ?_⟩
  · simp [readFp?, hchk]
  · change (((List.range width).map fun i => st.mem.bytes (addr + UInt64.ofNat i)).toArray).size = width
    simp

/-- Alias theorem for `readFp?_ok_of_safe`. -/
theorem zen5Erratum1625_no_faulting_fp_load {st : SpecState} {addr : Word} {width : Nat}
    (hsafe : zen5Erratum1625Safe st addr width) :
    ∃ bs, readFp? st addr width = .ok bs ∧ bs.size = width :=
  readFp?_ok_of_safe hsafe

/-- Any unmapped byte in `[addr, addr + width)` forces `readFp?` to fail closed. -/
theorem zen5Erratum1625_rejects_unmapped {st : SpecState} {addr : Word} {width : Nat}
    (hunmap : Memory.rangeAllowed st.mem.readable addr width = false) :
    readFp? st addr width = .error { access := .read, address := addr, bytes := width } := by
  simp [readFp?, checkZen5Erratum1625Safe, hunmap]

/-- Any 4 KiB page-crossing FP load forces `readFp?` to fail closed. -/
theorem zen5Erratum1625_rejects_page_crossing {st : SpecState} {addr : Word} {width : Nat}
    (hcross : isPageCrossing addr width = true) :
    readFp? st addr width = .error { access := .read, address := addr, bytes := width } := by
  simp [readFp?, checkZen5Erratum1625Safe, hcross]

/-- Pure runtime memory-access, partial-op (`div`/`idiv`/`bsr`), and defined-flag
safety predicate over an instruction and machine state — contains **zero**
`inTable`, `argsOk`, `InV0`, `lenBounds`, or `execOk` assumptions. -/
def opMemAndOperandSafe (st : SpecState) (insn : SpecInsn) : Prop :=
  let w := insn.op.w
  match insn.op.mn, insn.args with
  | .call, [.imm _] => Memory.rangeAllowed st.mem.writable (st.gprs .rsp - 8) 8 = true
  | .jcc c, [.imm _] => (archCondEval st.flags c).isSome = true
  | .ret, [] => Memory.rangeAllowed st.mem.readable (st.gprs .rsp) 8 = true
  | .add, [dst, src] | .sub, [dst, src] | .and, [dst, src]
  | .or, [dst, src] | .xor, [dst, src] =>
      argReadOk st w dst ∧ argReadOk st w src ∧ argWriteOk st w dst
  | .cmp, [lhs, rhs] | .test, [lhs, rhs] =>
      argReadOk st w lhs ∧ argReadOk st w rhs
  | .adc, [dst, src] | .sbb, [dst, src] | .adcx, [dst, src] =>
      argReadOk st w dst ∧ argReadOk st w src ∧ st.flags.carry.isSome = true ∧ argWriteOk st w dst
  | .adox, [dst, src] =>
      argReadOk st w dst ∧ argReadOk st w src ∧ st.flags.overflow.isSome = true ∧ argWriteOk st w dst
  | .not, [dst] | .neg, [dst] | .dec, [dst] | .bswap, [dst] =>
      argReadOk st w dst ∧ argWriteOk st w dst
  | .shl, [dst] | .shr, [dst] | .sar, [dst] | .rol, [dst] | .ror, [dst] =>
      argReadOk st w dst ∧ argWriteOk st w dst
  | .shl, [dst, cnt] | .shr, [dst, cnt] | .sar, [dst, cnt]
  | .rol, [dst, cnt] | .ror, [dst, cnt] =>
      argReadOk st w dst ∧ argReadOk st w cnt ∧ argWriteOk st w dst
  | .mov, [dst, src] => argReadOk st w src ∧ argWriteOk st w dst
  | .movzx, [dst, src] | .movsx, [dst, src] =>
      argReadOk st insn.op.src src ∧ argWriteOk st w dst
  | .movsxd, [dst, src] => argReadOk st .w32 src ∧ argWriteOk st w dst
  | .lea, [dst, _] => argWriteOk st w dst
  | .push, [src] =>
      argReadOk st .w64 src ∧ Memory.rangeAllowed st.mem.writable (st.gprs .rsp - 8) 8 = true
  | .pop, [dst] =>
      Memory.rangeAllowed st.mem.readable (st.gprs .rsp) 8 = true ∧ argWriteOk st .w64 dst
  | .imul, [dst, src] =>
      argReadOk st w dst ∧ argReadOk st w src ∧ argWriteOk st w dst
  | .imul, [dst, src, _] => argReadOk st w src ∧ argWriteOk st w dst
  | .mul, [src] => argReadOk st w src
  | .div, [src] =>
      argReadOk st w src ∧
      ∀ d, archReadWord st w src = .ok d →
        (archTrunc w d).toNat ≠ 0 ∧ (archTrunc w (st.gprs .rdx)).toNat < (archTrunc w d).toNat
  | .idiv, [src] =>
      argReadOk st w src ∧
      ∀ d, archReadWord st w src = .ok d →
        ∃ qr, archIdiv w d (st.gprs .rax) (st.gprs .rdx) = .ok qr
  | .bsr, [dst, src] =>
      argReadOk st w src ∧
      (∀ v, archReadWord st w src = .ok v → (archTrunc w v).toNat ≠ 0) ∧
      argWriteOk st w dst
  | .lzcnt, [dst, src] | .tzcnt, [dst, src] | .popcnt, [dst, src] =>
      argReadOk st w src ∧ argWriteOk st w dst
  | .setcc c, [dst] => (archCondEval st.flags c).isSome = true ∧ argWriteOk st .w8 dst
  | .cmovcc c, [dst, src] =>
      argReadOk st w dst ∧ argReadOk st w src ∧ (archCondEval st.flags c).isSome = true ∧ argWriteOk st w dst
  | .rorx, [dst, src, _] => argReadOk st w src ∧ argWriteOk st w dst
  | .shlx, [dst, src, cnt] | .shrx, [dst, src, cnt] | .sarx, [dst, src, cnt] =>
      argReadOk st w src ∧ argReadOk st w cnt ∧ argWriteOk st w dst
  | .mulx, [dstLo, dstHi, src] =>
      argReadOk st w src ∧ argWriteOk st w dstLo ∧ argWriteOk st w dstHi
  | .movdqu, [dst, src] =>
      if insn.op.form == .RM then vecReadOk st src else vecWriteOk st dst
  | .movd, [dst, src] =>
      if insn.op.form == .RM then argReadOk st .w32 src else argWriteOk st .w32 dst
  | .movq, [dst, src] =>
      if insn.op.form == .RM then argReadOk st .w64 src else argWriteOk st .w64 dst
  | _, _ => True

/-- Residual runtime safety precondition for `emitter_noStuckA1A49_step`:
only canonical user-space RIP/target bounds, W^X disjointness, memory R/W
permissions, partial-op safety (`div`/`idiv`/`bsr`), and defined read flags.
All instruction-class hypotheses (`inTable`, `argsOk`, `InV0`, `1 ≤ len ≤ 15`,
`execOk`) are discharged automatically by `decoded_discharges_insnClass` /
`emitted_discharges_insnClass`. -/
structure ValidMemAndOperandSafe (text : ByteArray) (textBase : Word)
    (st : SpecState) (insn : SpecInsn) : Prop where
  ripUser : isCanonicalUserAddr st.rip = true
  wxDisjoint : ∀ a, textBase.toNat ≤ a.toNat ∧ a.toNat < textBase.toNat + text.size →
    st.mem.writable a = false
  nextUser : isCanonicalUserAddr (st.rip + UInt64.ofNat insn.length) = true
  branchUser : ∀ disp,
    (insn.op.mn = .call ∨ insn.op.mn = .jmp ∨ ∃ c, insn.op.mn = .jcc c) →
    insn.args = [.imm disp] →
    isCanonicalUserAddr (st.rip + UInt64.ofNat insn.length + disp) = true
  retUser : insn.op.mn = .ret →
    isCanonicalUserAddr (st.mem.read64 (st.gprs .rsp)) = true
  memAndOpSafe : opMemAndOperandSafe st insn

/-! ## Direct `archExec` Non-Faulting Proof Under `InsnClassSafe ∧ ValidMemAndOperandSafe` -/

private theorem archReadWord_ok_of_mem {st : SpecState} {w : Width} {arg : Arg}
    (h : argReadOk st w arg) : ∃ v, archReadWord st w arg = .ok v := by
  cases arg with
  | reg r => exact ⟨_, rfl⟩
  | xmm _ => exact ⟨_, rfl⟩
  | imm v => exact ⟨_, rfl⟩
  | mem a =>
      simp only [argReadOk] at h
      simp only [archReadWord, Memory.read?, h, ↓reduceIte, Except.mapError]
      exact ⟨_, rfl⟩

private theorem archWriteWord_ok_of_mem {pre cur : SpecState} {w : Width} {arg : Arg} {v : Word}
    (hperm : cur.mem.writable = pre.mem.writable) (h : argWriteOk pre w arg) :
    ∃ st', archWriteWord pre cur w arg v = .ok st' := by
  cases arg with
  | reg r => exact ⟨archWriteReg cur w r v, rfl⟩
  | xmm _ => exact ⟨cur, rfl⟩
  | imm _ => exact ⟨cur, rfl⟩
  | mem a =>
      simp only [argWriteOk] at h
      have hcur : Memory.rangeAllowed cur.mem.writable (archMemAddr a pre) w.bytes = true := by
        simpa [Memory.rangeAllowed, hperm] using h
      simp only [archWriteWord, Memory.write?, hcur, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩

private theorem archReadVec_ok_of_mem {st : SpecState} {arg : Arg}
    (h : vecReadOk st arg) : ∃ v, archReadVec st arg = .ok v := by
  cases arg with
  | xmm r => exact ⟨_, rfl⟩
  | reg _ => exact ⟨_, rfl⟩
  | imm _ => exact ⟨_, rfl⟩
  | mem a =>
      simp only [vecReadOk] at h
      simp only [archReadVec, Memory.read128?, h, ↓reduceIte, Except.mapError]
      exact ⟨_, rfl⟩

private theorem archWriteVec_ok_of_mem {pre cur : SpecState} {arg : Arg} {v : Vec128}
    (hperm : cur.mem.writable = pre.mem.writable) (h : vecWriteOk pre arg) :
    ∃ st', archWriteVec pre cur arg v = .ok st' := by
  cases arg with
  | xmm r => exact ⟨archWriteXmm cur r v, rfl⟩
  | reg _ => exact ⟨cur, rfl⟩
  | imm _ => exact ⟨cur, rfl⟩
  | mem a =>
      simp only [vecWriteOk] at h
      have hcur : Memory.rangeAllowed cur.mem.writable (archMemAddr a pre) 16 = true := by
        simpa [Memory.rangeAllowed, hperm] using h
      simp only [archWriteVec, Memory.write128?, hcur, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩

private theorem execVecBin_ok {st : SpecState} {next : Word} {args : List Arg}
    {fn : Vec128 → Vec128 → Vec128}
    (hok : slotsAccept (desc ⟨.pxor, .w64, .RM, .w64⟩).slots args = true) :
    ∃ st', execVecBin st next args fn = .ok st' ∧ st'.rip = next := by
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.vecBinDesc, slotsAccept] at hok
  | [a1, a2] =>
      simp only [desc, Table.vecBinDesc, Table.xmmSlot, slotsAccept,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
      obtain ⟨d, rfl⟩ := accept_xmm hok.1
      obtain ⟨s, rfl⟩ := accept_xmm hok.2
      exact ⟨_, rfl, rfl⟩

private theorem execShift_ok {st : SpecState} {w : Width} {form : OpEn} {srcw : Width}
    {mn : Mnemonic} {next : Word} {args : List Arg} {sop : ShiftOp}
    (hs : validRowShape ⟨mn, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (hmn : mn = .shl ∨ mn = .shr ∨ mn = .sar)
    (hmem : opMemAndOperandSafe st ⟨⟨mn, w, form, srcw⟩, args, 0⟩) :
    ∃ st', execShift st next sop w form args = .ok st' ∧ st'.rip = next := by
  have hf : form = .MI ∨ form = .MC := by
    rcases hmn with rfl | rfl | rfl <;>
      simpa [validRowShape, Bool.or_eq_true, beq_iff_eq] using hs
  unfold Op.argsOk at hok
  rcases hf with rfl | rfl
  · have hslots : (desc ⟨mn, w, .MI, srcw⟩).slots = [Table.rmSlot w .readWrite, Table.immSlot .imm8 w] := by
      rcases hmn with rfl | rfl | rfl <;> rfl
    rw [hslots] at hok
    match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok
    | [dst, cnt] =>
        simp only [slotsAccept, Table.immSlot, List.any_cons, List.any_nil, Bool.or_false,
          Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2
        have hpair : argReadOk st w dst ∧ argReadOk st w (.imm imm) ∧ argWriteOk st w dst := by
          rcases hmn with rfl | rfl | rfl <;> exact hmem
        obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hpair.1
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := ⟨(archShiftVal sop w v (archShiftCount w imm)).setWidth 64⟩) rfl hpair.2.2
        exact ⟨{ st' with rip := next, flags := archShiftFlags sop w v (archShiftCount w imm) },
          by simp only [execShift, hv, hst', bind, Except.bind], rfl⟩
  · have hslots : (desc ⟨mn, w, .MC, srcw⟩).slots = [Table.rmSlot w .readWrite] := by
      rcases hmn with rfl | rfl | rfl <;> rfl
    rw [hslots] at hok
    match args with
    | [] | _ :: _ :: _ => simp [slotsAccept] at hok
    | [dst] =>
        have hpair : argReadOk st w dst ∧ argWriteOk st w dst := by
          rcases hmn with rfl | rfl | rfl <;> exact hmem
        obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hpair.1
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := ⟨(archShiftVal sop w v (archShiftCount w (st.gprs .rcx))).setWidth 64⟩) rfl hpair.2
        exact ⟨{ st' with rip := next, flags := archShiftFlags sop w v (archShiftCount w (st.gprs .rcx)) },
          by simp only [execShift, hv, hst', bind, Except.bind], rfl⟩

private theorem execRotate_ok {st : SpecState} {w : Width} {form : OpEn} {srcw : Width}
    {mn : Mnemonic} {next : Word} {args : List Arg} {rop : RotateOp}
    (hs : validRowShape ⟨mn, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (hmn : mn = .rol ∨ mn = .ror)
    (hmem : opMemAndOperandSafe st ⟨⟨mn, w, form, srcw⟩, args, 0⟩) :
    ∃ st', execRotate st next rop w form args = .ok st' ∧ st'.rip = next := by
  have hf : form = .MI ∨ form = .MC := by
    rcases hmn with rfl | rfl <;>
      simpa [validRowShape, Bool.or_eq_true, beq_iff_eq] using hs
  unfold Op.argsOk at hok
  rcases hf with rfl | rfl
  · have hslots : (desc ⟨mn, w, .MI, srcw⟩).slots = [Table.rmSlot w .readWrite, Table.immSlot .imm8 w] := by
      rcases hmn with rfl | rfl <;> rfl
    rw [hslots] at hok
    match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok
    | [dst, cnt] =>
        simp only [slotsAccept, Table.immSlot, List.any_cons, List.any_nil, Bool.or_false,
          Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2
        have hpair : argReadOk st w dst ∧ argReadOk st w (.imm imm) ∧ argWriteOk st w dst := by
          rcases hmn with rfl | rfl <;> exact hmem
        obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hpair.1
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := ⟨(archRotateVal rop w v (archShiftCount w imm)).setWidth 64⟩) rfl hpair.2.2
        exact ⟨{ st' with rip := next, flags := archRotateFlags rop w v (archShiftCount w imm) st.flags },
          by simp only [execRotate, hv, hst', bind, Except.bind], rfl⟩
  · have hslots : (desc ⟨mn, w, .MC, srcw⟩).slots = [Table.rmSlot w .readWrite] := by
      rcases hmn with rfl | rfl <;> rfl
    rw [hslots] at hok
    match args with
    | [] | _ :: _ :: _ => simp [slotsAccept] at hok
    | [dst] =>
        have hpair : argReadOk st w dst ∧ argWriteOk st w dst := by
          rcases hmn with rfl | rfl <;> exact hmem
        obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hpair.1
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := ⟨(archRotateVal rop w v (archShiftCount w (st.gprs .rcx))).setWidth 64⟩) rfl hpair.2
        exact ⟨{ st' with rip := next, flags := archRotateFlags rop w v (archShiftCount w (st.gprs .rcx)) st.flags },
          by simp only [execRotate, hv, hst', bind, Except.bind], rfl⟩

/-- **`archExec_ok_of_validMem`**: directly on the independent `BitVec`
architectural spec `archExec`, any `InsnClassSafe` instruction satisfying
`ValidMemAndOperandSafe` advances without any fault, lands in canonical
user-space RIP, and preserves W^X. -/
private theorem exec_tzcnt_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.tzcnt, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.tzcnt, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.tzcnt, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.tzcntDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨s, hs'⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archTzcnt w (archTrunc w s)) rfl hm.2
      refine ⟨{ st' with
        rip := st.rip + UInt64.ofNat len,
        flags := { carry := some (archTrunc w s == 0),
                   zero := some (archTzcnt w (archTrunc w s) == 0),
                   sign := none, overflow := none } },
        by simp only [archExec, hs', hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_popcnt_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.popcnt, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.popcnt, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.popcnt, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.popcntDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨s, hs'⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archPopcnt (archTrunc w s)) rfl hm.2
      refine ⟨{ st' with
        rip := st.rip + UInt64.ofNat len,
        flags := { carry := some false, zero := some (archTrunc w s == 0),
                   sign := some false, overflow := some false } },
        by simp only [archExec, hs', hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_setcc_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {c : Condition} {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.setcc c, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.setcc c, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.setcc c, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.setccDesc, slotsAccept] at hok
  | [dst] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (w := .w8) (v := if b then 1 else 0) rfl hm.2
      refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
        by simp only [archExec, hb, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_cmovcc_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {c : Condition} {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.cmovcc c, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.cmovcc c, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.cmovcc c, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.cmovDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨d, hd⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨s, hs'⟩ := archReadWord_ok_of_mem hm.2.1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm.2.2.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := if b then s else d) rfl hm.2.2.2
      refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
        by simp only [archExec, hd, hs', hb, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_rorx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.rorx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.rorx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.rorx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.rorxDesc, slotsAccept] at hok
  | [dst, src, a3] =>
      cases a3 with
      | reg _ | xmm _ | mem _ => simp [desc, Table.rorxDesc, Table.immSlot, slotsAccept, ArgKind.accepts] at hok
      | imm imm =>
          simp only [opMemAndOperandSafe] at hm
          obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
          obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := UInt64.ofNat (archRotateVal .ror w v (archShiftCount w imm)).toNat) rfl hm.2
          refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
            by simp only [archExec, hv, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_shlx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.shlx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.shlx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.shlx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.vexShiftDesc, slotsAccept] at hok
  | [dst, src, cnt] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨c, hc⟩ := archReadWord_ok_of_mem hm.2.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := UInt64.ofNat (archShiftVal .shl w v (archShiftCount w c)).toNat) rfl hm.2.2
      refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
        by simp only [archExec, hv, hc, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_shrx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.shrx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.shrx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.shrx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.vexShiftDesc, slotsAccept] at hok
  | [dst, src, cnt] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨c, hc⟩ := archReadWord_ok_of_mem hm.2.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := UInt64.ofNat (archShiftVal .shr w v (archShiftCount w c)).toNat) rfl hm.2.2
      refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
        by simp only [archExec, hv, hc, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_sarx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.sarx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.sarx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.sarx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.vexShiftDesc, slotsAccept] at hok
  | [dst, src, cnt] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨c, hc⟩ := archReadWord_ok_of_mem hm.2.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := UInt64.ofNat (archShiftVal .sar w v (archShiftCount w c)).toNat) rfl hm.2.2
      refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
        by simp only [archExec, hv, hc, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_mulx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.mulx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.mulx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.mulx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.mulxDesc, slotsAccept] at hok
  | [dstLo, dstHi, src] =>
      simp only [desc, Table.mulxDesc, Table.regSlot, Table.rmSlot, slotsAccept,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
      obtain ⟨dlo, rfl⟩ := accept_reg hok.1
      obtain ⟨dhi, rfl⟩ := accept_reg hok.2.1
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨f, hf⟩ := archReadWord_ok_of_mem hm.1
      refine ⟨{ archWriteReg (archWriteReg st w dlo (archUmul w f (st.gprs .rdx)).1) w dhi (archUmul w f (st.gprs .rdx)).2 with
        rip := st.rip + UInt64.ofNat len },
        by simp only [archExec, hf, archWriteWord, bind, Except.bind], hmem.nextUser⟩

private theorem exec_movdqu_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.movdqu, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.movdqu, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movdqu, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movdqu, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
  unfold Op.argsOk at hok
  rcases hs with rfl | rfl
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdquDesc, slotsAccept] at hok
    | [a1, a2] =>
        simp only [desc, Table.movdquDesc, Table.xmmSlot, Table.mem128Slot, slotsAccept,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨d, rfl⟩ := accept_xmm hok.1
        obtain ⟨a, rfl⟩ := accept_mem hok.2
        simp only [opMemAndOperandSafe, beq_self_eq_true, ↓reduceIte] at hm
        obtain ⟨v, hv⟩ := archReadVec_ok_of_mem hm
        refine ⟨{ archWriteXmm st d v with rip := st.rip + UInt64.ofNat len },
          by simp only [archExec, hv, bind, Except.bind], hmem.nextUser⟩
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdquDesc, slotsAccept] at hok
    | [a1, a2] =>
        simp only [desc, Table.movdquDesc, Table.xmmSlot, Table.mem128Slot, slotsAccept,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨a, rfl⟩ := accept_mem hok.1
        obtain ⟨s, rfl⟩ := accept_xmm hok.2
        simp only [opMemAndOperandSafe] at hm
        change vecWriteOk st (.mem a) at hm
        obtain ⟨st', hst'⟩ := archWriteVec_ok_of_mem (v := st.xmms s) rfl hm
        refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
          by simp only [archExec, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_movdqa_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.movdqa, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movdqa, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movdqa, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdqaDesc, slotsAccept] at hok
  | [a1, a2] =>
      simp only [desc, Table.movdqaDesc, Table.xmmSlot, slotsAccept,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
      obtain ⟨d, rfl⟩ := accept_xmm hok.1
      obtain ⟨s, rfl⟩ := accept_xmm hok.2
      exact ⟨{ archWriteXmm st d (st.xmms s) with rip := st.rip + UInt64.ofNat len }, rfl, hmem.nextUser⟩

private theorem exec_aesimc_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.aesimc, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.aesimc, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.aesimc, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.aesImcDesc, slotsAccept] at hok
  | [a1, a2] =>
      simp only [desc, Table.aesImcDesc, Table.xmmSlot, slotsAccept,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
      obtain ⟨d, rfl⟩ := accept_xmm hok.1
      obtain ⟨s, rfl⟩ := accept_xmm hok.2
      exact ⟨{ archWriteXmm st d (archAesInvMixColumns (st.xmms s)) with rip := st.rip + UInt64.ofNat len }, rfl, hmem.nextUser⟩

private theorem exec_xmm_imm_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {mn : Mnemonic} {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hmn : mn = .pslld ∨ mn = .psrld)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨mn, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨mn, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  unfold Op.argsOk at hok
  rcases hmn with rfl | rfl <;>
    (match args with
     | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.vecShift32Desc, slotsAccept] at hok
     | [a1, a2] =>
         simp only [desc, Table.vecShift32Desc, Table.xmmSlot, Table.immSlot, slotsAccept,
           List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
         obtain ⟨d, rfl⟩ := accept_xmm hok.1
         obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2
         exact ⟨_, rfl, hmem.nextUser⟩)

private theorem exec_xmm_xmm_imm_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {mn : Mnemonic} {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hmn : mn = .pshufd ∨ mn = .aeskeygenassist ∨ mn = .pclmulqdq)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨mn, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨mn, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  unfold Op.argsOk at hok
  rcases hmn with rfl | rfl | rfl <;>
    (match args with
     | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
         simp [desc, Table.pshufdDesc, Table.aesKeygenAssistDesc, Table.pclmulqdqDesc, slotsAccept] at hok
     | [a1, a2, a3] =>
         simp only [desc, Table.pshufdDesc, Table.aesKeygenAssistDesc, Table.pclmulqdqDesc,
           Table.xmmSlot, Table.immSlot, slotsAccept,
           List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
         obtain ⟨d, rfl⟩ := accept_xmm hok.1
         obtain ⟨s, rfl⟩ := accept_xmm hok.2.1
         obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2.2
         exact ⟨_, rfl, hmem.nextUser⟩)

private theorem exec_pmovmskb_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pmovmskb, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pmovmskb, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pmovmskb, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.pmovmskbDesc, slotsAccept] at hok
  | [a1, a2] =>
      simp only [desc, Table.pmovmskbDesc, Table.regSlot, Table.xmmSlot, slotsAccept,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
      obtain ⟨d, rfl⟩ := accept_reg hok.1
      obtain ⟨s, rfl⟩ := accept_xmm hok.2
      exact ⟨_, rfl, hmem.nextUser⟩

private theorem exec_movd_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.movd, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.movd, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movd, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movd, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
  unfold Op.argsOk at hok
  rcases hs with rfl | rfl
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdDesc, slotsAccept] at hok
    | [a1, a2] =>
        simp only [desc, Table.movdDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨d, rfl⟩ := accept_xmm hok.1
        simp only [opMemAndOperandSafe, beq_self_eq_true, ↓reduceIte] at hm
        obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm
        refine ⟨{ archWriteXmm st d (BitVec.ofNat 128 (v &&& 0xffffffff).toNat) with rip := st.rip + UInt64.ofNat len },
          by simp only [archExec, hv, bind, Except.bind], hmem.nextUser⟩
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdDesc, slotsAccept] at hok
    | [dst, a2] =>
        simp only [desc, Table.movdDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨s, rfl⟩ := accept_xmm hok.2
        simp only [opMemAndOperandSafe] at hm
        change argWriteOk st .w32 dst at hm
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (w := .w32) (v := UInt64.ofNat (archVecLane32 (st.xmms s) 0).toNat) rfl hm
        refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
          by simp only [archExec, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_movq_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.movq, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.movq, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movq, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movq, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
  unfold Op.argsOk at hok
  rcases hs with rfl | rfl
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movqDesc, slotsAccept] at hok
    | [a1, a2] =>
        simp only [desc, Table.movqDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨d, rfl⟩ := accept_xmm hok.1
        simp only [opMemAndOperandSafe, beq_self_eq_true, ↓reduceIte] at hm
        obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm
        refine ⟨{ archWriteXmm st d (Vec128.ofWords v 0) with rip := st.rip + UInt64.ofNat len },
          by simp only [archExec, hv, bind, Except.bind], hmem.nextUser⟩
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movqDesc, slotsAccept] at hok
    | [dst, a2] =>
        simp only [desc, Table.movqDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨s, rfl⟩ := accept_xmm hok.2
        simp only [opMemAndOperandSafe] at hm
        change argWriteOk st .w64 dst at hm
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (w := .w64) (v := (st.xmms s).lo) rfl hm
        refine ⟨{ st' with rip := st.rip + UInt64.ofNat len },
          by simp only [archExec, hst', bind, Except.bind], hmem.nextUser⟩


private theorem exec_mul_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.mul, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.mul, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.mul, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.umulDesc, slotsAccept] at hok
  | [src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨f, hf⟩ := archReadWord_ok_of_mem hm
      refine ⟨{ archWriteReg (archWriteReg st w .rax (archUmul w f (st.gprs .rax)).1)
          w .rdx (archUmul w f (st.gprs .rax)).2 with
        rip := st.rip + UInt64.ofNat len,
        flags := archUmulFlags (archUmul w f (st.gprs .rax)).2.toNat },
        by simp only [archExec, hf, bind, Except.bind], hmem.nextUser⟩

private theorem exec_div_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.div, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.div, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.div, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.divDesc, slotsAccept] at hok
  | [src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨d, hd⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨hne, hlt⟩ := hm.2 d hd
      have hdiv : archDiv w d (st.gprs .rax) (st.gprs .rdx) =
          .ok (UInt64.ofNat (((archTrunc w (st.gprs .rdx)).toNat * 2 ^ w.bits + (archTrunc w (st.gprs .rax)).toNat) / (archTrunc w d).toNat),
               UInt64.ofNat (((archTrunc w (st.gprs .rdx)).toNat * 2 ^ w.bits + (archTrunc w (st.gprs .rax)).toNat) % (archTrunc w d).toNat)) := by
        unfold archDiv
        have hnotle : ¬ (archTrunc w d).toNat ≤ (archTrunc w (st.gprs .rdx)).toNat := Nat.not_le.mpr hlt
        simp [hne, hnotle]
      refine ⟨{ archWriteReg (archWriteReg st w .rax
          (UInt64.ofNat (((archTrunc w (st.gprs .rdx)).toNat * 2 ^ w.bits + (archTrunc w (st.gprs .rax)).toNat) / (archTrunc w d).toNat)))
          w .rdx
          (UInt64.ofNat (((archTrunc w (st.gprs .rdx)).toNat * 2 ^ w.bits + (archTrunc w (st.gprs .rax)).toNat) % (archTrunc w d).toNat)) with
        rip := st.rip + UInt64.ofNat len,
        flags := {} },
        by simp only [archExec, hd, hdiv, bind, Except.bind], hmem.nextUser⟩

private theorem exec_idiv_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.idiv, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.idiv, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.idiv, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.idivDesc, slotsAccept] at hok
  | [src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨d, hd⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨⟨q, r⟩, hqr⟩ := hm.2 d hd
      refine ⟨{ archWriteReg (archWriteReg st w .rax q) w .rdx r with
        rip := st.rip + UInt64.ofNat len,
        flags := {} },
        by simp only [archExec, hd, hqr, bind, Except.bind], hmem.nextUser⟩

private theorem exec_bsr_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.bsr, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.bsr, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.bsr, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.bsrDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      have hne := hm.2.1 v hv
      have hbsr : archBsr w v = .ok (UInt64.ofNat (archTrunc w v).toNat.log2,
          { carry := none, zero := some false, sign := none, overflow := none }) := by
        unfold archBsr; simp [hne]
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := UInt64.ofNat (archTrunc w v).toNat.log2) rfl hm.2.2
      refine ⟨{ st' with
        rip := st.rip + UInt64.ofNat len,
        flags := { carry := none, zero := some false, sign := none, overflow := none } },
        by simp only [archExec, hv, hbsr, hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_lzcnt_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.lzcnt, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.lzcnt, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.lzcnt, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.lzcntDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨s, hs'⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archLzcnt w (archTrunc w s)) rfl hm.2
      refine ⟨{ st' with
        rip := st.rip + UInt64.ofNat len,
        flags := { carry := some (archTrunc w s == 0),
                   zero := some (archLzcnt w (archTrunc w s) == 0),
                   sign := none, overflow := none } },
        by simp only [archExec, hs', hst', bind, Except.bind], hmem.nextUser⟩

private theorem exec_call_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.call, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.call, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.call, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  simp only [desc, Table.callDesc, Table.relSlot] at hok
  match args with
  | [] | _ :: _ :: _ => simp [slotsAccept] at hok
  | [a1] =>
      cases a1 with
      | reg _ | xmm _ | mem _ => simp [slotsAccept, ArgKind.accepts] at hok
      | imm disp =>
          simp only [opMemAndOperandSafe] at hm
          have hwr : st.mem.write64? (st.gprs .rsp - 8) (st.rip + UInt64.ofNat len) =
              .ok (st.mem.write64 (st.gprs .rsp - 8) (st.rip + UInt64.ofNat len)) := by
            simp only [Memory.write64?, Memory.write?, Width.bytes, hm, ↓reduceIte]; rfl
          simp only [hwr, Except.mapError, bind, Except.bind]
          exact ⟨_, rfl, hmem.branchUser disp (Or.inl rfl) rfl⟩

private theorem exec_jmp_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.jmp, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.jmp, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.jmp, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.jmp, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hform : form = .D32 := by cases form <;> simp [validRowShape] at hs <;> rfl
  subst hform
  unfold Op.argsOk at hok
  simp only [desc, Table.jmpDesc] at hok
  match args with
  | [] => exact ⟨_, rfl, hmem.nextUser⟩
  | [.imm disp] => exact ⟨_, rfl, hmem.branchUser disp (Or.inr (Or.inl rfl)) rfl⟩
  | [.mem _] => exact ⟨_, rfl, hmem.nextUser⟩
  | [.reg _] => exact ⟨_, rfl, hmem.nextUser⟩
  | [.xmm _] => cases w <;> cases srcw <;> simp [slotsAccept, Table.rel8Slot, Table.relSlot, Table.rmSlot, ArgKind.accepts] at hok
  | _ :: _ :: _ => cases w <;> cases srcw <;> simp [slotsAccept] at hok

private theorem exec_jcc_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {c : Condition} {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.jcc c, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.jcc c, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.jcc c, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  simp only [desc, Table.jccDesc] at hok
  match args with
  | [] | _ :: _ :: _ => cases w <;> simp [slotsAccept] at hok
  | [a1] =>
      cases a1 with
      | reg _ | xmm _ | mem _ => cases w <;> simp [slotsAccept, Table.rel8Slot, Table.relSlot, ArgKind.accepts] at hok
      | imm disp =>
          simp only [opMemAndOperandSafe] at hm
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm
          simp only [hb]
          refine ⟨_, rfl, ?_⟩
          cases b
          · exact hmem.nextUser
          · exact hmem.branchUser disp (Or.inr (Or.inr ⟨c, rfl⟩)) rfl

private theorem exec_ret_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.ret, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.ret, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.ret, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  simp only [desc, Table.retDesc] at hok
  match args with
  | _ :: _ => simp [slotsAccept] at hok
  | [] =>
      simp only [opMemAndOperandSafe] at hm
      have hrd : st.mem.read64? (st.gprs .rsp) = .ok (st.mem.read64 (st.gprs .rsp)) := by
        simp only [Memory.read64?, Memory.read?, Width.bytes, hm, ↓reduceIte]; rfl
      simp only [hrd, Except.mapError, bind, Except.bind]
      exact ⟨_, rfl, hmem.retUser rfl⟩

private theorem exec_add_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.add, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.add, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.add, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.add, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.arithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l + r) rfl hm.2.2
  exact ⟨_, by simp only [hl, hr, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_sub_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.sub, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.sub, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.sub, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.sub, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.arithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l - r) rfl hm.2.2
  exact ⟨_, by simp only [hl, hr, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_and_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.and, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.and, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.and, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.and, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.arithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l &&& r) rfl hm.2.2
  exact ⟨_, by simp only [hl, hr, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_or_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.or, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.or, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.or, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.or, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.arithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l ||| r) rfl hm.2.2
  exact ⟨_, by simp only [hl, hr, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_xor_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.xor, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.xor, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.xor, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.xor, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.arithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l ^^^ r) rfl hm.2.2
  exact ⟨_, by simp only [hl, hr, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_cmp_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.cmp, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.cmp, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.cmp, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.cmp, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.arithDesc, slotsAccept] at hok)
  obtain ⟨lhs, rhs, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2
  exact ⟨{ st with rip := st.rip + UInt64.ofNat len, flags := archSubFlags w l r },
    by simp only [hl, hr, bind, Except.bind], hmem.nextUser⟩

private theorem exec_test_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.test, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.test, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.test, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.test, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .MI := by
    simpa [validRowShape, Bool.or_eq_true, beq_iff_eq] using hs
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.testDesc, slotsAccept] at hok)
  obtain ⟨lhs, rhs, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2
  exact ⟨{ st with rip := st.rip + UInt64.ofNat len, flags := archLogicFlags w (l &&& r) },
    by simp only [hl, hr, bind, Except.bind], hmem.nextUser⟩

private theorem exec_adc_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.adc, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.adc, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.adc, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.adc, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.adcDesc, Table.carryArithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.mp hm.2.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l + r + if cf then 1 else 0) rfl hm.2.2.2
  exact ⟨_, by simp only [hl, hr, hcf, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_sbb_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.sbb, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.sbb, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.sbb, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.sbb, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .MI ∨ form = .MI8 := by
    simp only [validRowShape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | ⟨h, _⟩ <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.sbbDesc, Table.carryArithDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
  obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.mp hm.2.2.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l - r - if cf then 1 else 0) rfl hm.2.2.2
  exact ⟨_, by simp only [hl, hr, hcf, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_adcx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.adcx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.adcx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.adcx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.adcxDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
      obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.mp hm.2.2.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l + r + if cf then 1 else 0) rfl hm.2.2.2
      exact ⟨_, by simp only [hl, hr, hcf, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_adox_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.adox, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.adox, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.adox, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.adoxDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
      obtain ⟨ov, hov⟩ := Option.isSome_iff_exists.mp hm.2.2.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l + r + if ov then 1 else 0) rfl hm.2.2.2
      exact ⟨_, by simp only [hl, hr, hov, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_not_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.not, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.not, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.not, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.notDesc, slotsAccept] at hok
  | [dst] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := ~~~v) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_neg_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.neg, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.neg, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.neg, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.negDesc, slotsAccept] at hok
  | [dst] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := 0 - v) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_dec_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.dec, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.dec, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.dec, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.decDesc, slotsAccept] at hok
  | [dst] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := v - 1) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_bswap_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.bswap, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.bswap, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.bswap, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.bswapDesc, slotsAccept] at hok
  | [dst] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archBswap w v) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_shl_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.shl, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.shl, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.shl, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.shl, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  obtain ⟨st', he, hrip⟩ := execShift_ok hs hok (Or.inl rfl) hm
  exact ⟨st', he, hrip ▸ hmem.nextUser⟩

private theorem exec_shr_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.shr, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.shr, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.shr, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.shr, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  obtain ⟨st', he, hrip⟩ := execShift_ok hs hok (Or.inr (Or.inl rfl)) hm
  exact ⟨st', he, hrip ▸ hmem.nextUser⟩

private theorem exec_sar_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.sar, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.sar, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.sar, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.sar, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  obtain ⟨st', he, hrip⟩ := execShift_ok hs hok (Or.inr (Or.inr rfl)) hm
  exact ⟨st', he, hrip ▸ hmem.nextUser⟩

private theorem exec_rol_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.rol, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.rol, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.rol, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.rol, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  obtain ⟨st', he, hrip⟩ := execRotate_ok hs hok (Or.inl rfl) hm
  exact ⟨st', he, hrip ▸ hmem.nextUser⟩

private theorem exec_ror_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.ror, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.ror, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.ror, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.ror, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  obtain ⟨st', he, hrip⟩ := execRotate_ok hs hok (Or.inr rfl) hm
  exact ⟨st', he, hrip ▸ hmem.nextUser⟩

private theorem exec_mov_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.mov, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.mov, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.mov, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.mov, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  have hf : form = .MR ∨ form = .RM ∨ form = .OI ∨ form = .MI := by
    simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | h <;> simp [h]
  have htwo : ∃ a b, args = [a, b] := by
    unfold Op.argsOk at hok
    rcases hf with rfl | rfl | rfl | rfl <;>
      (match args with | [a, b] => exact ⟨a, b, rfl⟩ | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movDesc, slotsAccept] at hok)
  obtain ⟨dst, src, rfl⟩ := htwo
  simp only [opMemAndOperandSafe] at hm
  obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
  obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := v) rfl hm.2
  exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_movzx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.movzx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movzx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movzx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movzxDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archTrunc srcw v) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_movsx_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.movsx, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movsx, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movsx, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movsxDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archSignExt srcw v) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_movsxd_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.movsxd, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.movsxd, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.movsxd, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movsxdDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archSignExt .w32 v) rfl hm.2
      exact ⟨_, by simp only [hv, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_lea_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.lea, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.lea, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.lea, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.leaDesc, slotsAccept] at hok
  | [dst, src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := archArgAddr st src) rfl hm
      exact ⟨_, by simp only [hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_cdq_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.cdq, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.cdq, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.cdq, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | _ :: _ => simp [desc, Table.cdqDesc, slotsAccept] at hok
  | [] => exact ⟨_, rfl, hmem.nextUser⟩

private theorem exec_cqo_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.cqo, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.cqo, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.cqo, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | _ :: _ => simp [desc, Table.cqoDesc, slotsAccept] at hok
  | [] => exact ⟨_, rfl, hmem.nextUser⟩

private theorem exec_push_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.push, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.push, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.push, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.pushDesc, slotsAccept] at hok
  | [src] =>
      simp only [opMemAndOperandSafe] at hm
      obtain ⟨v, hv⟩ := archReadWord_ok_of_mem hm.1
      have hwr : st.mem.write64? (st.gprs .rsp - 8) v =
          .ok (st.mem.write64 (st.gprs .rsp - 8) v) := by
        simp only [Memory.write64?, Memory.write?, Width.bytes, hm.2, ↓reduceIte]; rfl
      exact ⟨_, by simp only [hv, hwr, Except.mapError, bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_pop_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pop, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pop, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pop, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  unfold Op.argsOk at hok
  match args with
  | [] | _ :: _ :: _ => simp [desc, Table.popDesc, slotsAccept] at hok
  | [dst] =>
      simp only [opMemAndOperandSafe] at hm
      have hrd : st.mem.read64? (st.gprs .rsp) = .ok (st.mem.read64 (st.gprs .rsp)) := by
        simp only [Memory.read64?, Memory.read?, Width.bytes, hm.1, ↓reduceIte]; rfl
      have hperm : (archWriteReg st .w64 .rsp (st.gprs .rsp + 8)).mem.writable = st.mem.writable := rfl
      obtain ⟨st', hst'⟩ := @archWriteWord_ok_of_mem st (archWriteReg st .w64 .rsp (st.gprs .rsp + 8))
        .w64 dst (st.mem.read64 (st.gprs .rsp)) hperm hm.2
      exact ⟨_, by simp only [hrd, hst', Except.mapError, bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem exec_imul_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hs : validRowShape ⟨.imul, w, form, srcw⟩ = true)
    (hok : Op.argsOk ⟨.imul, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.imul, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.imul, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hm := hmem.memAndOpSafe
  unfold archExec
  dsimp only
  simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
  unfold Op.argsOk at hok
  rcases hs with (rfl | rfl) | rfl
  · match args with
    | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.imulDesc, slotsAccept] at hok
    | [dst, src] =>
        simp only [opMemAndOperandSafe] at hm
        obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
        obtain ⟨r, hr⟩ := archReadWord_ok_of_mem hm.2.1
        obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l * r) rfl hm.2.2
        exact ⟨_, by simp only [hl, hr, hst', bind, Except.bind]; rfl, hmem.nextUser⟩
  · match args with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.imulDesc, slotsAccept] at hok
    | [dst, src, a3] =>
        cases a3 with
        | reg _ | xmm _ | mem _ =>
            cases w <;> simp [desc, Table.imulDesc, Table.immSlot, Table.fullImm, Table.ImmKind.argKind, slotsAccept, ArgKind.accepts] at hok
        | imm imm =>
            simp only [opMemAndOperandSafe] at hm
            obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
            obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l * imm) rfl hm.2
            exact ⟨_, by simp only [hl, hst', bind, Except.bind]; rfl, hmem.nextUser⟩
  · match args with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.imulDesc, slotsAccept] at hok
    | [dst, src, a3] =>
        cases a3 with
        | reg _ | xmm _ | mem _ =>
            simp [desc, Table.imulDesc, Table.immSlot, slotsAccept, ArgKind.accepts] at hok
        | imm imm =>
            simp only [opMemAndOperandSafe] at hm
            obtain ⟨l, hl⟩ := archReadWord_ok_of_mem hm.1
            obtain ⟨st', hst'⟩ := archWriteWord_ok_of_mem (v := l * imm) rfl hm.2
            exact ⟨_, by simp only [hl, hst', bind, Except.bind]; rfl, hmem.nextUser⟩

private theorem vecBinDesc_slots (op : UInt8) (mn : String) (f : Vec128 → Vec128 → Vec128) :
    (Table.vecBinDesc op mn f).slots = [Table.xmmSlot .readWrite, Table.xmmSlot .read] := rfl

private theorem pshufbDesc_slots :
    Table.pshufbDesc.slots = [Table.xmmSlot .readWrite, Table.xmmSlot .read] := rfl

private theorem aesBinDesc_slots (op : UInt8) (mn : String) (f : Vec128 → Vec128 → Vec128) :
    (Table.aesBinDesc op mn f).slots = [Table.xmmSlot .readWrite, Table.xmmSlot .read] := rfl

private theorem execVecBin_ok_of_slots {st : SpecState} {next : Word} {args : List Arg}
    {fn : Vec128 → Vec128 → Vec128}
    (hok : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true) :
    ∃ st', execVecBin st next args fn = .ok st' ∧ st'.rip = next :=
  execVecBin_ok hok

private theorem exec_pxor_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pxor, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pxor, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pxor, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := (· ^^^ ·)) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_por_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.por, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.por, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.por, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := (· ||| ·)) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_pand_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pand, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pand, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pand, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := (· &&& ·)) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_paddb_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.paddb, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.paddb, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.paddb, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecAdd8) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_paddd_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.paddd, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.paddd, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.paddd, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecAdd32) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_paddq_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.paddq, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.paddq, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.paddq, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecAdd64) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_psubb_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.psubb, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.psubb, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.psubb, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecSub8) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_psubd_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.psubd, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.psubd, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.psubd, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecSub32) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_punpckldq_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.punpckldq, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.punpckldq, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.punpckldq, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecUnpackLo32) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_punpckhdq_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.punpckhdq, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.punpckhdq, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.punpckhdq, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecUnpackHi32) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_pcmpeqb_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pcmpeqb, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pcmpeqb, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pcmpeqb, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecEq8) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_pcmpeqd_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pcmpeqd, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pcmpeqd, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pcmpeqd, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [vecBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecEq32) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_pshufb_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.pshufb, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.pshufb, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.pshufb, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [pshufbDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archVecShufB) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_aesenc_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.aesenc, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.aesenc, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.aesenc, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [aesBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archAesEnc) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_aesenclast_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.aesenclast, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.aesenclast, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.aesenclast, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [aesBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archAesEncLast) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_aesdec_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.aesdec, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.aesdec, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.aesdec, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [aesBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archAesDec) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

private theorem exec_aesdeclast_ok {text : ByteArray} {textBase : Word} {st : SpecState}
    {w : Width} {form : OpEn} {srcw : Width} {args : List Arg} {len : Nat}
    (hok : Op.argsOk ⟨.aesdeclast, w, form, srcw⟩ args = true)
    (hmem : ValidMemAndOperandSafe text textBase st ⟨⟨.aesdeclast, w, form, srcw⟩, args, len⟩) :
    ∃ st', archExec ⟨⟨.aesdeclast, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hslots : slotsAccept [Table.xmmSlot .readWrite, Table.xmmSlot .read] args = true := by
    unfold Op.argsOk at hok; unfold desc at hok; dsimp only at hok; rw [aesBinDesc_slots] at hok; exact hok
  obtain ⟨st', he, hrip⟩ := execVecBin_ok_of_slots (st := st) (next := st.rip + UInt64.ofNat len) (fn := archAesDecLast) hslots
  refine ⟨st', ?_, hrip ▸ hmem.nextUser⟩
  simp only [archExec]; exact he

theorem archExec_ok_of_validMem {text : ByteArray} {textBase : Word}
    {st : SpecState} {insn : SpecInsn}
    (hcls : InsnClassSafe insn)
    (hmem : ValidMemAndOperandSafe text textBase st insn) :
    ∃ st', archExec insn st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true ∧
      (∀ a, textBase.toNat ≤ a.toNat ∧ a.toNat < textBase.toNat + text.size →
        st'.mem.writable a = false) := by
  cases insn with
  | mk o args len =>
    cases o with
    | mk mn w form srcw =>
      have hrow := hcls.inTable
      have hok := hcls.argsOk
      have hs := row_shape hrow
      have hm := hmem.memAndOpSafe
      suffices hcore : ∃ st', archExec ⟨⟨mn, w, form, srcw⟩, args, len⟩ st = .ok st' ∧
          isCanonicalUserAddr st'.rip = true by
        obtain ⟨st', he, hrip⟩ := hcore
        refine ⟨st', he, hrip, ?_⟩
        intro a ha
        have hf := specExec_frame he
        rw [hf.2.1]
        exact hmem.wxDisjoint a ha
      cases mn with
      | call => exact exec_call_ok hok hmem
      | jmp => exact exec_jmp_ok hs hok hmem
      | jcc c => exact exec_jcc_ok hok hmem
      | ret => exact exec_ret_ok hok hmem
      | add => exact exec_add_ok hs hok hmem
      | sub => exact exec_sub_ok hs hok hmem
      | and => exact exec_and_ok hs hok hmem
      | or => exact exec_or_ok hs hok hmem
      | xor => exact exec_xor_ok hs hok hmem
      | cmp => exact exec_cmp_ok hs hok hmem
      | test => exact exec_test_ok hs hok hmem
      | adc => exact exec_adc_ok hs hok hmem
      | sbb => exact exec_sbb_ok hs hok hmem
      | adcx => exact exec_adcx_ok hok hmem
      | adox => exact exec_adox_ok hok hmem
      | not => exact exec_not_ok hok hmem
      | neg => exact exec_neg_ok hok hmem
      | dec => exact exec_dec_ok hok hmem
      | bswap => exact exec_bswap_ok hok hmem
      | shl => exact exec_shl_ok hs hok hmem
      | shr => exact exec_shr_ok hs hok hmem
      | sar => exact exec_sar_ok hs hok hmem
      | rol => exact exec_rol_ok hs hok hmem
      | ror => exact exec_ror_ok hs hok hmem
      | mov => exact exec_mov_ok hs hok hmem
      | movzx => exact exec_movzx_ok hok hmem
      | movsx => exact exec_movsx_ok hok hmem
      | movsxd => exact exec_movsxd_ok hok hmem
      | lea => exact exec_lea_ok hok hmem
      | cdq => exact exec_cdq_ok hok hmem
      | cqo => exact exec_cqo_ok hok hmem
      | push => exact exec_push_ok hok hmem
      | pop => exact exec_pop_ok hok hmem
      | imul => exact exec_imul_ok hs hok hmem
      | mul => exact exec_mul_ok hok hmem
      | div => exact exec_div_ok hok hmem
      | idiv => exact exec_idiv_ok hok hmem
      | bsr => exact exec_bsr_ok hok hmem
      | lzcnt => exact exec_lzcnt_ok hok hmem
      | tzcnt => exact exec_tzcnt_ok hok hmem
      | popcnt => exact exec_popcnt_ok hok hmem
      | setcc _ => exact exec_setcc_ok hok hmem
      | cmovcc _ => exact exec_cmovcc_ok hok hmem
      | rorx => exact exec_rorx_ok hok hmem
      | shlx => exact exec_shlx_ok hok hmem
      | shrx => exact exec_shrx_ok hok hmem
      | sarx => exact exec_sarx_ok hok hmem
      | mulx => exact exec_mulx_ok hok hmem
      | movdqu => exact exec_movdqu_ok hs hok hmem
      | movdqa => exact exec_movdqa_ok hok hmem
      | pxor => exact exec_pxor_ok hok hmem
      | por => exact exec_por_ok hok hmem
      | pand => exact exec_pand_ok hok hmem
      | paddb => exact exec_paddb_ok hok hmem
      | paddd => exact exec_paddd_ok hok hmem
      | paddq => exact exec_paddq_ok hok hmem
      | psubb => exact exec_psubb_ok hok hmem
      | psubd => exact exec_psubd_ok hok hmem
      | punpckldq => exact exec_punpckldq_ok hok hmem
      | punpckhdq => exact exec_punpckhdq_ok hok hmem
      | pcmpeqb => exact exec_pcmpeqb_ok hok hmem
      | pcmpeqd => exact exec_pcmpeqd_ok hok hmem
      | pshufb => exact exec_pshufb_ok hok hmem
      | aesenc => exact exec_aesenc_ok hok hmem
      | aesenclast => exact exec_aesenclast_ok hok hmem
      | aesdec => exact exec_aesdec_ok hok hmem
      | aesdeclast => exact exec_aesdeclast_ok hok hmem
      | aesimc => exact exec_aesimc_ok hok hmem
      | pslld => exact exec_xmm_imm_ok (Or.inl rfl) hok hmem
      | psrld => exact exec_xmm_imm_ok (Or.inr rfl) hok hmem
      | pshufd => exact exec_xmm_xmm_imm_ok (Or.inl rfl) hok hmem
      | aeskeygenassist => exact exec_xmm_xmm_imm_ok (Or.inr (Or.inl rfl)) hok hmem
      | pclmulqdq => exact exec_xmm_xmm_imm_ok (Or.inr (Or.inr rfl)) hok hmem
      | pmovmskb => exact exec_pmovmskb_ok hok hmem
      | movd => exact exec_movd_ok hs hok hmem
      | movq => exact exec_movq_ok hs hok hmem

/-- **`emitter_noStuckA1A49_step`**: if `st` decodes cleanly and satisfies only
the runtime `ValidMemAndOperandSafe` predicate (ZERO `inTable`, `argsOk`, `InV0`,
`lenBounds`, or `execOk` hypotheses!), all instruction-class preconditions are
discharged automatically by `decoded_discharges_insnClass` and `specStepCanonical`
advances without fault. -/
theorem emitter_noStuckA1A49_step {text : ByteArray} {textBase : Word}
    {st : SpecState} {dec : Decode.Decoded} {sb : SiliconBoundary}
    (_hsb : sb.holds)
    (hdec : Decode.decodeAt text (st.rip - textBase).toNat = some dec)
    (hmem : ValidMemAndOperandSafe text textBase st (SpecInsn.ofDecoded dec)) :
    ∃ st', specStepCanonical text textBase st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  have hcls := decoded_discharges_insnClass hdec
  obtain ⟨st', hex, hpostUser, _⟩ := archExec_ok_of_validMem hcls hmem
  have hflat : specStep text textBase st = .ok st' := by
    simp only [specStep, hdec, hex]
  exact ⟨st', specStepCanonical_eq_of_canonical (isCanonicalAddr_of_user hmem.ripUser)
    hflat (isCanonicalAddr_of_user hpostUser), hpostUser⟩

/-- Inductive multi-step safety invariant for an `IxCC`-emitted trace containing
**only** `Decode.decodeAt` and runtime `ValidMemAndOperandSafe` hypotheses
(zero `inTable`, `argsOk`, `InV0`, `lenBounds`, or `execOk` assumptions). -/
inductive AdmittedEmitterTrace (text : ByteArray) (textBase : Word) :
    Nat → SpecState → Prop where
  | done {st : SpecState} (huser : isCanonicalUserAddr st.rip = true) :
      AdmittedEmitterTrace text textBase 0 st
  | step {fuel : Nat} {st st' : SpecState} {dec : Decode.Decoded}
      (hdec : Decode.decodeAt text (st.rip - textBase).toNat = some dec)
      (hmem : ValidMemAndOperandSafe text textBase st (SpecInsn.ofDecoded dec))
      (hnext : specStep text textBase st = .ok st')
      (hrest : AdmittedEmitterTrace text textBase fuel st') :
      AdmittedEmitterTrace text textBase (fuel + 1) st

/-- **`emitter_noStuckA1A49_run`**: multi-step `NoStuckA1A49` discharge over
any `AdmittedEmitterTrace`, leaving only runtime `ValidMemAndOperandSafe` and
the explicit `SiliconBoundary` (`A44`–`A49`). -/
theorem emitter_noStuckA1A49_run {text : ByteArray} {textBase : Word}
    {fuel : Nat} {st : SpecState} {sb : SiliconBoundary}
    (hsb : sb.holds) (hadm : AdmittedEmitterTrace text textBase fuel st) :
    ∃ st', specRunCanonical text textBase fuel st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  induction hadm with
  | done huser =>
      exact ⟨_, by simp [specRunCanonical, isCanonicalAddr_of_user huser], huser⟩
  | @step _ st0 _ _ hdec hmem hnext _hrest ih =>
      obtain ⟨st1, hcan1, _⟩ := emitter_noStuckA1A49_step hsb hdec hmem
      have hflat1 : specStep text textBase st0 = .ok st1 := by
        simp [specStepCanonical, isCanonicalAddr_of_user hmem.ripUser] at hcan1
        cases hf : specStep text textBase st0 with
        | error f => simp [hf] at hcan1
        | ok x =>
            simp only [hf] at hcan1
            split at hcan1
            · cases hcan1; rfl
            · cases hcan1
      rw [hnext] at hflat1
      cases hflat1
      obtain ⟨st', hrun, huser'⟩ := ih
      exact ⟨st', by simp [specRunCanonical, hcan1, hrun], huser'⟩

/-! ## Backwards-Compatible Commit 1 `StepSafe` / `AdmittedTrace` Interface -/

/-- Static memory-access admissibility for every byte range an instruction reads/writes. -/
def accessesAllowed (perm : Word → Bool) (acs : List Access) : Bool :=
  acs.all fun ac => Memory.rangeAllowed perm ac.address ac.bytes

/-- Per-instruction safety precondition (Commit 1 interface preserved verbatim). -/
structure StepSafe (text : ByteArray) (textBase : Word) (st : SpecState) (insn : SpecInsn) : Prop where
  inTable : insn.op ∈ Op.rows
  argsOk : insn.op.argsOk insn.args = true
  ripUser : isCanonicalUserAddr st.rip = true
  wxDisjoint : ∀ a, textBase.toNat ≤ a.toNat ∧ a.toNat < textBase.toNat + text.size →
    st.mem.writable a = false
  nextUser : isCanonicalUserAddr (st.rip + UInt64.ofNat insn.length) = true
  controlTargetOk : ∀ disp,
    (insn.op.mn = .call ∨ insn.op.mn = .jmp ∨ ∃ c, insn.op.mn = .jcc c) →
    insn.args = [.imm disp] →
    isCanonicalUserAddr (st.rip + UInt64.ofNat insn.length + disp) = true
  stackPushOk : insn.op.mn = .call →
    Memory.rangeAllowed st.mem.writable (st.gprs .rsp - 8) 8 = true
  retOk : insn.op.mn = .ret →
    Memory.rangeAllowed st.mem.readable (st.gprs .rsp) 8 = true ∧
    isCanonicalUserAddr (st.mem.read64 (st.gprs .rsp)) = true
  execOk : (∀ disp, insn.op.mn = .call → insn.args ≠ [.imm disp]) →
           (∀ disp, insn.op.mn = .jmp → insn.args ≠ [.imm disp]) →
           (∀ c disp, insn.op.mn = .jcc c → insn.args ≠ [.imm disp]) →
           (insn.op.mn = .ret → insn.args ≠ []) →
           ∃ core' flags', insn.op.exec insn.args st.toByte.core st.flags = .ok (core', flags')
  semSafeJcc : ∀ c disp, insn.op.mn = .jcc c → insn.args = [.imm disp] →
    (desc insn.op).safe ⟨[disp], st.flags.restrict (desc insn.op).flagsIn⟩ = true

/-- Static safety of a non-control scalar/vector row derived from `Op.safe_ok`. -/
theorem scalar_sem_no_fault {o : Op} {input : SemIn} (hsafe : (desc o).safe input = true) :
    ∃ out, (desc o).sem input = .ok out :=
  Op.safe_ok o input hsafe

/-- **`noStuckA1A49_exec`**: Commit 1 interface proved via `specExec_eq_byteExecute`
and `specExec_frame`. -/
theorem noStuckA1A49_exec {text : ByteArray} {textBase : Word} {st : SpecState}
    {insn : SpecInsn} {sb : SiliconBoundary}
    (_hsb : sb.holds) (hsafe : StepSafe text textBase st insn) :
    ∃ st', specExec insn st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true ∧
      (∀ a, textBase.toNat ≤ a.toNat ∧ a.toNat < textBase.toNat + text.size →
        st'.mem.writable a = false) := by
  have hbridge := specExec_eq_byteExecute insn.toDecoded st.toByte
    (by simpa [SpecInsn.ofDecoded_toDecoded] using And.intro hsafe.inTable hsafe.argsOk)
  simp only [SpecInsn.ofDecoded_toDecoded, SpecState.ofByte_toByte] at hbridge
  have hex_ok : ∃ st', specExec insn st = .ok st' ∧ isCanonicalUserAddr st'.rip = true := by
    rw [hbridge]
    have hnonctrl :
        (∀ disp, insn.op.mn = .call → insn.args ≠ [.imm disp]) →
        (∀ disp, insn.op.mn = .jmp → insn.args ≠ [.imm disp]) →
        (∀ c disp, insn.op.mn = .jcc c → insn.args ≠ [.imm disp]) →
        (insn.op.mn = .ret → insn.args ≠ []) →
        ∃ st' : SpecState, (match ByteEval.execute insn.toDecoded st.toByte with
          | Except.ok bs' => Except.ok (SpecState.ofByte bs')
          | Except.error bf => Except.error (SpecFault.ofByte bf)) = Except.ok st' ∧
          isCanonicalUserAddr st'.rip = true := by
      intro hc hj hjc hr
      obtain ⟨c', f', he⟩ := hsafe.execOk hc hj hjc hr
      have hne : ByteEval.execute insn.toDecoded st.toByte =
          .ok { core := c', rip := st.rip + UInt64.ofNat insn.length, flags := f' } := by
        have hfb : st.toByte.flags = st.flags := rfl
        unfold ByteEval.execute SpecInsn.toDecoded; dsimp only
        rw [hfb]
        split
        · rename_i d hmn harg; exact absurd harg (hc d hmn)
        · rename_i d hmn harg; exact absurd harg (hj d hmn)
        · rename_i c d hmn harg; exact absurd harg (hjc c d hmn)
        · rename_i hmn harg; exact absurd harg (hr hmn)
        · simp only [he, bind, Except.bind, pure, Except.pure, Except.mapError]; rfl
      exact ⟨SpecState.ofByte { core := c', rip := st.rip + UInt64.ofNat insn.length, flags := f' },
        by simp only [hne], hsafe.nextUser⟩
    by_cases hcall : insn.op.mn = .call ∧ ∃ d, insn.args = [.imm d]
    · obtain ⟨hmn, d, hargs⟩ := hcall
      have hw := hsafe.stackPushOk hmn
      have hwr : st.mem.write64? (st.gprs .rsp - 8) (st.rip + UInt64.ofNat insn.length) =
          .ok (st.mem.write64 (st.gprs .rsp - 8) (st.rip + UInt64.ofNat insn.length)) := by
        simp only [Memory.write64?, Memory.write?, Width.bytes, hw, ↓reduceIte]; rfl
      let c1 : Core := Core.mk
        (st.toByte.core.setReg .rsp (st.gprs .rsp - 8)).registers
        (st.mem.write64 (st.gprs .rsp - 8) (st.rip + UInt64.ofNat insn.length))
        st.toByte.core.xmms
        st.toByte.core.zmms
      let s1 : SpecState := SpecState.ofByte (ByteEval.State.mk c1 (st.rip + UInt64.ofNat insn.length + d) st.flags)
      refine ⟨s1, ?_, hsafe.controlTargetOk d (Or.inl hmn) hargs⟩
      simp [ByteEval.execute, SpecInsn.toDecoded, hmn, hargs, SpecState.toByte, Core.readReg, hwr,
        bind, Except.bind, pure, Except.pure, Except.mapError]; rfl
    · by_cases hjmp : insn.op.mn = .jmp ∧ ∃ d, insn.args = [.imm d]
      · obtain ⟨hmn, d, hargs⟩ := hjmp
        refine ⟨SpecState.ofByte { st.toByte with rip := st.rip + UInt64.ofNat insn.length + d },
          ?_, hsafe.controlTargetOk d (Or.inr (Or.inl hmn)) hargs⟩
        simp [ByteEval.execute, SpecInsn.toDecoded, hmn, hargs, SpecState.toByte,
          pure, Except.pure]
      · by_cases hjcc : ∃ c d, insn.op.mn = .jcc c ∧ insn.args = [.imm d]
        · obtain ⟨c, d, hmn, hargs⟩ := hjcc
          obtain ⟨out, hout⟩ := Op.safe_ok insn.op _ (hsafe.semSafeJcc c d hmn hargs)
          refine ⟨SpecState.ofByte { st.toByte with
              rip := if out.taken == some true
                then st.rip + UInt64.ofNat insn.length + d
                else st.rip + UInt64.ofNat insn.length }, ?_, ?_⟩
          · simp [ByteEval.execute, SpecInsn.toDecoded, hmn, hargs, SpecState.toByte, hout,
              bind, Except.bind, pure, Except.pure, Except.mapError]
          · change isCanonicalUserAddr (if out.taken == some true
              then st.rip + UInt64.ofNat insn.length + d
              else st.rip + UInt64.ofNat insn.length) = true
            split
            · exact hsafe.controlTargetOk d (Or.inr (Or.inr ⟨c, hmn⟩)) hargs
            · exact hsafe.nextUser
        · by_cases hret : insn.op.mn = .ret ∧ insn.args = []
          · obtain ⟨hmn, hargs⟩ := hret
            obtain ⟨hread, hretUser⟩ := hsafe.retOk hmn
            have hrd : st.mem.read64? (st.gprs .rsp) = .ok (st.mem.read64 (st.gprs .rsp)) := by
              simp only [Memory.read64?, Memory.read?, Width.bytes, hread, ↓reduceIte]; rfl
            let s1 : SpecState := SpecState.ofByte (ByteEval.State.mk
              (st.toByte.core.setReg .rsp (st.gprs .rsp + 8))
              (st.mem.read64 (st.gprs .rsp))
              st.flags)
            refine ⟨s1, ?_, hretUser⟩
            simp [ByteEval.execute, SpecInsn.toDecoded, hmn, hargs, SpecState.toByte, Core.readReg, hrd,
              bind, Except.bind, pure, Except.pure, Except.mapError]; rfl
          · exact hnonctrl
              (fun d hc ha => hcall ⟨hc, d, ha⟩)
              (fun d hj ha => hjmp ⟨hj, d, ha⟩)
              (fun c d hj ha => hjcc ⟨c, d, hj, ha⟩)
              (fun hr ha => hret ⟨hr, ha⟩)
  obtain ⟨st', he, hpostUser⟩ := hex_ok
  refine ⟨st', he, hpostUser, ?_⟩
  intro a ha
  have hf := specExec_frame he
  rw [hf.2.1]
  exact hsafe.wxDisjoint a ha

/-- **`noStuckA1A49_step`** (Commit 1 interface preserved verbatim). -/
theorem noStuckA1A49_step {text : ByteArray} {textBase : Word} {st : SpecState}
    {dec : Decode.Decoded} {sb : SiliconBoundary}
    (hsb : sb.holds)
    (hdec : Decode.decodeAt text (st.rip - textBase).toNat = some dec)
    (hsafe : StepSafe text textBase st (SpecInsn.ofDecoded dec)) :
    ∃ st', specStepCanonical text textBase st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  obtain ⟨st', hex, hpostUser, _⟩ := noStuckA1A49_exec hsb hsafe
  have hflat : specStep text textBase st = .ok st' := by
    simp [specStep, hdec, hex]
  exact ⟨st', specStepCanonical_eq_of_canonical (isCanonicalAddr_of_user hsafe.ripUser)
    hflat (isCanonicalAddr_of_user hpostUser), hpostUser⟩

/-- Inductive multi-step safety invariant (Commit 1 interface preserved verbatim). -/
inductive AdmittedTrace (text : ByteArray) (textBase : Word) :
    Nat → SpecState → Prop where
  | done {st : SpecState} (huser : isCanonicalUserAddr st.rip = true) :
      AdmittedTrace text textBase 0 st
  | step {fuel : Nat} {st st' : SpecState} {dec : Decode.Decoded}
      (hdec : Decode.decodeAt text (st.rip - textBase).toNat = some dec)
      (hsafe : StepSafe text textBase st (SpecInsn.ofDecoded dec))
      (hnext : specStep text textBase st = .ok st')
      (hrest : AdmittedTrace text textBase fuel st') :
      AdmittedTrace text textBase (fuel + 1) st

/-- **`noStuckA1A49_run`** (Commit 1 interface preserved verbatim). -/
theorem noStuckA1A49_run {text : ByteArray} {textBase : Word} {fuel : Nat}
    {st : SpecState} {sb : SiliconBoundary}
    (hsb : sb.holds) (hadm : AdmittedTrace text textBase fuel st) :
    ∃ st', specRunCanonical text textBase fuel st = .ok st' ∧
      isCanonicalUserAddr st'.rip = true := by
  induction hadm with
  | done huser =>
      exact ⟨_, by simp [specRunCanonical, isCanonicalAddr_of_user huser], huser⟩
  | @step _ st0 _ _ hdec hsafe hnext _hrest ih =>
      obtain ⟨st1, hcan1, _⟩ := noStuckA1A49_step hsb hdec hsafe
      have hflat1 : specStep text textBase st0 = .ok st1 := by
        simp [specStepCanonical, isCanonicalAddr_of_user hsafe.ripUser] at hcan1
        cases hf : specStep text textBase st0 with
        | error f => simp [hf] at hcan1
        | ok x =>
            simp only [hf] at hcan1
            split at hcan1
            · cases hcan1; rfl
            · cases hcan1
      rw [hnext] at hflat1
      cases hflat1
      obtain ⟨st', hrun, huser'⟩ := ih
      exact ⟨st', by simp [specRunCanonical, hcan1, hrun], huser'⟩

/-! ## Axiom Fences -/

/-- info: 'IxCC.X86.Spec.op_rows_no_privileged' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.X86.Spec.op_rows_no_privileged

/-- info: 'IxCC.X86.Spec.dischargedCount_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.X86.Spec.dischargedCount_eq

/-- info: 'IxCC.X86.Spec.emitted_discharges_insnClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.emitted_discharges_insnClass

/-- info: 'IxCC.X86.Spec.decoded_discharges_insnClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.decoded_discharges_insnClass

/-- info: 'IxCC.X86.Spec.encodeRows_discharges_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.encodeRows_discharges_all

/-- info: 'IxCC.X86.Spec.archExec_ok_of_validMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.archExec_ok_of_validMem

/-- info: 'IxCC.X86.Spec.emitter_noStuckA1A49_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.emitter_noStuckA1A49_step

/-- info: 'IxCC.X86.Spec.emitter_noStuckA1A49_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.emitter_noStuckA1A49_run

/-- info: 'IxCC.X86.Spec.noStuckA1A49_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.noStuckA1A49_step

/-- info: 'IxCC.X86.Spec.noStuckA1A49_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.noStuckA1A49_run

end IxCC.X86.Spec
