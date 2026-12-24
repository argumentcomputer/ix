import IxCC.X86.Exe.Cells.Proof.Data
import IxCC.X86.Exe.Plain.Proof.Div

/-! # The cells shell's blocks, layout facts and step lemmas

The block-level stepping primitives for the cells shell (`X86.Exe.Cells.shell`, 103 blocks).

**Any checked shell.** `ShellAt` is a shell checked at its place in a file (`Shell.Valid`) with
the file inside the address space; `ShellAt.addr P b j` is the address of instruction `j` of block
`b`. The step lemmas (`ShellAt.step_ok`, `ShellAt.run_cmpI`, …) are stated for any `ShellAt`, so
a fragment of blocks generated for any numbering (`Cells.renderBlocks`) is proved once, for every
shell that contains it (`RenderAt`).

**The cells shell.** `cellsAt ce` is the cells shell of a checked cells executable. Its blocks
0 to 47 are `--exe`'s (`X86.Exe.shell`) except blocks 6, 7, 9 and 12 (`cells_block_exe`, so
`Plain.PB`'s literal statements of those blocks apply); those four and blocks 48 to 76 are stated
here (`CB`); the render blocks are `renderBlocks B.render0` (`cells_renderAt`). Since four blocks
encode to other sizes than `--exe`'s, every later block sits at another address: block addresses
are `cellsAt ce`'s, never `Plain.paddr`'s. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (exec_umul64 exec_div64 exec_div128 exec_add64_mr add64_carry_test)
open IxCC.X86.Encode (instructionOperation execute_linear)
open IxCC.X86.Exe.Shell (blockOffset instrOffset)

/-! ## Any checked shell -/

/-- A shell checked at offset `origin` of the file `image` (whose exports are `ex`), the file
inside the address space. -/
structure ShellAt where
  prog : Shell.Program
  image : ByteArray
  origin : Nat
  ex : String → Option Nat
  valid : Shell.Valid prog image origin ex
  fit : fileBase + image.size < 2 ^ 64

namespace ShellAt

variable (P : ShellAt)

/-- The address of instruction `j` of block `b`. -/
def addr (b j : Nat) : Word :=
  UInt64.ofNat (fileBase + (P.origin + blockOffset P.prog b + instrOffset (blockAt P.prog b) j))

theorem addr_zero (b : Nat) :
    P.addr b 0 = UInt64.ofNat (fileBase + (P.origin + blockOffset P.prog b)) := by
  simp [addr, instrOffset_zero]

theorem get {b : Nat} (hb : b < P.prog.blocks.size) : P.prog.blocks[b]? = some (blockAt P.prog b) :=
  blocks_get hb

variable {P}

theorem step_ok {b j : Nat} (hb : b < P.prog.blocks.size) {i : X86.Instr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t)
    {s : ByteEval.State} (hrip : s.rip = P.addr b j) {core : Core} {fl : ByteEval.Flags}
    (hex : ByteEval.execute ⟨instructionOperation i, Shell.Instr.size (.instr i)⟩ s =
      .ok ⟨core, s.rip + UInt64.ofNat (Shell.Instr.size (.instr i)), fl⟩) :
    ByteEval.step P.image fetchBase s = .ok ⟨core, P.addr b (j + 1), fl⟩ :=
  P.valid.step_ok P.fit (P.get hb) hi hnc hrip hex

theorem step_fault {b j : Nat} (hb : b < P.prog.blocks.size) {i : X86.Instr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t)
    {s : ByteEval.State} (hrip : s.rip = P.addr b j) {f : MemoryFault}
    (hex : ByteEval.execute ⟨instructionOperation i, Shell.Instr.size (.instr i)⟩ s = .error (.memory f)) :
    ByteEval.step P.image fetchBase s = .error (.memory f) :=
  P.valid.step_fault P.fit (P.get hb) hi hnc hrip hex

theorem run_branch {b : Nat} (hb : b < P.prog.blocks.size) {o : Op} {args : List Arg}
    {cond : Condition} {yes no : BlockId}
    (hterm : (blockAt P.prog b).terminator = .branch o args cond yes no .rel32)
    {s : ByteEval.State} (hrip : s.rip = P.addr b (blockAt P.prog b).instructions.size)
    {core : Core} {fl : ByteEval.Flags} {taken : Bool}
    (hex : ByteEval.execute ⟨.op o args, (Encode.encodeOp o args).size⟩ s =
      .ok ⟨core, s.rip + UInt64.ofNat (Encode.encodeOp o args).size, fl⟩)
    (htest : fl.test cond = some taken) :
    ByteEval.run P.image fetchBase (if taken then 2 else 3) s =
      .ok ⟨core, P.addr (if taken then yes else no).toNat 0, fl⟩ := by
  rw [addr_zero]
  exact P.valid.run_branch P.fit (P.get hb) hterm hrip hex htest

theorem step_jump {b : Nat} (hb : b < P.prog.blocks.size) {t : BlockId}
    (hterm : (blockAt P.prog b).terminator = .jump t) {s : ByteEval.State}
    (hrip : s.rip = P.addr b (blockAt P.prog b).instructions.size) :
    ByteEval.step P.image fetchBase s = .ok { s with rip := P.addr t.toNat 0 } := by
  rw [addr_zero]
  exact P.valid.step_jump P.fit (P.get hb) hterm hrip

/-- A jump to block `t` given as a number below `2 ^ 32`. -/
theorem step_jmp {b : Nat} (hb : b < P.prog.blocks.size) {t : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.jmp t) (ht : t < 2 ^ 32) {s : ByteEval.State}
    (hrip : s.rip = P.addr b (blockAt P.prog b).instructions.size) :
    ByteEval.step P.image fetchBase s = .ok { s with rip := P.addr t 0 } := by
  rw [step_jump hb hterm hrip, UInt32.toNat_ofNat_of_lt' ht]

theorem step_ret {b : Nat} (hb : b < P.prog.blocks.size) (hterm : (blockAt P.prog b).terminator = .ret)
    {s : ByteEval.State} (hrip : s.rip = P.addr b (blockAt P.prog b).instructions.size) :
    ByteEval.step P.image fetchBase s =
      match s.core.memory.read64? (s.core.readReg .rsp) with
      | .error fault => .error (.memory fault)
      | .ok target => .ok { s with core := s.core.setReg .rsp (s.core.readReg .rsp + 8), rip := target } :=
  P.valid.step_ret P.fit (P.get hb) hterm hrip

theorem step_call {b j : Nat} (hb : b < P.prog.blocks.size) {t : BlockId}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.call t)))
    {s : ByteEval.State} (hrip : s.rip = P.addr b j) :
    ByteEval.step P.image fetchBase s =
      match s.core.memory.write64? (s.core.readReg .rsp - 8) (P.addr b (j + 1)) with
      | .error fault => .error (.memory fault)
      | .ok memory => .ok {
          core := { s.core.setReg .rsp (s.core.readReg .rsp - 8) with memory }
          rip := P.addr t.toNat 0, flags := s.flags } := by
  rw [addr_zero]
  exact P.valid.step_call P.fit (P.get hb) hi hrip

theorem callsTo {b j : Nat} (hb : b < P.prog.blocks.size) {name : String}
    (hi : (blockAt P.prog b).instructions[j]? = some (.callExport name))
    {s : ByteEval.State} (hrip : s.rip = P.addr b j) :
    ∃ t, P.ex name = some t ∧ CallsTo P.image s (UInt64.ofNat (fileBase + t)) :=
  P.valid.callsTo P.fit (P.get hb) hi hrip

theorem syscall_at {b j : Nat} (hb : b < P.prog.blocks.size)
    (hi : (blockAt P.prog b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = P.addr b j) :
    Decode.decodeAt P.image (s.rip - fetchBase).toNat = none ∧ syscallAt P.image s.rip ∧
      s.rip + 2 = P.addr b (j + 1) :=
  P.valid.syscall_at P.fit (P.get hb) hi hrip

/-- An instruction's address lies in the file. -/
theorem addr_in {b j : Nat} (hb : b < P.prog.blocks.size) {i : X86.Instr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t) :
    (P.addr b j).toNat = fileBase + (P.origin + blockOffset P.prog b + instrOffset (blockAt P.prog b) j) ∧
      fileBase + (P.origin + blockOffset P.prog b + instrOffset (blockAt P.prog b) j) <
        fileBase + P.image.size := by
  have hm := P.valid.instr b _ (P.get hb) j _ hi
  have hm' : Stream.decodes P.image
      (P.origin + blockOffset P.prog b + instrOffset (blockAt P.prog b) j) (instructionOperation i)
        (Shell.Instr.size (.instr i)) = true := by
    cases i with
    | call t => exact absurd rfl (hnc t)
    | _ => simp only [Shell.instrMatches, Bool.and_eq_true] at hm; exact hm.2
  have := decodeAt_lt (decodes_some hm')
  have hfit := P.fit
  have hsize : UInt64.size = 18446744073709551616 := rfl
  refine ⟨UInt64.toNat_ofNat_of_lt' (by omega), by omega⟩

/-! ### Common instructions -/

theorem step_movI {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mI r v)) (core : Core) (fl : ByteEval.Flags) :
    ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.setReg r (UInt64.ofNat v), P.addr b (j + 1), fl⟩ :=
  step_ok hb (i := Instr.mov .w64 r (.imm (UInt64.ofNat v))) hi (by intro t h; cases h) rfl (exec_mov _ _ _ _)

theorem step_movR {b j : Nat} (hb : b < P.prog.blocks.size) {d s : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mR d s)) (core : Core) (fl : ByteEval.Flags) :
    ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.setReg d (core.readReg s), P.addr b (j + 1), fl⟩ :=
  step_ok hb (i := Instr.mov .w64 d (.reg s)) hi (by intro t h; cases h) rfl (exec_mov _ _ _ _)

theorem step_lea {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.lea r a))) (core : Core) (fl : ByteEval.Flags) :
    ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.setReg r (a.eval core), P.addr b (j + 1), fl⟩ :=
  step_ok hb (i := Instr.lea r a) hi (by intro t h; cases h) rfl (exec_lea _ _ _ _)

theorem step_alu {b j : Nat} (hb : b < P.prog.blocks.size) {op : AluOp} {w : Width} {r : GPR} {src : AluSource}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.alu op w r src))) (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.writeReg w r (op.eval (core.readReg r) (src.eval core)), P.addr b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_alu ⟨core, P.addr b j, fl⟩ op w r src (Shell.Instr.size (.instr (Instr.alu op w r src)))
  ⟨fl', step_ok hb hi (by intro t h; cases src <;> cases h) rfl hx⟩

theorem step_shr {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.shrI r v)) (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.setReg r ⟨(ShiftOp.shr.apply .w64 (core.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩,
        P.addr b (j + 1), fl'⟩ :=
  ⟨_, step_ok hb (s := ⟨core, P.addr b j, fl⟩)
    (i := .op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat v)]) hi
    (by intro t h; cases h) rfl (exec_shr _ _ _ _)⟩

/-- `shl r, 8`. -/
theorem exec_shl8 (s : ByteEval.State) (r : GPR) (len : Nat) :
    ∃ fl, ByteEval.execute
        ⟨instructionOperation (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat 8)]), len⟩ s =
      .ok ⟨s.core.setReg r (s.core.readReg r <<< 8), s.rip + UInt64.ofNat len, fl⟩ := by
  rw [instructionOperation, execute_linear rfl]
  have hstep : ∃ fl', ({ mn := .shl, w := .w64, form := .MI } : Op).exec [.reg r, .imm (UInt64.ofNat 8)]
      s.core s.flags = .ok (s.core.setReg r (s.core.readReg r <<< 8), fl') := ⟨_, rfl⟩
  obtain ⟨fl', hstep⟩ := hstep
  rw [hstep]
  exact ⟨fl', rfl⟩

theorem step_shl8 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? =
      some (.instr (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat 8)])))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.setReg r (core.readReg r <<< 8), P.addr b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_shl8 ⟨core, P.addr b j, fl⟩ r
    (Shell.Instr.size (.instr (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat 8)])))
  ⟨fl', step_ok hb hi (by intro t h; cases h) rfl hx⟩

theorem step_umul64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.op (Op.mulM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags) :
    let prod := (core.readReg r).toNat * (core.readReg .rax).toNat
    ∃ fl', ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨(core.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx (UInt64.ofNat (prod / 2 ^ 64)),
        P.addr b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_umul64 ⟨core, P.addr b j, fl⟩ r (Shell.Instr.size (.instr (.op (Op.mulM .w64) [.reg r])))
  ⟨fl', step_ok hb (s := ⟨core, P.addr b j, fl⟩) (i := .op (Op.mulM .w64) [.reg r]) hi
    (by intro t h; cases h) rfl hx⟩

theorem step_div64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags) (hhi : core.readReg .rdx = 0) (hd : 0 < (core.readReg r).toNat) :
    ∃ fl', ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨(core.setReg .rax (UInt64.ofNat ((core.readReg .rax).toNat / (core.readReg r).toNat))).setReg
          .rdx (UInt64.ofNat ((core.readReg .rax).toNat % (core.readReg r).toNat)),
        P.addr b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_div64 ⟨core, P.addr b j, fl⟩ r (Shell.Instr.size (.instr (.op (Op.divM .w64) [.reg r]))) hhi hd
  ⟨fl', step_ok hb (s := ⟨core, P.addr b j, fl⟩) (i := .op (Op.divM .w64) [.reg r]) hi
    (by intro t h; cases h) rfl hx⟩

/-- `div r` of the 128-bit `rdx:rax` while `rdx < r`. -/
theorem step_div128 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags) (hhi : (core.readReg .rdx).toNat < (core.readReg r).toNat) :
    let d := (core.readReg .rdx).toNat * 2 ^ 64 + (core.readReg .rax).toNat
    ∃ fl', ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
      .ok ⟨(core.setReg .rax (UInt64.ofNat (d / (core.readReg r).toNat))).setReg
          .rdx (UInt64.ofNat (d % (core.readReg r).toNat)), P.addr b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_div128 ⟨core, P.addr b j, fl⟩ r (Shell.Instr.size (.instr (.op (Op.divM .w64) [.reg r]))) hhi
  ⟨fl', step_ok hb (s := ⟨core, P.addr b j, fl⟩) (i := .op (Op.divM .w64) [.reg r]) hi
    (by intro t h; cases h) rfl hx⟩

theorem step_load64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld r a)) (core : Core) (fl : ByteEval.Flags) :
    (∃ v, core.memory.read64? (a.eval core) = .ok v ∧
      ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .ok ⟨core.setReg r v, P.addr b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_load64 ⟨core, P.addr b j, fl⟩ r a (Shell.Instr.size (SB.ld r a))
  cases hr : core.memory.read64? (a.eval core) with
  | ok v =>
    rw [hr] at hx
    exact .inl ⟨v, rfl, step_ok hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hr] at hx
    exact .inr ⟨f, step_fault hb hi (by intro t h; cases h) rfl hx⟩

/-- A load whose read is known. -/
theorem step_load64_ok {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld r a)) (core : Core) (fl : ByteEval.Flags)
    {v : Word} (hv : core.memory.read64? (a.eval core) = .ok v) :
    ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .ok ⟨core.setReg r v, P.addr b (j + 1), fl⟩ := by
  rcases step_load64 hb hi core fl with ⟨v', hv', h⟩ | ⟨f, h⟩
  · rw [hv] at hv'; cases hv'; exact h
  · have hx := exec_load64 ⟨core, P.addr b j, fl⟩ r a (Shell.Instr.size (SB.ld r a))
    rw [hv] at hx
    rw [step_ok hb hi (by intro t h; cases h) rfl hx] at h
    cases h

theorem step_load8 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld8 r a)) (core : Core) (fl : ByteEval.Flags) :
    (∃ v, core.memory.read? .w8 (a.eval core) = .ok v ∧
      ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ =
        .ok ⟨core.setReg r (Width.w8.truncate v), P.addr b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_load8 ⟨core, P.addr b j, fl⟩ r a (Shell.Instr.size (SB.ld8 r a))
  cases hr : core.memory.read? .w8 (a.eval core) with
  | ok v =>
    rw [hr] at hx
    exact .inl ⟨v, rfl, step_ok hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hr] at hx
    exact .inr ⟨f, step_fault hb hi (by intro t h; cases h) rfl hx⟩

theorem step_store64 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st a r)) (core : Core) (fl : ByteEval.Flags) :
    (∃ m, core.memory.write64? (a.eval core) (core.readReg r) = .ok m ∧
      ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .ok ⟨{ core with memory := m }, P.addr b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_store64 ⟨core, P.addr b j, fl⟩ a r (Shell.Instr.size (SB.st a r))
  cases hw : core.memory.write64? (a.eval core) (core.readReg r) with
  | ok m =>
    rw [hw] at hx
    exact .inl ⟨m, rfl, step_ok hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hw] at hx
    exact .inr ⟨f, step_fault hb hi (by intro t h; cases h) rfl hx⟩

/-- A store whose write is known. -/
theorem step_store64_ok {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st a r)) (core : Core) (fl : ByteEval.Flags)
    {m : Memory} (hm : core.memory.write64? (a.eval core) (core.readReg r) = .ok m) :
    ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .ok ⟨{ core with memory := m }, P.addr b (j + 1), fl⟩ := by
  have hx := exec_store64 ⟨core, P.addr b j, fl⟩ a r (Shell.Instr.size (SB.st a r))
  rw [hm] at hx
  exact step_ok hb hi (by intro t h; cases h) rfl hx

theorem step_store8 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st8 a r)) (core : Core) (fl : ByteEval.Flags) :
    (∃ m, core.memory.write? .w8 (a.eval core) (core.readReg r) = .ok m ∧
      ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .ok ⟨{ core with memory := m }, P.addr b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_store8 ⟨core, P.addr b j, fl⟩ a r (Shell.Instr.size (SB.st8 a r))
  cases hw : core.memory.write? .w8 (a.eval core) (core.readReg r) with
  | ok m =>
    rw [hw] at hx
    exact .inl ⟨m, rfl, step_ok hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hw] at hx
    exact .inr ⟨f, step_fault hb hi (by intro t h; cases h) rfl hx⟩

/-- A byte store whose write is known. -/
theorem step_store8_ok {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st8 a r)) (core : Core) (fl : ByteEval.Flags)
    {m : Memory} (hm : core.memory.write? .w8 (a.eval core) (core.readReg r) = .ok m) :
    ByteEval.step P.image fetchBase ⟨core, P.addr b j, fl⟩ = .ok ⟨{ core with memory := m }, P.addr b (j + 1), fl⟩ := by
  have hx := exec_store8 ⟨core, P.addr b j, fl⟩ a r (Shell.Instr.size (SB.st8 a r))
  rw [hm] at hx
  exact step_ok hb hi (by intro t h; cases h) rfl hx

/-! ### Terminators -/

private theorem run_target {taken : Bool} {t f : Nat} (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    (if taken then UInt32.ofNat t else UInt32.ofNat f).toNat = if taken then t else f := by
  cases taken
  · exact UInt32.toNat_ofNat_of_lt' hf
  · exact UInt32.toNat_ofNat_of_lt' ht

theorem run_ifNz {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool} (htk : (core.readReg r != 0) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    ∃ fl', ByteEval.run P.image fetchBase (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core, P.addr (if taken then t else f) 0, fl'⟩ := by
  have h := run_branch hb (o := { mn := .test, w := .w64, form := .MR })
    (args := [.reg r, .reg r]) (cond := .ne) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, P.addr b j, fl⟩) (by rw [hsz]) (exec_test _ _ _ _)
    (taken := taken) (by rw [test_ne_self, htk])
  rw [run_target ht hf] at h
  exact ⟨_, h⟩

theorem run_cmpI {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    ∃ fl', ByteEval.run P.image fetchBase (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core, P.addr (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
  have h := run_branch hb (o := cmp.row.1) (args := cmp.row.2) (cond := c)
    (yes := UInt32.ofNat t) (no := UInt32.ofNat f) hterm (s := ⟨core, P.addr b j, fl⟩)
    (by rw [hsz]) (exec_compare cmp _ _) (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  rw [run_target ht hf] at h
  exact ⟨_, h⟩

theorem run_cmpR {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    ∃ fl', ByteEval.run P.image fetchBase (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core, P.addr (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .reg s }
  have h := run_branch hb (o := cmp.row.1) (args := cmp.row.2) (cond := c)
    (yes := UInt32.ofNat t) (no := UInt32.ofNat f) hterm (s := ⟨core, P.addr b j, fl⟩)
    (by rw [hsz]) (exec_compare cmp _ _) (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  rw [run_target ht hf] at h
  exact ⟨_, h⟩

/-- `add d, s` and branch on its carry: `d := d + s`, taken exactly on unsigned overflow. -/
theorem run_addCarry {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {d s : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator =
      .branch { mn := .add, w := .w64, form := .MR } [.reg d, .reg s] .unsignedLt (UInt32.ofNat t) (UInt32.ofNat f))
    (core : Core) (fl : ByteEval.Flags)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    let taken := decide (2 ^ 64 ≤ (core.readReg d).toNat + (core.readReg s).toNat)
    ∃ fl', ByteEval.run P.image fetchBase (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩ =
      .ok ⟨core.setReg d (core.readReg d + core.readReg s), P.addr (if taken then t else f) 0, fl'⟩ := by
  have h := run_branch hb (o := { mn := .add, w := .w64, form := .MR }) (args := [.reg d, .reg s])
    (cond := .unsignedLt) (yes := UInt32.ofNat t) (no := UInt32.ofNat f) hterm (s := ⟨core, P.addr b j, fl⟩)
    (by rw [hsz]) (exec_add64_mr _ _ _ _) (add64_carry_test _ _)
  rw [run_target ht hf] at h
  exact ⟨_, h⟩

end ShellAt

theorem holds_eq (a b : Word) : Condition.holds .eq .w64 a b = (a == b) := by
  simp [Condition.holds]

theorem holds_ne (a b : Word) : Condition.holds .ne .w64 a b = (a != b) := by
  simp [Condition.holds]

theorem holds_unsignedGt (a b : Word) : Condition.holds .unsignedGt .w64 a b = decide (b.toNat < a.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

theorem holds_unsignedGe (a b : Word) : Condition.holds .unsignedGe .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp [Condition.holds, UInt64.le_iff_toNat_le]

theorem holds_unsignedLt (a b : Word) : Condition.holds .unsignedLt .w64 a b = decide (a.toNat < b.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

/-! ## The render blocks, for any numbering -/

/-- Render block `i` (the default block past the last). -/
def renderBlock (base : Nat) (t : RenderTargets) (R E i : Nat) : Shell.Block :=
  ((renderBlocks base t R E)[i]?).getD default

theorem renderBlocks_size (base : Nat) (t : RenderTargets) (R E : Nat) :
    (renderBlocks base t R E).size = RB.count := rfl

/-- The shell `P` holds the render blocks from block `base` on. -/
def RenderAt (P : ShellAt) (base : Nat) (t : RenderTargets) (R E : Nat) : Prop :=
  base + RB.count ≤ P.prog.blocks.size ∧
    ∀ i < RB.count, blockAt P.prog (base + i) = renderBlock base t R E i

/-! Public names for the cells shell's builders. -/

namespace CB

abbrev atIdx (b : GPR) (disp : Nat) (idx : IndexReg) (sc : Scale) : MemAddr :=
  { base := some b, index := some idx, scale := sc, displacement := UInt32.ofNat disp }
abbrev lea (d : GPR) (a : MemAddr) : Shell.Instr := .instr (Instr.lea d a)
abbrev mulM (r : GPR) : Shell.Instr := .instr (.op (Op.mulM .w64) [.reg r])
abbrev divM (r : GPR) : Shell.Instr := .instr (.op (Op.divM .w64) [.reg r])
abbrev shl8 (r : GPR) : Shell.Instr :=
  .instr (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat 8)])
abbrev callB (b : Nat) : Shell.Instr := .instr (.call (UInt32.ofNat b))
abbrev addC (d s : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .add, w := .w64, form := .MR } [.reg d, .reg s] .unsignedLt (UInt32.ofNat t) (UInt32.ofNat f)

end CB

open SB CB

section Render
variable (base : Nat) (t : RenderTargets) (R E : Nat)

theorem render_big0 : renderBlock base t R E RB.big0 =
    ⟨#[mR .r8 .rdx, mI .rax (R + 16)], cmpR .r8 .rax .unsignedLt t.notValue (base + RB.big1)⟩ := rfl
theorem render_big1 : renderBlock base t R E RB.big1 =
    ⟨#[mI .rax (E - 24)], cmpR .r8 .rax .unsignedGt t.notValue (base + RB.big2)⟩ := rfl
theorem render_big2 : renderBlock base t R E RB.big2 =
    ⟨#[ld .rax (at_ .r8), mR .rcx .rax, andI .rcx 0xFF], cmpI .rcx 0 .ne t.notValue (base + RB.big3)⟩ := rfl
theorem render_big3 : renderBlock base t R E RB.big3 =
    ⟨#[mR .rcx .rax, shrI .rcx 16, andI .rcx 0xFFFF],
      cmpI .rcx X86.ELFRodata.tagLimbArray .ne t.notValue (base + RB.big4)⟩ := rfl
theorem render_big4 : renderBlock base t R E RB.big4 =
    ⟨#[ld .r9 (at_ .r8 8), ld .rax (at_ .r8 16)], cmpR .r9 .rax .unsignedGt t.notValue (base + RB.big5)⟩ := rfl
theorem render_big5 : renderBlock base t R E RB.big5 =
    ⟨#[mI .rax (E - 24), subR .rax .r8, shrI .rax 3], cmpR .r9 .rax .unsignedGt t.notValue (base + RB.big6)⟩ := rfl
theorem render_big6 : renderBlock base t R E RB.big6 =
    ⟨#[], cmpI .r9 0 .eq t.notValue (base + RB.big7)⟩ := rfl
theorem render_big7 : renderBlock base t R E RB.big7 =
    ⟨#[], cmpI .r9 1 .eq (base + RB.big8) (base + RB.big9)⟩ := rfl
theorem render_big8 : renderBlock base t R E RB.big8 =
    ⟨#[ld .rax (at_ .r8 24)], cmpI .rax 0 .signedGe t.notValue (base + RB.room)⟩ := rfl
theorem render_big9 : renderBlock base t R E RB.big9 =
    ⟨#[ld .rax (atIdx .r8 16 .r9 .eight)], ifNz .rax (base + RB.room) t.notValue⟩ := rfl
theorem render_room : renderBlock base t R E RB.room =
    ⟨#[lea .rcx (atIdx .r9 0 .r9 .four), addR .rcx .rcx, addR .rcx .rcx, addI .rcx 64,
        lea .rdx (atIdx .r8 24 .r9 .eight), mI .rax E, subR .rax .rdx],
      cmpR .rax .rcx .unsignedGe (base + RB.above) (base + RB.below0)⟩ := rfl
theorem render_above : renderBlock base t R E RB.above = ⟨#[mI .rbx E], jmp (base + RB.start)⟩ := rfl
theorem render_below0 : renderBlock base t R E RB.below0 =
    ⟨#[mR .rax .r8, mI .rdx R, subR .rax .rdx], cmpR .rax .rcx .unsignedGe (base + RB.below) t.heap⟩ := rfl
theorem render_below : renderBlock base t R E RB.below = ⟨#[mR .rbx .r8], jmp (base + RB.start)⟩ := rfl
theorem render_start : renderBlock base t R E RB.start =
    ⟨#[mR .rsi .rbx, subI .rsi 1, mI .rax 10, st8 (at_ .rsi) .rax, mI .r10 chunkBase],
      jmp (base + RB.divOuter)⟩ := rfl
theorem render_divOuter : renderBlock base t R E RB.divOuter =
    ⟨#[mI .rdx 0, mR .rcx .r9], jmp (base + RB.divInner)⟩ := rfl
theorem render_divInner : renderBlock base t R E RB.divInner =
    ⟨#[], cmpI .rcx 0 .eq (base + RB.strip) (base + RB.divStep)⟩ := rfl
theorem render_divStep : renderBlock base t R E RB.divStep =
    ⟨#[subI .rcx 1, ld .rax (atIdx .r8 24 .rcx .eight), divM .r10, st (atIdx .r8 24 .rcx .eight) .rax],
      jmp (base + RB.divInner)⟩ := rfl
theorem render_strip : renderBlock base t R E RB.strip =
    ⟨#[], cmpI .r9 0 .eq (base + RB.lastInit) (base + RB.strip1)⟩ := rfl
theorem render_strip1 : renderBlock base t R E RB.strip1 =
    ⟨#[ld .rax (atIdx .r8 16 .r9 .eight)], ifNz .rax (base + RB.padInit) (base + RB.strip2)⟩ := rfl
theorem render_strip2 : renderBlock base t R E RB.strip2 = ⟨#[subI .r9 1], jmp (base + RB.strip)⟩ := rfl
theorem render_padInit : renderBlock base t R E RB.padInit =
    ⟨#[mR .rax .rdx, mI .r11 19, mI .rcx 10], jmp (base + RB.padDigit)⟩ := rfl
theorem render_padDigit : renderBlock base t R E RB.padDigit =
    ⟨#[mI .rdx 0, divM .rcx, addI .rdx 48, subI .rsi 1, st8 (at_ .rsi) .rdx, subI .r11 1],
      ifNz .r11 (base + RB.padDigit) (base + RB.divOuter)⟩ := rfl
theorem render_lastInit : renderBlock base t R E RB.lastInit =
    ⟨#[mR .rax .rdx, mI .rcx 10], jmp (base + RB.lastDigit)⟩ := rfl
theorem render_lastDigit : renderBlock base t R E RB.lastDigit =
    ⟨#[mI .rdx 0, divM .rcx, addI .rdx 48, subI .rsi 1, st8 (at_ .rsi) .rdx],
      ifNz .rax (base + RB.lastDigit) (base + RB.output)⟩ := rfl
theorem render_output : renderBlock base t R E RB.output =
    ⟨#[mR .rdx .rbx, subR .rdx .rsi, mI .rdi 1, callB t.write, mI .rdi 0], jmp t.exit⟩ := rfl

end Render

/-! ## Checked cells executables -/

/-- The file's bytes. -/
abbrev CertifiedFor.bytes {f : Frame} {input : X86.Exe.Input} (ce : CertifiedFor f input) : ByteArray :=
  ce.checked.bytes

/-- The file's plan. -/
abbrev CertifiedFor.plan {f : Frame} {input : X86.Exe.Input} (ce : CertifiedFor f input) : Plan :=
  ce.checked.plan

/-- Key numerical and slice facts of a checked cells executable. -/
structure CellsFileFacts {input : X86.Exe.Input} (ce : Certified input) : Prop where
  arity : input.arity ≤ 5
  resultOk : resultKindOk input.result = true
  layoutCheck : input.layout.check = true
  size : ce.bytes.size = ce.plan.placement.fileSize
  below : fileBase + ce.plan.placement.fileSize ≤ dataBase
  textEnd : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ ce.plan.placement.dataOffset
  dataEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.plan.placement.shellOffset
  text : ∃ parsed, ELFRead.parse input.object = some parsed ∧
    parsed.text.size = ce.plan.placement.textSize ∧
    ∀ i < ce.plan.placement.textSize, ce.bytes[ce.plan.placement.textOffset + i]? = parsed.text[i]?
  data : (dataBytes input.arity (fileBase + ce.plan.placement.dataOffset)).size = ce.plan.placement.dataSize ∧
    ∀ i < ce.plan.placement.dataSize,
      ce.bytes[ce.plan.placement.dataOffset + i]? =
        (dataBytes input.arity (fileBase + ce.plan.placement.dataOffset))[i]?
  stackArea : 0 < input.layout.stackArea
  regionEnd : input.layout.regionStart + input.layout.regionArea ≤ 2 ^ 47
  regionSize : 0 < input.layout.regionArea

theorem cellsFileFacts {input : X86.Exe.Input} (ce : Certified input) : CellsFileFacts ce := by
  obtain ⟨parts, _, hpf, hf⟩ := ce.checked.valid
  have hp := planFor_facts hpf
  have hseg := hp.segments
  have happ := hp.apart
  simp only [frame, Layout.segments, segmentsOk, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hseg
  simp only [frame, Layout.segments, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, apart, Bool.or_eq_true, decide_eq_true_eq] at happ
  obtain ⟨parsed, hparse, htext⟩ := hf.text
  obtain ⟨_, htsize, htext⟩ := slice_getElem? htext
  obtain ⟨_, hdsize, hdata⟩ := slice_getElem? hf.data
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have h1a : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ ce.plan.placement.rodataOffset := by
    rw [hp.rodataOffset]; unfold rodataOffsetFor
    split
    · exact le_alignUp _ 0x1000 (by decide)
    · exact Nat.le_refl _
  have h1b : ce.plan.placement.rodataOffset + ce.plan.placement.rodataSize ≤ ce.plan.placement.dataOffset := by
    rw [hp.dataOffset]; unfold dataOffsetFor
    split
    · exact le_alignUp _ 0x1000 (by decide)
    · exact le_alignUp _ 8 (by decide)
  have h1 : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ ce.plan.placement.dataOffset := by omega
  have h2 := le_alignUp (ce.plan.placement.dataOffset + ce.plan.placement.dataSize) 16 (by decide)
  rw [← hp.shellOffset] at h2
  refine ⟨ce.arityOk, ce.resultOk, ce.layoutOk, hf.size, ?_, h1, h2, ⟨parsed, hparse, htsize, htext⟩,
    ⟨hdsize, hdata⟩, by omega, by omega, by omega⟩
  rcases happ.1 with h | h <;> omega

theorem cellsLayout_numbers {input : X86.Exe.Input} (ce : Certified input) :
    let L := input.layout
    256 ≤ L.stackArea ∧
    L.stack + 256 ≤ L.stackArea ∧
    L.stackTop = dataBase + L.stackArea - 256 ∧
    L.shellTop = dataBase + L.stackArea ∧
    L.regionStart = dataBase + L.stackArea + 0x1000 ∧
    L.region ≤ L.regionArea ∧
    L.regionStart + L.regionArea ≤ 2 ^ 47 ∧
    8192 ≤ L.stack ∧ 4096 ≤ L.region ∧ 64 ≤ L.budget ∧ L.budget = L.stack - 4096 := by
  have ff := cellsFileFacts ce
  have hL := ff.layoutCheck
  simp only [Layout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨_, hs⟩, hr⟩, _⟩ := hL
  have hsa : input.layout.stack + 256 ≤ input.layout.stackArea := by
    simp only [Layout.stackArea, pageAlign, scratch]; omega
  have hra : input.layout.region ≤ input.layout.regionArea := by
    simp only [Layout.regionArea, pageAlign]; omega
  refine ⟨by omega, hsa, rfl, rfl, rfl, hra, ff.regionEnd, hs, hr, ?_, rfl⟩
  simp only [Layout.budget, stackReserve]; omega

theorem cells_file_fit {input : X86.Exe.Input} (ce : Certified input) :
    fileBase + ce.bytes.size < 2 ^ 64 := by
  have ff := cellsFileFacts ce
  have hd : dataBase = 268435456 := rfl
  rw [ff.size]
  have := ff.below
  omega

/-- The `Spec` of `ce`'s shell. -/
abbrev cellsSpec {input : X86.Exe.Input} (ce : Certified input) : Spec :=
  { arity := input.arity, result := input.result, root := input.root, layout := input.layout,
    data := fileBase + ce.plan.placement.dataOffset }

/-- The cells shell of `ce`, checked in its file. -/
def cellsAt {input : X86.Exe.Input} (ce : Certified input) : ShellAt where
  prog := shell (cellsSpec ce)
  image := ce.bytes
  origin := ce.plan.placement.shellOffset
  ex := exportAt input.object ce.plan.placement
  valid := ce.shell
  fit := cells_file_fit ce

private theorem exeShell_size (s : Spec) : (X86.Exe.shell s).blocks.size = 48 := rfl

private theorem extraBlocks_size (s : Spec) : (extraBlocks s).size = 55 := by
  unfold extraBlocks
  rw [Array.size_append, renderBlocks_size]
  rfl

theorem cellsShell_size (s : Spec) : (shell s).blocks.size = 103 := by
  simp only [shell, Array.size_append, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, exeShell_size,
    extraBlocks_size]

theorem cellsAt_size {input : X86.Exe.Input} (ce : Certified input) : (cellsAt ce).prog.blocks.size = 103 :=
  cellsShell_size _

theorem cellsAt_prog {input : X86.Exe.Input} (ce : Certified input) : (cellsAt ce).prog = shell (cellsSpec ce) := rfl

theorem cellsAt_image {input : X86.Exe.Input} (ce : Certified input) : (cellsAt ce).image = ce.bytes := rfl

theorem cells_entry_addr {input : X86.Exe.Input} (ce : Certified input) :
    UInt64.ofNat (fileBase + ce.plan.placement.shellOffset) = (cellsAt ce).addr 0 0 := by
  rw [ShellAt.addr_zero]
  simp [cellsAt, blockOffset]

/-- An export call of the cells shell lands on the export's place in the text. -/
theorem cells_callsTo {input : X86.Exe.Input} (ce : Certified input) {b j : Nat} (hb : b < 103) {name : String}
    (hi : (blockAt (cellsAt ce).prog b).instructions[j]? = some (.callExport name))
    {s : ByteEval.State} (hrip : s.rip = (cellsAt ce).addr b j) :
    ∃ offset, ELF.symbol? input.object name = some offset ∧
      CallsTo ce.bytes s (UInt64.ofNat (fileBase + ce.plan.placement.textOffset) + UInt64.ofNat offset) := by
  obtain ⟨t, ht, hc⟩ := ShellAt.callsTo (P := cellsAt ce) (by rw [cellsAt_size]; exact hb) hi hrip
  simp only [cellsAt, exportAt, Option.map_eq_some_iff] at ht
  obtain ⟨offset, hoff, rfl⟩ := ht
  refine ⟨offset, hoff, ?_⟩
  rw [← UInt64.ofNat_add, Nat.add_assoc]
  exact hc

/-- An instruction of the cells shell lies below the data segment. -/
theorem cells_addr_below {input : X86.Exe.Input} (ce : Certified input) {b j : Nat} (hb : b < 103) {i : X86.Instr}
    (hi : (blockAt (cellsAt ce).prog b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t) :
    ((cellsAt ce).addr b j).toNat < dataBase := by
  obtain ⟨h1, h2⟩ := ShellAt.addr_in (P := cellsAt ce) (by rw [cellsAt_size]; exact hb) hi hnc
  have ff := cellsFileFacts ce
  have := ff.below
  rw [h1]
  simp only [cellsAt_image, ff.size] at h2
  omega

/-! ## The cells shell's blocks -/

/-- Blocks 0 to 47 other than 6, 7, 9 and 12 are `--exe`'s. -/
theorem cells_block_exe (s : Spec) {b : Nat} (hb : b < 48) (h6 : b ≠ 6) (h7 : b ≠ 7) (h9 : b ≠ 9)
    (h12 : b ≠ 12) : blockAt (shell s) b = blockAt (X86.Exe.shell s) b := by
  simp only [blockAt, shell, Array.set!_eq_setIfInBounds, B.parseErr, B.storeArg, B.initBack, B.result]
  rw [Array.getElem?_append_left (by simp only [Array.size_setIfInBounds, exeShell_size]; exact hb),
    Array.getElem?_setIfInBounds_ne (Ne.symm h12), Array.getElem?_setIfInBounds_ne (Ne.symm h9),
    Array.getElem?_setIfInBounds_ne (Ne.symm h7), Array.getElem?_setIfInBounds_ne (Ne.symm h6)]

private theorem append_get_right {xs ys : Array Shell.Block} {n : Nat} (hn : xs.size = n) (k : Nat) :
    (xs ++ ys)[n + k]? = ys[k]? := by
  rw [Array.getElem?_append_right (by omega)]
  congr 1
  omega

/-- Blocks 48 on are `extraBlocks`. -/
theorem cells_block_extra (s : Spec) (i : Nat) :
    blockAt (shell s) (48 + i) = ((extraBlocks s)[i]?).getD default := by
  simp only [blockAt, shell]
  rw [append_get_right (by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, exeShell_size])]

private theorem cells_block_extra' (s : Spec) (b : Nat) (hb : 48 ≤ b) :
    blockAt (shell s) b = ((extraBlocks s)[b - 48]?).getD default := by
  rw [← cells_block_extra, Nat.add_sub_cancel' hb]

/-- The blocks 6, 7, 9 and 12 that replace `--exe`'s. -/
private theorem cells_block_set (s : Spec) {b : Nat} (hb : b < 48) :
    blockAt (shell s) b = ((((((X86.Exe.shell s).blocks.set! B.parseErr
        ⟨#[], SB.cmpI .rdx 1 .eq 49 39⟩).set! B.storeArg ⟨#[], SB.cmpI .rax 0 .signedLt 49 48⟩).set!
        B.initBack ⟨#[SB.mI .rsp s.layout.shellTop], SB.ifNz .rax 33 50⟩).set! B.result
        ⟨#[SB.mR .rax .rdx, SB.mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))],
          SB.cmpI .rcx 0 .eq (match s.result with | .nat => B.render0 | .enum _ => X86.Exe.B.message .notValue)
            X86.Exe.B.tag⟩)[b]?).getD default := by
  have hsz : ∀ x6 x7 x9 x12 : Shell.Block, (((((X86.Exe.shell s).blocks.set! B.parseErr x6).set! B.storeArg x7).set!
      B.initBack x9).set! B.result x12).size = 48 := by
    intros
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, exeShell_size]
  simp only [blockAt, shell]
  rw [Array.getElem?_append_left (by rw [hsz]; exact hb)]
  rfl

/-- The render blocks of the cells shell. -/
abbrev cellsTargets : RenderTargets :=
  { notValue := X86.Exe.B.message .notValue, heap := X86.Exe.B.message .heap, write := X86.Exe.B.write,
    exit := X86.Exe.B.exit }

theorem cells_block_render (s : Spec) (i : Nat) :
    blockAt (shell s) (B.render0 + i) =
      renderBlock B.render0 cellsTargets s.layout.regionStart (regionEnd s.layout) i := by
  rw [show B.render0 + i = 48 + (29 + i) by simp only [B.render0]; omega, cells_block_extra]
  simp only [extraBlocks]
  rw [append_get_right (n := 29) (by simp) i]
  rfl

theorem cells_renderAt {input : X86.Exe.Input} (ce : Certified input) :
    RenderAt (cellsAt ce) B.render0 cellsTargets input.layout.regionStart (regionEnd input.layout) :=
  ⟨by rw [cellsAt_size]; decide, fun i _ => cells_block_render (cellsSpec ce) i⟩

/-- Reads a placement block off `extraBlocks`. -/
local macro "place_block" : tactic => `(tactic| (
  rw [cells_block_extra' _ _ (by decide)]
  simp only [extraBlocks]
  rw [Array.getElem?_append_left (by simp)]
  rfl))

/-- Reads one of the blocks 6, 7, 9, 12 off the replaced blocks. -/
local macro "set_block" : tactic => `(tactic| (
  rw [cells_block_set _ (by decide)]
  simp only [Array.set!_eq_setIfInBounds, B.parseErr, B.storeArg, B.initBack, B.result,
    Array.getElem?_setIfInBounds, Array.size_setIfInBounds, exeShell_size]
  rfl))

namespace CBk

variable (s : Spec)

theorem block_parseErr : blockAt (shell s) 6 = ⟨#[], cmpI .rdx 1 .eq 49 39⟩ := by set_block
theorem block_storeArg : blockAt (shell s) 7 = ⟨#[], cmpI .rax 0 .signedLt 49 48⟩ := by set_block
theorem block_initBack : blockAt (shell s) 9 = ⟨#[mI .rsp s.layout.shellTop], ifNz .rax 33 50⟩ := by set_block
theorem block_result_nat (h : s.result = .nat) : blockAt (shell s) 12 =
    ⟨#[mR .rax .rdx, mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))], cmpI .rcx 0 .eq 77 13⟩ := by
  rw [cells_block_set _ (by decide)]
  simp only [Array.set!_eq_setIfInBounds, B.parseErr, B.storeArg, B.initBack, B.result,
    Array.getElem?_setIfInBounds, Array.size_setIfInBounds, exeShell_size, h]
  rfl
theorem block_result_enum (n : Nat) (h : s.result = .enum n) : blockAt (shell s) 12 =
    ⟨#[mR .rax .rdx, mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))], cmpI .rcx 0 .eq 45 13⟩ := by
  rw [cells_block_set _ (by decide)]
  simp only [Array.set!_eq_setIfInBounds, B.parseErr, B.storeArg, B.initBack, B.result,
    Array.getElem?_setIfInBounds, Array.size_setIfInBounds, exeShell_size, h]
  rfl
theorem block_storeTag : blockAt (shell s) 48 =
    ⟨#[lea .rax (atIdx .rax 1 .rax .one), st (atIdx .rbp 0 .r15 .eight) .rax, addI .r15 1], jmp 4⟩ := by place_block
theorem block_storeZero : blockAt (shell s) 49 =
    ⟨#[mI .rax 0, st (atIdx .rbp 0 .r15 .eight) .rax, addI .r15 1], jmp 4⟩ := by place_block
theorem block_place0 : blockAt (shell s) 50 =
    ⟨#[ld .r8 (at_ .r14 24), ld .r9 (at_ .r14 32), mR .rax .r8, andI .rax 7], cmpI .rax 0 .ne 40 51⟩ := by place_block
theorem block_place1 : blockAt (shell s) 51 = ⟨#[lea .rax (at_ .r14 640)], cmpR .r8 .rax .unsignedLt 40 52⟩ := by place_block
theorem block_place2 : blockAt (shell s) 52 = ⟨#[], cmpR .r8 .r9 .unsignedGt 40 53⟩ := by place_block
theorem block_place3 : blockAt (shell s) 53 =
    ⟨#[mI .rax (regionEnd s.layout)], cmpR .r9 .rax .unsignedGt 40 54⟩ := by place_block
theorem block_placeInit : blockAt (shell s) 54 = ⟨#[mI .r15 0], jmp 55⟩ := by place_block
theorem block_placeHead : blockAt (shell s) 55 = ⟨#[], cmpI .r15 s.arity .unsignedGe 10 56⟩ := by place_block
theorem block_placeSlot : blockAt (shell s) 56 = ⟨#[ld .rax (atIdx .rbp 0 .r15 .eight)], ifNz .rax 57 58⟩ := by place_block
theorem block_placeNext : blockAt (shell s) 57 = ⟨#[addI .r15 1], jmp 55⟩ := by place_block
theorem block_placeCell : blockAt (shell s) 58 = ⟨#[ld .rsi (atIdx .r12 8 .r15 .eight), mI .r10 0], jmp 59⟩ := by place_block
theorem block_chunkStart : blockAt (shell s) 59 = ⟨#[mI .rcx 0, mI .rdi 1, mI .rbx 0], jmp 60⟩ := by place_block
theorem block_chunkLoop : blockAt (shell s) 60 = ⟨#[ld8 .rax (at_ .rsi)], cmpI .rax 0 .eq 62 61⟩ := by place_block
theorem block_chunkDigit : blockAt (shell s) 61 =
    ⟨#[subI .rax 48, lea .rcx (atIdx .rcx 0 .rcx .four), addR .rcx .rcx, addR .rcx .rax,
      lea .rdi (atIdx .rdi 0 .rdi .four), addR .rdi .rdi, addI .rsi 1, addI .rbx 1],
      cmpI .rbx 19 .eq 62 60⟩ := by place_block
theorem block_chunkEnd : blockAt (shell s) 62 = ⟨#[], cmpI .rbx 0 .eq 71 63⟩ := by place_block
theorem block_maInit : blockAt (shell s) 63 = ⟨#[mI .rbx 0], jmp 64⟩ := by place_block
theorem block_maLoop : blockAt (shell s) 64 = ⟨#[], cmpR .rbx .r10 .eq 68 65⟩ := by place_block
theorem block_maMul : blockAt (shell s) 65 =
    ⟨#[ld .rax (atIdx .r8 24 .rbx .eight), mulM .rdi], addC .rax .rcx 66 67⟩ := by place_block
theorem block_maCarry : blockAt (shell s) 66 = ⟨#[addI .rdx 1], jmp 67⟩ := by place_block
theorem block_maStore : blockAt (shell s) 67 =
    ⟨#[st (atIdx .r8 24 .rbx .eight) .rax, mR .rcx .rdx, addI .rbx 1], jmp 64⟩ := by place_block
theorem block_maTail : blockAt (shell s) 68 = ⟨#[], cmpI .rcx 0 .eq 59 69⟩ := by place_block
theorem block_maGrow : blockAt (shell s) 69 =
    ⟨#[lea .rax (atIdx .r8 32 .r10 .eight)], cmpR .rax .r9 .unsignedGt 40 70⟩ := by place_block
theorem block_maPush : blockAt (shell s) 70 =
    ⟨#[st (atIdx .r8 24 .r10 .eight) .rcx, addI .r10 1], jmp 59⟩ := by place_block
theorem block_cls0 : blockAt (shell s) 71 =
    ⟨#[lea .rax (at_ .r10 Rt.Rc.Array.arrayHeaderWords), mI .rdi (classTableAt s.arity s.data), mI .rcx 0],
      jmp 72⟩ := by place_block
theorem block_clsLoop : blockAt (shell s) 72 = ⟨#[], cmpI .rcx Rt.Rc.maxClass .eq 40 73⟩ := by place_block
theorem block_clsTest : blockAt (shell s) 73 =
    ⟨#[ld .rdx (atIdx .rdi 0 .rcx .eight)], cmpR .rdx .rax .unsignedGe 75 74⟩ := by place_block
theorem block_clsNext : blockAt (shell s) 74 = ⟨#[addI .rcx 1], jmp 72⟩ := by place_block
theorem block_clsFound : blockAt (shell s) 75 =
    ⟨#[lea .rdi (atIdx .r8 0 .rdx .eight)], cmpR .rdi .r9 .unsignedGt 40 76⟩ := by place_block
theorem block_cellWrite : blockAt (shell s) 76 =
    ⟨#[lea .rax (at_ .rcx 1), shl8 .rax, addI .rax (65536 * X86.ELFRodata.tagLimbArray),
      st (at_ .r8) .rax, st (at_ .r8 8) .r10, mR .rax .rdx, subI .rax Rt.Rc.Array.arrayHeaderWords,
      st (at_ .r8 16) .rax, st (atIdx .rbp 0 .r15 .eight) .r8, mR .r8 .rdi, st (at_ .r14 24) .r8],
      jmp 57⟩ := by place_block

end CBk

end IxCC.X86.Exe.Cells
