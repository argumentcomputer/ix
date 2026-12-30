import IxCC.X86.Exe.Bytes.Proof.Spec
import IxCC.X86.Exe.Plain.Proof.Blocks

/-! # The standard-input shell's blocks, layout facts and step lemmas

The block-level stepping primitives for the standard-input shell
(`X86.Exe.Bytes.shell`, 49 blocks), as `X86.Exe.Plain.Proof.Blocks` gives them
for `--exe`'s, from the shell check's `Shell.Valid` (`CertifiedFor.shell`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (exec_umul64 exec_div64 exec_add64_mr add64_carry_test)
open IxCC.X86.Encode (instructionOperation execute_linear)
open IxCC.X86.Exe.Shell (blockOffset instrOffset)

/-- The file's bytes. -/
abbrev CertifiedFor.bytes {f : Frame} {input : X86.Exe.Input} (ce : CertifiedFor f input) : ByteArray :=
  ce.checked.bytes

/-- The file's plan. -/
abbrev CertifiedFor.plan {f : Frame} {input : X86.Exe.Input} (ce : CertifiedFor f input) : Plan :=
  ce.checked.plan

/-- Key numerical and slice facts of a checked standard-input executable. -/
structure ByteFileFacts {input : X86.Exe.Input} (ce : Certified input) : Prop where
  resultOk : resultKindOk input.result = true
  layoutCheck : input.layout.check = true
  size : ce.bytes.size = ce.plan.placement.fileSize
  below : fileBase + ce.plan.placement.fileSize ≤ dataBase
  textEnd : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ ce.plan.placement.dataOffset
  dataEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.plan.placement.shellOffset
  text : ∃ parsed, ELFRead.parse input.object = some parsed ∧
    parsed.text.size = ce.plan.placement.textSize ∧
    ∀ i < ce.plan.placement.textSize, ce.bytes[ce.plan.placement.textOffset + i]? = parsed.text[i]?
  data : (dataBytes (fileBase + ce.plan.placement.dataOffset)).size = ce.plan.placement.dataSize ∧
    ∀ i < ce.plan.placement.dataSize,
      ce.bytes[ce.plan.placement.dataOffset + i]? = (dataBytes (fileBase + ce.plan.placement.dataOffset))[i]?
  stackArea : 0 < input.layout.stackArea
  regionEnd : input.layout.regionStart + input.layout.regionArea ≤ 2 ^ 47
  regionSize : 0 < input.layout.regionArea

theorem byteFileFacts {input : X86.Exe.Input} (ce : Certified input) : ByteFileFacts ce := by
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
  refine ⟨ce.resultOk, ce.layoutOk, hf.size, ?_, h1, h2, ⟨parsed, hparse, htsize, htext⟩, ⟨hdsize, hdata⟩,
    by omega, by omega, by omega⟩
  rcases happ.1 with h | h <;> omega

theorem byteLayout_numbers {input : X86.Exe.Input} (ce : Certified input) :
    let L := input.layout
    256 ≤ L.stackArea ∧
    L.stack + 256 ≤ L.stackArea ∧
    L.stackTop = dataBase + L.stackArea - 256 ∧
    L.shellTop = dataBase + L.stackArea ∧
    L.regionStart = dataBase + L.stackArea + 0x1000 ∧
    L.region ≤ L.regionArea ∧
    L.regionStart + L.regionArea ≤ 2 ^ 47 ∧
    8192 ≤ L.stack ∧ 4096 ≤ L.region ∧ 64 ≤ L.budget ∧ L.budget = L.stack - 4096 := by
  have ff := byteFileFacts ce
  have hL := ff.layoutCheck
  simp only [Layout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨_, hs⟩, hr⟩, _⟩ := hL
  have hsa : input.layout.stack + 256 ≤ input.layout.stackArea := by
    simp only [Layout.stackArea, pageAlign, scratch]; omega
  have hra : input.layout.region ≤ input.layout.regionArea := by
    simp only [Layout.regionArea, pageAlign]; omega
  refine ⟨by omega, hsa, rfl, rfl, rfl, hra, ff.regionEnd, hs, hr, ?_, rfl⟩
  simp only [Layout.budget, stackReserve]; omega

/-- The input buffer and the heap, in numbers: the buffer is the region's last
`inputCap` bytes, the heap at least 4 KiB and 8-aligned in size. -/
theorem byteInput_numbers (L : Layout) (hL : 4096 ≤ L.region) :
    inputCap L ≤ L.region / 32 ∧ inputCap L % 4096 = 0 ∧ 4096 ≤ heap L ∧ heap L + inputCap L = L.region ∧
      inputBase L = L.regionStart + heap L ∧ heapEnd L = inputBase L := by
  unfold heap inputBase heapEnd inputCap
  refine ⟨by omega, Nat.mul_mod_left _ _, by omega, by omega, rfl, rfl⟩

/-! ## Shell blocks & stepping helpers -/

/-- The `Spec` used by `ce : Certified input`. -/
abbrev byteSpec {input : X86.Exe.Input} (ce : Certified input) : Spec :=
  { result := input.result, root := input.root, layout := input.layout,
    data := fileBase + ce.plan.placement.dataOffset }

abbrev byteShellOf {input : X86.Exe.Input} (ce : Certified input) : Shell.Program :=
  shell (byteSpec ce)

theorem byteShell_size (s : Spec) : (shell s).blocks.size = 49 := rfl

theorem byteShell_get {input : X86.Exe.Input} (ce : Certified input) {b : Nat} (hb : b < 49) :
    (byteShellOf ce).blocks[b]? = some (blockAt (byteShellOf ce) b) :=
  blocks_get (by rw [byteShell_size]; exact hb)

/-- The address of instruction `j` of block `b` in the plain shell. -/
def byteAddr {input : X86.Exe.Input} (ce : Certified input) (b j : Nat) : Nat :=
  fileBase + (ce.plan.placement.shellOffset + blockOffset (byteShellOf ce) b +
    instrOffset (blockAt (byteShellOf ce) b) j)

/-- Word address of instruction `j` of block `b`. -/
abbrev baddr {input : X86.Exe.Input} (ce : Certified input) (b j : Nat) : Word :=
  UInt64.ofNat (byteAddr ce b j)

theorem byteAddr_zero {input : X86.Exe.Input} (ce : Certified input) (b : Nat) :
    byteAddr ce b 0 = fileBase + (ce.plan.placement.shellOffset + blockOffset (byteShellOf ce) b) := by
  simp [byteAddr, instrOffset_zero]

theorem byte_file_fit {input : X86.Exe.Input} (ce : Certified input) :
    fileBase + ce.bytes.size < 2 ^ 64 := by
  have ff := byteFileFacts ce
  have hd : dataBase = 268435456 := rfl
  rw [ff.size]
  have := ff.below
  omega

theorem byte_entry_addr {input : X86.Exe.Input} (ce : Certified input) :
    UInt64.ofNat (fileBase + ce.plan.placement.shellOffset) = baddr ce 0 0 := by
  show _ = UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset +
    blockOffset (byteShellOf ce) 0 + instrOffset (blockAt (byteShellOf ce) 0) 0))
  simp [blockOffset, instrOffset]

section Steps
variable {input : X86.Exe.Input} (ce : Certified input)

theorem bstep_ok {b j : Nat} (hb : b < 49) {i : X86.Instr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) {core : Core} {fl : ByteEval.Flags}
    (hex : ByteEval.execute ⟨instructionOperation i, Shell.Instr.size (.instr i)⟩ s =
      .ok ⟨core, s.rip + UInt64.ofNat (Shell.Instr.size (.instr i)), fl⟩) :
    ByteEval.step ce.bytes fetchBase s = .ok ⟨core, baddr ce b (j + 1), fl⟩ :=
  ce.shell.step_ok (byte_file_fit ce) (byteShell_get ce hb) hi hnc hrip hex

theorem bstep_fault {b j : Nat} (hb : b < 49) {i : X86.Instr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) {f : MemoryFault}
    (hex : ByteEval.execute ⟨instructionOperation i, Shell.Instr.size (.instr i)⟩ s = .error (.memory f)) :
    ByteEval.step ce.bytes fetchBase s = .error (.memory f) :=
  ce.shell.step_fault (byte_file_fit ce) (byteShell_get ce hb) hi hnc hrip hex

theorem brun_branch {b : Nat} (hb : b < 49) {o : Op} {args : List Arg} {cond : Condition}
    {yes no : BlockId}
    (hterm : (blockAt (byteShellOf ce) b).terminator = .branch o args cond yes no .rel32)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b (blockAt (byteShellOf ce) b).instructions.size)
    {core : Core} {fl : ByteEval.Flags} {taken : Bool}
    (hex : ByteEval.execute ⟨.op o args, (Encode.encodeOp o args).size⟩ s =
      .ok ⟨core, s.rip + UInt64.ofNat (Encode.encodeOp o args).size, fl⟩)
    (htest : fl.test cond = some taken) :
    ByteEval.run ce.bytes fetchBase (if taken then 2 else 3) s =
      .ok ⟨core, baddr ce (if taken then yes else no).toNat 0, fl⟩ := by
  rw [baddr, byteAddr_zero]
  exact ce.shell.run_branch (byte_file_fit ce) (byteShell_get ce hb) hterm hrip hex htest

theorem bstep_jump {b : Nat} (hb : b < 49) {t : BlockId}
    (hterm : (blockAt (byteShellOf ce) b).terminator = .jump t) {s : ByteEval.State}
    (hrip : s.rip = baddr ce b (blockAt (byteShellOf ce) b).instructions.size) :
    ByteEval.step ce.bytes fetchBase s = .ok { s with rip := baddr ce t.toNat 0 } := by
  rw [baddr, byteAddr_zero]
  exact ce.shell.step_jump (byte_file_fit ce) (byteShell_get ce hb) hterm hrip

theorem bstep_ret {b : Nat} (hb : b < 49) (hterm : (blockAt (byteShellOf ce) b).terminator = .ret)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b (blockAt (byteShellOf ce) b).instructions.size) :
    ByteEval.step ce.bytes fetchBase s =
      match s.core.memory.read64? (s.core.readReg .rsp) with
      | .error fault => .error (.memory fault)
      | .ok target => .ok { s with core := s.core.setReg .rsp (s.core.readReg .rsp + 8), rip := target } :=
  ce.shell.step_ret (byte_file_fit ce) (byteShell_get ce hb) hterm hrip

theorem bstep_call {b j : Nat} (hb : b < 49) {t : BlockId}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (.call t)))
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) :
    ByteEval.step ce.bytes fetchBase s =
      match s.core.memory.write64? (s.core.readReg .rsp - 8) (baddr ce b (j + 1)) with
      | .error fault => .error (.memory fault)
      | .ok memory => .ok {
          core := { s.core.setReg .rsp (s.core.readReg .rsp - 8) with memory }
          rip := baddr ce t.toNat 0, flags := s.flags } := by
  have h0 : baddr ce t.toNat 0 =
      UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset + blockOffset (byteShellOf ce) t.toNat)) := by
    rw [baddr, byteAddr_zero]
  rw [h0]
  exact ce.shell.step_call (byte_file_fit ce) (byteShell_get ce hb) hi hrip

theorem bcallsTo {b j : Nat} (hb : b < 49) {name : String}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.callExport name))
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) :
    ∃ offset, ELF.symbol? input.object name = some offset ∧
      CallsTo ce.bytes s (UInt64.ofNat (fileBase + ce.plan.placement.textOffset) + UInt64.ofNat offset) := by
  obtain ⟨t, ht, hc⟩ := ce.shell.callsTo (byte_file_fit ce) (byteShell_get ce hb) hi hrip
  simp only [exportAt, Option.map_eq_some_iff] at ht
  obtain ⟨offset, hoff, rfl⟩ := ht
  refine ⟨offset, hoff, ?_⟩
  rw [← UInt64.ofNat_add, Nat.add_assoc]
  exact hc

theorem bsyscall_at {b j : Nat} (hb : b < 49)
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) :
    Decode.decodeAt ce.bytes (s.rip - fetchBase).toNat = none ∧ syscallAt ce.bytes s.rip ∧
      s.rip + 2 = baddr ce b (j + 1) :=
  ce.shell.syscall_at (byte_file_fit ce) (byteShell_get ce hb) hi hrip

theorem byteAddr_in {b j : Nat} (hb : b < 49) {i : X86.Instr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr i)) (hnc : ∀ t, i ≠ .call t) :
    byteAddr ce b j < fileBase + ce.bytes.size := by
  have hm := ce.shell.instr b _ (byteShell_get ce hb) j _ hi
  have hm' : Stream.decodes ce.bytes
      (ce.plan.placement.shellOffset + blockOffset (byteShellOf ce) b +
        instrOffset (blockAt (byteShellOf ce) b) j) (instructionOperation i) (Shell.Instr.size (.instr i)) = true := by
    cases i with
    | call t => exact absurd rfl (hnc t)
    | _ => simp only [Shell.instrMatches, Bool.and_eq_true] at hm; exact hm.2
  have := decodeAt_lt (decodes_some hm')
  unfold byteAddr
  omega

theorem byteAddr_term_in {b : Nat} (hb : b < 49) :
    byteAddr ce b (blockAt (byteShellOf ce) b).instructions.size < fileBase + ce.bytes.size := by
  have hval : Shell.Valid (byteShellOf ce) ce.bytes ce.plan.placement.shellOffset
      (exportAt input.object ce.plan.placement) := ce.shell
  have ht := hval.term b _ (byteShell_get ce hb)
  unfold byteAddr
  cases h : (blockAt (byteShellOf ce) b).terminator with
  | ret =>
    rw [h] at ht
    have := decodeAt_lt (decodes_some ht)
    omega
  | jump target =>
    rw [h] at ht
    simp only [Shell.terminatorMatches, Shell.targets, Bool.and_eq_true] at ht
    have := decodeAt_lt (decodes_some ht.2)
    omega
  | branch o args cond yes no kind =>
    rw [h] at ht
    cases kind with
    | rel32 =>
      simp only [Shell.terminatorMatches, Bool.and_eq_true] at ht
      have := decodeAt_lt (decodes_some ht.1.1)
      omega
    | fall =>
      simp [Shell.terminatorMatches] at ht
  | tailCall target =>
    rw [h] at ht
    simp only [Shell.terminatorMatches, Shell.targets, Bool.and_eq_true] at ht
    have := decodeAt_lt (decodes_some ht.2)
    omega
  | externBlob _ =>
    rw [h] at ht
    simp [Shell.terminatorMatches] at ht

theorem byteAddr_below {b j : Nat} (h : byteAddr ce b j < fileBase + ce.bytes.size) :
    byteAddr ce b j < dataBase := by
  have ff := byteFileFacts ce
  rw [ff.size] at h
  have := ff.below
  omega

/-- Convenient step wrappers for common plain-shell instructions. -/
theorem bstep_movI {b j : Nat} (hb : b < 49) {r : GPR} {v : Nat}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.mI r v))
    (core : Core) (fl : ByteEval.Flags) :
    ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core.setReg r (UInt64.ofNat v), baddr ce b (j + 1), fl⟩ :=
  bstep_ok ce hb (i := Instr.mov .w64 r (.imm (UInt64.ofNat v))) hi
    (by intro t h; cases h) rfl (exec_mov _ _ _ _)

theorem bstep_movR {b j : Nat} (hb : b < 49) {d s : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.mR d s))
    (core : Core) (fl : ByteEval.Flags) :
    ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core.setReg d (core.readReg s), baddr ce b (j + 1), fl⟩ :=
  bstep_ok ce hb (i := Instr.mov .w64 d (.reg s)) hi
    (by intro t h; cases h) rfl (exec_mov _ _ _ _)

theorem bstep_lea {b j : Nat} (hb : b < 49) {r : GPR} {a : MemAddr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (Instr.lea r a)))
    (core : Core) (fl : ByteEval.Flags) :
    ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core.setReg r (a.eval core), baddr ce b (j + 1), fl⟩ :=
  bstep_ok ce hb (i := Instr.lea r a) hi
    (by intro t h; cases h) rfl (exec_lea _ _ _ _)

theorem bstep_alu {b j : Nat} (hb : b < 49) {op : AluOp} {w : Width} {r : GPR} {src : AluSource}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (Instr.alu op w r src)))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core.writeReg w r (op.eval (core.readReg r) (src.eval core)), baddr ce b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_alu ⟨core, baddr ce b j, fl⟩ op w r src (Shell.Instr.size (.instr (Instr.alu op w r src)))
  ⟨fl', bstep_ok ce hb hi (by intro t h; cases src <;> cases h) rfl hx⟩

theorem bstep_shr {b j : Nat} (hb : b < 49) {r : GPR} {v : Nat}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? =
      some (.instr (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat v)])))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core.setReg r ⟨(ShiftOp.shr.apply .w64 (core.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩,
        baddr ce b (j + 1), fl'⟩ :=
  ⟨_, bstep_ok ce hb (s := ⟨core, baddr ce b j, fl⟩)
    (i := .op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat v)]) hi
    (by intro t h; cases h) rfl (exec_shr _ _ _ _)⟩

theorem bstep_umul64 {b j : Nat} (hb : b < 49) {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (.op (Op.mulM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags) :
    let prod := (core.readReg r).toNat * (core.readReg .rax).toNat
    ∃ fl', ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨(core.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx (UInt64.ofNat (prod / 2 ^ 64)),
        baddr ce b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_umul64 ⟨core, baddr ce b j, fl⟩ r (Shell.Instr.size (.instr (.op (Op.mulM .w64) [.reg r])))
  ⟨fl', bstep_ok ce hb (s := ⟨core, baddr ce b j, fl⟩)
    (i := .op (Op.mulM .w64) [.reg r]) hi (by intro t h; cases h) rfl hx⟩

theorem bstep_div64 {b j : Nat} (hb : b < 49) {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags)
    (hhi : core.readReg .rdx = 0) (hd : 0 < (core.readReg r).toNat) :
    ∃ fl', ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨(core.setReg .rax (UInt64.ofNat ((core.readReg .rax).toNat / (core.readReg r).toNat))).setReg
          .rdx (UInt64.ofNat ((core.readReg .rax).toNat % (core.readReg r).toNat)),
        baddr ce b (j + 1), fl'⟩ :=
  let ⟨fl', hx⟩ := exec_div64 ⟨core, baddr ce b j, fl⟩ r (Shell.Instr.size (.instr (.op (Op.divM .w64) [.reg r]))) hhi hd
  ⟨fl', bstep_ok ce hb (s := ⟨core, baddr ce b j, fl⟩)
    (i := .op (Op.divM .w64) [.reg r]) hi (by intro t h; cases h) rfl hx⟩

theorem bstep_load64 {b j : Nat} (hb : b < 49) {r : GPR} {a : MemAddr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.ld r a))
    (core : Core) (fl : ByteEval.Flags) :
    (∃ v, core.memory.read64? (a.eval core) = .ok v ∧
      ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core.setReg r v, baddr ce b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_load64 ⟨core, baddr ce b j, fl⟩ r a (Shell.Instr.size (SB.ld r a))
  cases hr : core.memory.read64? (a.eval core) with
  | ok v =>
    rw [hr] at hx
    exact .inl ⟨v, rfl, bstep_ok ce hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hr] at hx
    exact .inr ⟨f, bstep_fault ce hb hi (by intro t h; cases h) rfl hx⟩

theorem bstep_load8 {b j : Nat} (hb : b < 49) {r : GPR} {a : MemAddr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.ld8 r a))
    (core : Core) (fl : ByteEval.Flags) :
    (∃ v, core.memory.read? .w8 (a.eval core) = .ok v ∧
      ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core.setReg r (Width.w8.truncate v), baddr ce b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_load8 ⟨core, baddr ce b j, fl⟩ r a (Shell.Instr.size (SB.ld8 r a))
  cases hr : core.memory.read? .w8 (a.eval core) with
  | ok v =>
    rw [hr] at hx
    exact .inl ⟨v, rfl, bstep_ok ce hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hr] at hx
    exact .inr ⟨f, bstep_fault ce hb hi (by intro t h; cases h) rfl hx⟩

theorem bstep_store64 {b j : Nat} (hb : b < 49) {a : MemAddr} {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.st a r))
    (core : Core) (fl : ByteEval.Flags) :
    (∃ m, core.memory.write64? (a.eval core) (core.readReg r) = .ok m ∧
      ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨{ core with memory := m }, baddr ce b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_store64 ⟨core, baddr ce b j, fl⟩ a r (Shell.Instr.size (SB.st a r))
  cases hw : core.memory.write64? (a.eval core) (core.readReg r) with
  | ok m =>
    rw [hw] at hx
    exact .inl ⟨m, rfl, bstep_ok ce hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hw] at hx
    exact .inr ⟨f, bstep_fault ce hb hi (by intro t h; cases h) rfl hx⟩

theorem bstep_store8 {b j : Nat} (hb : b < 49) {a : MemAddr} {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.st8 a r))
    (core : Core) (fl : ByteEval.Flags) :
    (∃ m, core.memory.write? .w8 (a.eval core) (core.readReg r) = .ok m ∧
      ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨{ core with memory := m }, baddr ce b (j + 1), fl⟩) ∨
    (∃ f, ByteEval.step ce.bytes fetchBase ⟨core, baddr ce b j, fl⟩ = .error (.memory f)) := by
  have hx := exec_store8 ⟨core, baddr ce b j, fl⟩ a r (Shell.Instr.size (SB.st8 a r))
  cases hw : core.memory.write? .w8 (a.eval core) (core.readReg r) with
  | ok m =>
    rw [hw] at hx
    exact .inl ⟨m, rfl, bstep_ok ce hb hi (by intro t h; cases h) rfl hx⟩
  | error f =>
    rw [hw] at hx
    exact .inr ⟨f, bstep_fault ce hb hi (by intro t h; cases h) rfl hx⟩

theorem bholds_eq (a b : Word) : Condition.holds .eq .w64 a b = (a == b) := by
  simp [Condition.holds]

theorem bholds_ne (a b : Word) : Condition.holds .ne .w64 a b = (a != b) := by
  simp [Condition.holds]

theorem bholds_unsignedGt (a b : Word) : Condition.holds .unsignedGt .w64 a b = decide (b.toNat < a.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

theorem bholds_unsignedGe (a b : Word) : Condition.holds .unsignedGe .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp [Condition.holds, UInt64.le_iff_toNat_le]

theorem brun_ifNz {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt (byteShellOf ce) b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool} (htk : (core.readReg r != 0) = taken)
    (ht : t < 49 := by decide) (hf : f < 49 := by decide) :
    ∃ fl', ByteEval.run ce.bytes fetchBase (if taken then 2 else 3) ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core, baddr ce (if taken then t else f) 0, fl'⟩ := by
  have h := brun_branch ce hb (o := { mn := .test, w := .w64, form := .MR })
    (args := [.reg r, .reg r]) (cond := .ne) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, baddr ce b j, fl⟩) (by rw [hsz]) (exec_test _ _ _ _)
    (taken := taken) (by rw [test_ne_self, htk])
  cases taken with
  | true =>
    have h' : ByteEval.run ce.bytes fetchBase 2 ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core, baddr ce (UInt32.ofNat t).toNat 0, _⟩ := h
    rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at h'
    exact ⟨_, h'⟩
  | false =>
    have h' : ByteEval.run ce.bytes fetchBase 3 ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core, baddr ce (UInt32.ofNat f).toNat 0, _⟩ := h
    rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)] at h'
    exact ⟨_, h'⟩

theorem brun_cmpI {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt (byteShellOf ce) b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 49 := by decide) (hf : f < 49 := by decide) :
    ∃ fl', ByteEval.run ce.bytes fetchBase (if taken then 2 else 3) ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core, baddr ce (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
  have h := brun_branch ce hb (o := cmp.row.1) (args := cmp.row.2) (cond := c)
    (yes := UInt32.ofNat t) (no := UInt32.ofNat f) hterm (s := ⟨core, baddr ce b j, fl⟩)
    (by rw [hsz]) (exec_compare cmp _ _) (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  cases taken with
  | true =>
    have h' : ByteEval.run ce.bytes fetchBase 2 ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core, baddr ce (UInt32.ofNat t).toNat 0, _⟩ := h
    rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at h'
    exact ⟨_, h'⟩
  | false =>
    have h' : ByteEval.run ce.bytes fetchBase 3 ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core, baddr ce (UInt32.ofNat f).toNat 0, _⟩ := h
    rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)] at h'
    exact ⟨_, h'⟩

theorem brun_cmpR {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt (byteShellOf ce) b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 49 := by decide) (hf : f < 49 := by decide) :
    ∃ fl', ByteEval.run ce.bytes fetchBase (if taken then 2 else 3) ⟨core, baddr ce b j, fl⟩ =
      .ok ⟨core, baddr ce (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .reg s }
  have h := brun_branch ce hb (o := cmp.row.1) (args := cmp.row.2) (cond := c)
    (yes := UInt32.ofNat t) (no := UInt32.ofNat f) hterm (s := ⟨core, baddr ce b j, fl⟩)
    (by rw [hsz]) (exec_compare cmp _ _) (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  cases taken with
  | true =>
    have h' : ByteEval.run ce.bytes fetchBase 2 ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core, baddr ce (UInt32.ofNat t).toNat 0, _⟩ := h
    rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at h'
    exact ⟨_, h'⟩
  | false =>
    have h' : ByteEval.run ce.bytes fetchBase 3 ⟨core, baddr ce b j, fl⟩ =
        .ok ⟨core, baddr ce (UInt32.ofNat f).toNat 0, _⟩ := h
    rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)] at h'
    exact ⟨_, h'⟩

end Steps

/-! ## Literal block statements (`rfl`) -/

namespace BBk

abbrev atIdx (b : GPR) (disp : Nat) (idx : IndexReg) (sc : Scale) : MemAddr :=
  { base := some b, index := some idx, scale := sc, displacement := UInt32.ofNat disp }
abbrev addR (d s : GPR) : Shell.Instr := .instr (Instr.alu .add .w64 d (.reg s))
abbrev subR (d s : GPR) : Shell.Instr := .instr (Instr.alu .sub .w64 d (.reg s))
abbrev divM (r : GPR) : Shell.Instr := .instr (.op (Op.divM .w64) [.reg r])
abbrev mW (r : GPR) (v : Word) : Shell.Instr := .instr (Instr.mov .w64 r (.imm v))

theorem block_start (s : Spec) : blockAt (shell s) 0 =
    ⟨#[SB.mI .rax 157, SB.mI .rdi 38, SB.mI .rsi 1, SB.mI .rdx 0, SB.mI .r10 0, SB.mI .r8 0, .syscall],
      SB.ifNz .rax 46 1⟩ := rfl
theorem block_seccomp (s : Spec) : blockAt (shell s) 1 =
    ⟨#[SB.mI .rax 317, SB.mI .rdi 1, SB.mI .rsi 0, SB.mI .rdx (fprogAddr s.data), .syscall],
      SB.ifNz .rax 46 2⟩ := rfl
theorem block_args (s : Spec) : blockAt (shell s) 2 =
    ⟨#[SB.ld .rbx (SB.at_ .rsp), SB.mI .rsp s.layout.shellTop, SB.mI .rbp s.layout.stackTop,
      SB.mI .r14 s.layout.regionStart, SB.mI .r13 s.layout.stackTop, SB.mI .r12 (inputBase s.layout),
      SB.mI .r15 0],
      SB.cmpI .rbx 1 .ne 38 3⟩ := rfl
theorem block_readHead (s : Spec) : blockAt (shell s) 3 =
    ⟨#[SB.mI .rax (inputCap s.layout)], SB.cmpR .r15 .rax .unsignedGe 47 4⟩ := rfl
theorem block_readSys (s : Spec) : blockAt (shell s) 4 =
    ⟨#[SB.mI .rax 0, SB.mI .rdi 0, .instr (Instr.lea .rsi (atIdx .r12 0 .r15 .one)),
      SB.mI .rdx (inputCap s.layout), subR .rdx .r15, .syscall],
      SB.cmpI .rax 0 .signedLt 39 5⟩ := rfl
theorem block_readGot (s : Spec) : blockAt (shell s) 5 = ⟨#[], SB.cmpI .rax 0 .eq 8 6⟩ := rfl
theorem block_readAdv (s : Spec) : blockAt (shell s) 6 = ⟨#[], SB.cmpR .rax .rdx .unsignedGt 39 7⟩ := rfl
theorem block_readStep (s : Spec) : blockAt (shell s) 7 = ⟨#[addR .r15 .rax], SB.jmp 3⟩ := rfl
theorem block_callInit (s : Spec) : blockAt (shell s) 8 =
    ⟨#[SB.mI .rax s.layout.budget, SB.st (SB.at_ .r14 16) .rax, SB.mR .rdi .r14, SB.mI .rsi (heap s.layout),
      SB.mI .rdx s.layout.budget, SB.mI .rcx 0, SB.mI .r8 0, SB.mI .r9 0, SB.mR .rsp .r13,
      .callExport initSymbol],
      SB.cmpR .rsp .r13 .ne 44 9⟩ := rfl
theorem block_initBack (s : Spec) : blockAt (shell s) 9 =
    ⟨#[SB.mI .rsp s.layout.shellTop], SB.ifNz .rax 33 23⟩ := rfl
theorem block_callRoot (s : Spec) : blockAt (shell s) 10 =
    ⟨#[SB.mR .rdi .r14, SB.mR .rsi .rdx, SB.mI .rdx 0, SB.mI .rcx 0, SB.mI .r8 0, SB.mI .r9 0,
      SB.mI .r10 0, SB.mI .r11 0, SB.mI .rax 0, SB.mR .rsp .r13, .callExport s.root],
      SB.cmpR .rsp .r13 .ne 44 11⟩ := rfl
theorem block_rootBack (s : Spec) : blockAt (shell s) 11 =
    ⟨#[SB.mI .rsp s.layout.shellTop], SB.ifNz .rax 33 12⟩ := rfl
theorem block_result (s : Spec) : blockAt (shell s) 12 =
    ⟨#[SB.mR .rax .rdx, SB.mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))],
      SB.cmpI .rcx 0 .eq 45 13⟩ := rfl
theorem block_tag_nat (s : Spec) (h : s.result = .nat) : blockAt (shell s) 13 =
    ⟨#[.instr (.op { mn := .shr, w := .w64, form := .MI } [.reg .rax, .imm 1])], SB.jmp 14⟩ := by
  cases s; cases h; rfl
theorem block_tag_enum (s : Spec) (n : Nat) (h : s.result = .enum n) : blockAt (shell s) 13 =
    ⟨#[.instr (.op { mn := .shr, w := .w64, form := .MI } [.reg .rax, .imm 1])],
      SB.cmpI .rax n .unsignedGe 45 14⟩ := by
  cases s; cases h; rfl
theorem block_render (s : Spec) : blockAt (shell s) 14 =
    ⟨#[.instr (Instr.lea .rsi (SB.at_ .rbp 103)), SB.mI .r8 10, SB.st8 (SB.at_ .rsi) .r8], SB.jmp 15⟩ := by cases s; rfl
theorem block_digit (s : Spec) : blockAt (shell s) 15 =
    ⟨#[SB.mI .rdx 0, SB.mI .rcx 10, divM .rcx, SB.addI .rdx 48, SB.subI .rsi 1, SB.st8 (SB.at_ .rsi) .rdx],
      SB.ifNz .rax 15 16⟩ := by cases s; rfl
theorem block_output_nat (s : Spec) (h : s.result = .nat) : blockAt (shell s) 16 =
    ⟨#[.instr (Instr.lea .rdx (SB.at_ .rbp 104)), subR .rdx .rsi, SB.mI .rdi 1,
      .instr (.call (UInt32.ofNat 18)), SB.mI .rdi 0],
      SB.jmp 17⟩ := by cases s; cases h; rfl
theorem block_output_enum (s : Spec) (n : Nat) (h : s.result = .enum n) : blockAt (shell s) 16 =
    ⟨#[SB.mI .rdx 35, SB.subI .rsi 1, SB.st8 (SB.at_ .rsi) .rdx,
      .instr (Instr.lea .rdx (SB.at_ .rbp 104)), subR .rdx .rsi, SB.mI .rdi 1,
      .instr (.call (UInt32.ofNat 18)), SB.mI .rdi 0],
      SB.jmp 17⟩ := by cases s; cases h; rfl
theorem block_exit (s : Spec) : blockAt (shell s) 17 = ⟨#[SB.mI .rax 60, .syscall, .ud2], SB.jmp 17⟩ := by cases s; rfl
theorem block_write (s : Spec) : blockAt (shell s) 18 = ⟨#[], SB.cmpI .rdx 0 .eq 21 19⟩ := by cases s; rfl
theorem block_writeSys (s : Spec) : blockAt (shell s) 19 =
    ⟨#[SB.mI .rax 1, .syscall], SB.cmpI .rax 0 .signedLe 22 20⟩ := by cases s; rfl
theorem block_writeAdv (s : Spec) : blockAt (shell s) 20 = ⟨#[], SB.cmpR .rax .rdx .unsignedGt 22 48⟩ := by cases s; rfl
theorem block_writeRet (s : Spec) : blockAt (shell s) 21 = ⟨#[], .ret⟩ := by cases s; rfl
theorem block_writeErr (s : Spec) : blockAt (shell s) 22 = ⟨#[SB.mI .rdi writeFailed], SB.jmp 17⟩ := by cases s; rfl
theorem block_build0 (s : Spec) : blockAt (shell s) 23 =
    ⟨#[SB.ld .r8 (SB.at_ .r14 24), SB.ld .r9 (SB.at_ .r14 32), SB.mR .rax .r8, SB.andI .rax 7],
      SB.cmpI .rax 0 .ne 40 24⟩ := by cases s; rfl
theorem block_build1 (s : Spec) : blockAt (shell s) 24 =
    ⟨#[.instr (Instr.lea .rax (SB.at_ .r14 640))], SB.cmpR .r8 .rax .unsignedLt 40 25⟩ := by cases s; rfl
theorem block_build2 (s : Spec) : blockAt (shell s) 25 =
    ⟨#[SB.mI .rax (heapEnd s.layout)], SB.cmpR .r9 .rax .unsignedGt 40 26⟩ := by cases s; rfl
theorem block_build3 (s : Spec) : blockAt (shell s) 26 = ⟨#[], SB.cmpR .r8 .r9 .unsignedGt 40 27⟩ := by cases s; rfl
theorem block_build4 (s : Spec) : blockAt (shell s) 27 =
    ⟨#[SB.mR .rax .r9, subR .rax .r8, .instr (Instr.lea .rcx (atIdx .r15 0 .r15 .two)),
      addR .rcx .rcx, addR .rcx .rcx, addR .rcx .rcx],
      SB.cmpR .rcx .rax .unsignedGt 40 28⟩ := by cases s; rfl
theorem block_build5 (s : Spec) : blockAt (shell s) 28 =
    ⟨#[SB.mI .rdx 1, SB.mR .rcx .r15, mW .r10 consHeader], SB.jmp 29⟩ := by cases s; rfl
theorem block_loopHead (s : Spec) : blockAt (shell s) 29 = ⟨#[], SB.cmpI .rcx 0 .eq 32 30⟩ := by cases s; rfl
theorem block_loopBody (s : Spec) : blockAt (shell s) 30 =
    ⟨#[SB.subI .rcx 1, SB.ld8 .rax (atIdx .r12 0 .rcx .one), .instr (Instr.lea .rax (atIdx .rax 1 .rax .one)),
      SB.st (SB.at_ .r8) .r10, SB.st (SB.at_ .r8 8) .rax, SB.st (SB.at_ .r8 16) .rdx],
      SB.jmp 31⟩ := by cases s; rfl
theorem block_loopNext (s : Spec) : blockAt (shell s) 31 = ⟨#[SB.mR .rdx .r8, SB.addI .r8 24], SB.jmp 29⟩ := by cases s; rfl
theorem block_done (s : Spec) : blockAt (shell s) 32 = ⟨#[SB.st (SB.at_ .r14 24) .r8], SB.jmp 10⟩ := by cases s; rfl
theorem block_fail (s : Spec) : blockAt (shell s) 33 = ⟨#[], SB.cmpI .rax 1 .eq 40 34⟩ := by cases s; rfl
theorem block_fail2 (s : Spec) : blockAt (shell s) 34 = ⟨#[], SB.cmpI .rax 2 .eq 41 35⟩ := by cases s; rfl
theorem block_fail3 (s : Spec) : blockAt (shell s) 35 = ⟨#[], SB.cmpI .rax 3 .eq 42 36⟩ := by cases s; rfl
theorem block_fail4 (s : Spec) : blockAt (shell s) 36 = ⟨#[], SB.cmpI .rax 4 .eq 43 44⟩ := by cases s; rfl
theorem block_report (s : Spec) : blockAt (shell s) 37 =
    ⟨#[SB.mI .rsp s.layout.shellTop, SB.mI .rdi 2, .instr (.call (UInt32.ofNat 18)), SB.mR .rdi .r15], SB.jmp 17⟩ := by cases s; rfl

def bmsgBlock (data : Nat) (m : Message) : Shell.Block :=
  let (a, n) := messageAt data m
  ⟨#[SB.mI .rsi a, SB.mI .rdx n, SB.mI .r15 m.status], SB.jmp 37⟩

theorem block_count (s : Spec) : blockAt (shell s) 38 = bmsgBlock s.data .count := by cases s; rfl
theorem block_readFail (s : Spec) : blockAt (shell s) 39 = bmsgBlock s.data .readFail := by cases s; rfl
theorem block_heap (s : Spec) : blockAt (shell s) 40 = bmsgBlock s.data .heap := by cases s; rfl
theorem block_stack (s : Spec) : blockAt (shell s) 41 = bmsgBlock s.data .stack := by cases s; rfl
theorem block_natOverflow (s : Spec) : blockAt (shell s) 42 = bmsgBlock s.data .natOverflow := by cases s; rfl
theorem block_trap (s : Spec) : blockAt (shell s) 43 = bmsgBlock s.data .trap := by cases s; rfl
theorem block_abi (s : Spec) : blockAt (shell s) 44 = bmsgBlock s.data .abi := by cases s; rfl
theorem block_notValue (s : Spec) : blockAt (shell s) 45 = bmsgBlock s.data .notValue := by cases s; rfl
theorem block_confine (s : Spec) : blockAt (shell s) 46 = bmsgBlock s.data .confine := by cases s; rfl
theorem block_tooLarge (s : Spec) : blockAt (shell s) 47 = bmsgBlock s.data .tooLarge := by cases s; rfl
theorem block_writeStep (s : Spec) : blockAt (shell s) 48 =
    ⟨#[addR .rsi .rax, subR .rdx .rax], SB.jmp 18⟩ := by cases s; rfl

theorem block_message (s : Spec) (m : Message) :
    blockAt (shell s) (B.message m) =
      let (a, n) := messageAt s.data m
      ⟨#[SB.mI .rsi a, SB.mI .rdx n, SB.mI .r15 m.status], SB.jmp 37⟩ := by
  cases m
  · exact block_count s
  · exact block_readFail s
  · exact block_heap s
  · exact block_stack s
  · exact block_natOverflow s
  · exact block_trap s
  · exact block_abi s
  · exact block_notValue s
  · exact block_confine s
  · exact block_tooLarge s

theorem message_lt (m : Message) : B.message m < 49 := by
  cases m <;> decide

end BBk

end IxCC.X86.Exe.Bytes
