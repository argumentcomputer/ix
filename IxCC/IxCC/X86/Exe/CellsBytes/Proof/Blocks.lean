import IxCC.X86.Exe.CellsBytes.Proof.Spec
import IxCC.X86.Exe.Cells.Proof.RunCalls
import IxCC.X86.Exe.Bytes.Proof.Shell
import IxCC.X86.Exe.Bytes.Proof.Cells

/-! # The counted-cells standard-input shell's `ShellAt`, `RenderAt`, layout, and drivers

Constructs the `Cells.ShellAt` (`cbAt ce`) and `Cells.RenderAt` (`cbRenderAt ce`) instances for
any checked counted-cells standard-input executable `ce : CellsBytes.Certified input`, proving:
- exact file, layout, and buffer arithmetic (`cbFileFacts`, `cbLayout_numbers`, `cbBuffer_numbers`);
- block-wise equality with `Bytes.shell` on all blocks `b < 49, b ≠ 12` (`cb_block_bytes`), plus
  explicit block-12 lemmas (`cb_block_result_nat`, `cb_block_result_enum`);
- `Cells.RenderAt (cbAt ce) B.render0 renderTargets input.layout.regionStart (Bytes.heapEnd input.layout)`;
- the two call drivers (`cbInitDriver`, `cbRootSite`), their `Driver.Ok` contracts, and
  unmapped-region invariants (`cbDriver_unmapped`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.CellsBytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Bytes (inputCap heap inputBase heapEnd bytesDriverAt dataBytes resultKindOk
  byteInput_numbers bytesDriverAt_canonicalOk)
open IxCC.X86.Exe.Cells (ShellAt RenderAt renderBlock)
open IxCC.X86.Exe.Shell (blockOffset instrOffset)

abbrev CertifiedFor.bytes {f : Frame} {input : X86.Exe.Input} (ce : CertifiedFor f input) :
    ByteArray :=
  ce.checked.bytes

abbrev CertifiedFor.plan {f : Frame} {input : X86.Exe.Input} (ce : CertifiedFor f input) : Plan :=
  ce.checked.plan

/-- Key numerical and slice facts of a checked counted-cells standard-input executable. -/
structure CbFileFacts {input : X86.Exe.Input} (ce : Certified input) : Prop where
  resultOk : resultKindOk input.result = true
  layoutCheck : input.layout.check = true
  size : ce.bytes.size = ce.plan.placement.fileSize
  below : fileBase + ce.plan.placement.fileSize ≤ dataBase
  textEnd : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ ce.plan.placement.dataOffset
  dataEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.plan.placement.shellOffset
  text : ∃ parsed, ELFRead.parse input.object = some parsed ∧
    parsed.text.size = ce.plan.placement.textSize ∧
    ∀ i < ce.plan.placement.textSize, ce.bytes[ce.plan.placement.textOffset + i]? = parsed.text[i]?
  data : (Bytes.dataBytes (fileBase + ce.plan.placement.dataOffset)).size = ce.plan.placement.dataSize ∧
    ∀ i < ce.plan.placement.dataSize,
      ce.bytes[ce.plan.placement.dataOffset + i]? =
        (Bytes.dataBytes (fileBase + ce.plan.placement.dataOffset))[i]?
  stackArea : 0 < input.layout.stackArea
  regionEnd : input.layout.regionStart + input.layout.regionArea ≤ 2 ^ 47
  regionSize : 0 < input.layout.regionArea

theorem cbFileFacts {input : X86.Exe.Input} (ce : Certified input) : CbFileFacts ce := by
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
  have h1a : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤
      ce.plan.placement.rodataOffset := by
    rw [hp.rodataOffset]; unfold rodataOffsetFor
    split
    · exact le_alignUp _ 0x1000 (by decide)
    · exact Nat.le_refl _
  have h1b : ce.plan.placement.rodataOffset + ce.plan.placement.rodataSize ≤
      ce.plan.placement.dataOffset := by
    rw [hp.dataOffset]; unfold dataOffsetFor
    split
    · exact le_alignUp _ 0x1000 (by decide)
    · exact le_alignUp _ 8 (by decide)
  have h1 : ce.plan.placement.textOffset + ce.plan.placement.textSize ≤
      ce.plan.placement.dataOffset := by omega
  have h2 := le_alignUp (ce.plan.placement.dataOffset + ce.plan.placement.dataSize) 16 (by decide)
  rw [← hp.shellOffset] at h2
  refine ⟨ce.resultOk, ce.layoutOk, hf.size, ?_, h1, h2, ⟨parsed, hparse, htsize, htext⟩,
    ⟨hdsize, hdata⟩, by omega, by omega, by omega⟩
  rcases happ.1 with h | h <;> omega

theorem cbLayout_numbers {input : X86.Exe.Input} (ce : Certified input) :
    let L := input.layout
    256 ≤ L.stackArea ∧
    L.stack + 256 ≤ L.stackArea ∧
    L.stackTop = dataBase + L.stackArea - 256 ∧
    L.shellTop = dataBase + L.stackArea ∧
    L.regionStart = dataBase + L.stackArea + 0x1000 ∧
    L.region ≤ L.regionArea ∧
    L.regionStart + L.regionArea ≤ 2 ^ 47 ∧
    8192 ≤ L.stack ∧ 4096 ≤ L.region ∧ 64 ≤ L.budget ∧ L.budget = L.stack - 4096 := by
  have ff := cbFileFacts ce
  have hL := ff.layoutCheck
  simp only [Layout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨_, hs⟩, hr⟩, _⟩ := hL
  have hsa : input.layout.stack + 256 ≤ input.layout.stackArea := by
    simp only [Layout.stackArea, pageAlign, scratch]; omega
  have hra : input.layout.region ≤ input.layout.regionArea := by
    simp only [Layout.regionArea, pageAlign]; omega
  refine ⟨by omega, hsa, rfl, rfl, rfl, hra, ff.regionEnd, hs, hr, ?_, rfl⟩
  simp only [Layout.budget, stackReserve]; omega

theorem cbBuffer_numbers {input : X86.Exe.Input} (ce : Certified input) :
    let L := input.layout
    inputCap L ≤ L.region / 32 ∧
    4096 ≤ heap L ∧
    heap L + inputCap L = L.region ∧
    inputBase L = L.regionStart + heap L ∧
    heapEnd L = inputBase L ∧
    inputBase L + inputCap L ≤ 2 ^ 47 ∧
    fileBase + ce.bytes.size ≤ dataBase := by
  have hL := cbLayout_numbers ce
  have hI := byteInput_numbers input.layout hL.2.2.2.2.2.2.2.2.1
  have ff := cbFileFacts ce
  refine ⟨hI.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2, ?_, ?_⟩
  · have := hL.2.2.2.2.2.1; have := hL.2.2.2.2.2.2.1; omega
  · rw [ff.size]; exact ff.below

/-! ## `ShellAt` and `RenderAt` instances -/

abbrev cbSpec {input : X86.Exe.Input} (ce : Certified input) : Bytes.Spec :=
  { result := input.result, root := input.root, layout := input.layout,
    data := fileBase + ce.plan.placement.dataOffset }

theorem cb_file_fit {input : X86.Exe.Input} (ce : Certified input) :
    fileBase + ce.bytes.size < 2 ^ 64 := by
  have ff := cbFileFacts ce
  have hd : dataBase = 268435456 := rfl
  rw [ff.size]
  have := ff.below
  omega

/-- The `Cells.ShellAt` view of a checked counted-cells standard-input executable. -/
def cbAt {input : X86.Exe.Input} (ce : Certified input) : ShellAt where
  prog := shell (cbSpec ce)
  image := ce.bytes
  origin := ce.plan.placement.shellOffset
  ex := exportAt input.object ce.plan.placement
  valid := ce.shell
  fit := cb_file_fit ce

theorem cbAt_prog {input : X86.Exe.Input} (ce : Certified input) :
    (cbAt ce).prog = shell (cbSpec ce) := rfl

theorem cbAt_image {input : X86.Exe.Input} (ce : Certified input) :
    (cbAt ce).image = ce.bytes := rfl

theorem cbShell_size (s : Bytes.Spec) : (shell s).blocks.size = 75 := by
  simp only [shell, Array.size_append, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds,
    Bytes.byteShell_size, Cells.renderBlocks_size, Cells.RB.count]

theorem cbAt_size {input : X86.Exe.Input} (ce : Certified input) :
    (cbAt ce).prog.blocks.size = 75 :=
  cbShell_size (cbSpec ce)

theorem cb_entry_addr {input : X86.Exe.Input} (ce : Certified input) :
    UInt64.ofNat (fileBase + ce.plan.placement.shellOffset) = (cbAt ce).addr 0 0 := by
  rw [ShellAt.addr_zero]
  simp [cbAt, blockOffset]

/-- Every block `b < 49` other than `B.result` (12) is identical to `Bytes.shell`. -/
theorem cb_block_bytes (s : Bytes.Spec) {b : Nat} (hb : b < 49) (hne : b ≠ 12) :
    blockAt (shell s) b = blockAt (Bytes.shell s) b := by
  have hszB : (Bytes.shell s).blocks.size = 49 := Bytes.byteShell_size s
  unfold blockAt shell
  dsimp only
  rw [Array.getElem?_append_left (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; exact hb)]
  rw [Array.getElem?_eq_getElem (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; exact hb),
    Array.getElem?_eq_getElem (by rw [hszB]; exact hb)]
  simp only [Option.getD_some, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hszB,
    show Bytes.B.result = 12 from rfl, show (12 : Nat) < 49 by decide, ↓reduceDIte]
  exact Array.getElem_set_ne _ _ (Ne.symm hne)

theorem cb_block_result_nat (s : Bytes.Spec) (h : s.result = .nat) :
    blockAt (shell s) 12 =
      { instructions := #[
          .instr (X86.Instr.mov .w64 .rax (.reg .rdx)),
          .instr (X86.Instr.mov .w64 .rcx (.reg .rdx)),
          .instr (X86.Instr.alu .and .w32 .rcx (.imm 1))]
        terminator := Terminator.compare { width := .w64, left := .rcx, right := .imm 0 } .eq
          (UInt32.ofNat B.render0) (UInt32.ofNat Bytes.B.tag) } := by
  have hszB : (Bytes.shell s).blocks.size = 49 := Bytes.byteShell_size s
  unfold blockAt shell
  dsimp only
  rw [Array.getElem?_append_left (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; decide)]
  rw [Array.getElem?_eq_getElem (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; decide)]
  simp only [Option.getD_some, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hszB,
    show Bytes.B.result = 12 from rfl, show (12 : Nat) < 49 by decide, ↓reduceDIte,
    Array.getElem_set_self, h]

theorem cb_block_result_enum (s : Bytes.Spec) (n : Nat) (h : s.result = .enum n) :
    blockAt (shell s) 12 =
      { instructions := #[
          .instr (X86.Instr.mov .w64 .rax (.reg .rdx)),
          .instr (X86.Instr.mov .w64 .rcx (.reg .rdx)),
          .instr (X86.Instr.alu .and .w32 .rcx (.imm 1))]
        terminator := Terminator.compare { width := .w64, left := .rcx, right := .imm 0 } .eq
          (UInt32.ofNat (Bytes.B.message .notValue)) (UInt32.ofNat Bytes.B.tag) } := by
  have hszB : (Bytes.shell s).blocks.size = 49 := Bytes.byteShell_size s
  unfold blockAt shell
  dsimp only
  rw [Array.getElem?_append_left (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; decide)]
  rw [Array.getElem?_eq_getElem (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; decide)]
  simp only [Option.getD_some, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hszB,
    show Bytes.B.result = 12 from rfl, show (12 : Nat) < 49 by decide, ↓reduceDIte,
    Array.getElem_set_self, h]

/-- `cbAt ce` holds `Cells.renderBlocks` at `B.render0 = 49` bounded by
`[input.layout.regionStart, Bytes.heapEnd input.layout)`. -/
theorem cbRenderAt {input : X86.Exe.Input} (ce : Certified input) :
    RenderAt (cbAt ce) B.render0 renderTargets input.layout.regionStart (heapEnd input.layout) := by
  refine ⟨by rw [cbAt_size]; decide, fun i hi => ?_⟩
  have hszB : (Bytes.shell (cbSpec ce)).blocks.size = 49 := Bytes.byteShell_size _
  unfold blockAt renderBlock cbAt shell
  dsimp only
  rw [Array.getElem?_append_right (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB]; exact Nat.le_add_right _ _)]
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszB, show B.render0 = 49 from rfl, Nat.add_sub_cancel_left]

/-! ## The two call drivers -/

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

section Drivers
variable {input : X86.Exe.Input} (ce : Certified input)

/-- Address of instruction `j` of block `b` in `cbAt ce`, as a `Nat`. -/
def cbRet (b j : Nat) : Nat :=
  fileBase + (ce.plan.placement.shellOffset + blockOffset (cbAt ce).prog b +
    instrOffset (blockAt (cbAt ce).prog b) j)

theorem cbRet_addr (b j : Nat) : (cbAt ce).addr b j = UInt64.ofNat (cbRet ce b j) := rfl

private theorem cbRet_lt {b : Nat} (hb : b < 75) {j : Nat}
    (hj : (blockAt (cbAt ce).prog b).instructions.size = j) : cbRet ce b j < dataBase := by
  have ff := cbFileFacts ce
  have h := ShellAt.term_lt (cbAt ce) (b := b) (by rw [cbAt_size]; exact hb)
  rw [hj] at h
  have := ff.below
  simp only [cbAt_image, ff.size] at h
  unfold cbRet
  exact Nat.lt_of_lt_of_le h this

private theorem cbRet_text (b j : Nat) :
    fileBase + ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ cbRet ce b j := by
  have ff := cbFileFacts ce
  have := ff.textEnd; have := ff.dataEnd
  unfold cbRet
  omega

/-- Driver of `cx_init` at block 8 (`cbRet ce 8 10`). -/
def cbInitDriver (s₀ : ByteEval.State) : Driver :=
  { bytesDriverAt input.layout ce.plan.placement.textOffset (cbRet ce 8 10)
      s₀.core.memory.bytes s₀.flags s₀.core.registers with
    otherXmm := s₀.core.xmms }

/-- Root call site at block 10 (`cbRet ce 10 11`). -/
def cbRootSite (c : Core) (fl : ByteEval.Flags) : Driver.Site :=
  ⟨UInt64.ofNat (cbRet ce 10 11), fl, ((c.registers.set .r10 0).set .r11 0).set .rax 0, c.xmms⟩

theorem cbInitDriver_ok (s₀ : ByteEval.State) :
    (cbInitDriver ce s₀).Ok ce.plan.placement.textSize := by
  have ff := cbFileFacts ce
  have hhi : cbRet ce 8 10 < dataBase :=
    cbRet_lt ce (by decide) (by rw [cbAt_prog, cb_block_bytes _ (by decide) (by decide),
      Bytes.BBk.block_callInit]; rfl)
  have h := (bytesDriverAt_canonicalOk input.layout ff.layoutCheck (cbRet_text ce 8 10) hhi
    s₀.core.memory.bytes s₀.flags s₀.core.registers).toOk
  exact ⟨h.aligned, h.minSize, h.below, h.spAlign, h.spTop, h.budgetMin, h.spLow, h.apart, h.retOut⟩

theorem cbRootDriver_ok (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) :
    ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).Ok ce.plan.placement.textSize := by
  have ff := cbFileFacts ce
  have hhi : cbRet ce 10 11 < dataBase :=
    cbRet_lt ce (by decide) (by rw [cbAt_prog, cb_block_bytes _ (by decide) (by decide),
      Bytes.BBk.block_callRoot]; rfl)
  have h := (bytesDriverAt_canonicalOk input.layout ff.layoutCheck (cbRet_text ce 10 11) hhi
    s₀.core.memory.bytes fl c.registers).toOk
  exact (cbInitDriver_ok ce s₀).withSite h.retOut

theorem cbInitDriver_region (s₀ : ByteEval.State) :
    (cbInitDriver ce s₀).region.toNat = input.layout.regionStart ∧
    (cbInitDriver ce s₀).size.toNat = heap input.layout := by
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  exact ⟨toNat_small (by omega), toNat_small (by omega)⟩

theorem cbInitDriver_end (s₀ : ByteEval.State) :
    (cbInitDriver ce s₀).region.toNat + (cbInitDriver ce s₀).size.toNat < 2 ^ 63 := by
  obtain ⟨hr, hs⟩ := cbInitDriver_region ce s₀
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  omega

/-- `cbRenderAt` expressed directly at `(cbInitDriver ce s₀).region` and
`(cbInitDriver ce s₀).region + (cbInitDriver ce s₀).size`. -/
theorem cb_renderAt_driver (s₀ : ByteEval.State) :
    RenderAt (cbAt ce) B.render0 renderTargets (cbInitDriver ce s₀).region.toNat
      ((cbInitDriver ce s₀).region.toNat + (cbInitDriver ce s₀).size.toNat) := by
  obtain ⟨hr, hs⟩ := cbInitDriver_region ce s₀
  rw [hr, hs]
  exact cbRenderAt ce

theorem cb_sp_add8 (s₀ : ByteEval.State) :
    (cbInitDriver ce s₀).sp + 8 = UInt64.ofNat input.layout.stackTop := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  show UInt64.ofNat (input.layout.stackTop - 8) + UInt64.ofNat 8 = UInt64.ofNat input.layout.stackTop
  rw [← UInt64.ofNat_add, Nat.sub_add_cancel (by omega)]

theorem cbInitDriver_ctx_sub48 (s₀ : ByteEval.State) :
    (cbInitDriver ce s₀).ctx - 48 = UInt64.ofNat input.layout.regionStart + 16 := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  show ((UInt64.ofNat input.layout.regionStart + 64) - 48).toNat =
    (UInt64.ofNat input.layout.regionStart + 16).toNat
  have h64 : (UInt64.ofNat input.layout.regionStart + 64).toNat =
      input.layout.regionStart + 64 := by
    rw [show (64 : Word) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h64, show (48 : Word).toNat = 48 from rfl]; omega),
    h64, show (48 : Word).toNat = 48 from rfl,
    show (16 : Word) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  omega

/-- Outside both calls' mappings: below `dataBase` (the file), the shell scratch area, and from
the input buffer on (`inputBase`). -/
theorem cbDriver_unmapped (s₀ : ByteEval.State) {a : Word}
    (ha : a.toNat < dataBase ∨ inputBase input.layout ≤ a.toNat ∨
      OutsideSegments input.layout.segments a ∨
      (input.layout.stackTop ≤ a.toNat ∧ a.toNat < input.layout.shellTop)) :
    (cbInitDriver ce s₀).mapped a = false := by
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hreg : (UInt64.ofNat input.layout.regionStart).toNat = input.layout.regionStart :=
    toNat_small (by omega)
  have hsize : (UInt64.ofNat (heap input.layout)).toNat = heap input.layout :=
    toNat_small (by omega)
  have hbud : (UInt64.ofNat input.layout.budget).toNat = input.layout.budget :=
    toNat_small (by omega)
  have hsp : (UInt64.ofNat (input.layout.stackTop - 8)).toNat = input.layout.stackTop - 8 :=
    toNat_small (by omega)
  simp only [Driver.mapped, Driver.inRegion, Driver.inStack, cbInitDriver, bytesDriverAt,
    Layout.driverAt, hreg, hsize, hbud, hsp, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  rcases ha with ha | ha | ha | ha
  · exact ⟨.inl (by omega), .inl (by omega)⟩
  · exact ⟨.inr (by omega), .inr (by omega)⟩
  · have h1 := ha (dataBase, input.layout.stackArea) (by simp [Layout.segments])
    have h2 := ha (input.layout.regionStart, input.layout.regionArea) (by simp [Layout.segments])
    simp only at h1 h2
    refine ⟨?_, ?_⟩
    · rcases h2 with h2 | h2
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases h1 with h1 | h1
      · exact .inl (by omega)
      · exact .inr (by omega)
  · exact ⟨.inl (by omega), .inr (by omega)⟩

theorem cb_file_text :
    ∃ text, ELFRead.text? input.object = some text ∧
      (∀ i < text.size, ce.bytes[ce.plan.placement.textOffset + i]? = text[i]?) ∧
      ce.plan.placement.textOffset + text.size ≤ 2 ^ 64 := by
  have ff := cbFileFacts ce
  obtain ⟨parsed, hp, hsize, htext⟩ := ff.text
  have hd : dataBase = 268435456 := rfl
  have hfs : ce.plan.placement.fileSize =
      ce.plan.placement.shellOffset + ce.plan.placement.shellSize := rfl
  have := ff.below; have := ff.textEnd; have := ff.dataEnd
  refine ⟨parsed.text, by simp [ELFRead.text?, hp], fun i hi => htext i (hsize ▸ hi), by omega⟩

end Drivers

end IxCC.X86.Exe.CellsBytes
