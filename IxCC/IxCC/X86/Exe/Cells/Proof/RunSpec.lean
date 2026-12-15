import IxCC.X86.Exe.Cells.Proof.Blocks

/-! # Shells holding `--exe`'s blocks, and the state after the argument loop

`ExeAt P s`: the checked shell `P` holds `--exe`'s shell for `s` (`X86.Exe.shell s`) in its blocks
0 to 47 except 6, 7, 9 and 12, and `--exe`'s read-only data at `s.data` in its file. The run
lemmas of those blocks (`Cells/Proof/Run*.lean`) are stated over `ExeAt`; the cells shell is an
instance (`cellsExeAt`).

`ArgsDone`: what the cells shell's argument loop leaves for the calls and the placement: the
shell's registers, each argument's slot (`slotWord`), the file and the initial stack's argument
block intact. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process

/-- `P` holds `--exe`'s shell for `s` except blocks 6, 7, 9 and 12, with `--exe`'s read-only data
at `s.data`, for a layout the writer accepts. -/
structure ExeAt (P : ShellAt) (s : Spec) : Prop where
  size : 48 ≤ P.prog.blocks.size
  block : ∀ b, b < 48 → b ≠ 6 → b ≠ 7 → b ≠ 9 → b ≠ 12 → blockAt P.prog b = blockAt (X86.Exe.shell s) b
  arity : s.arity ≤ 5
  resultOk : resultKindOk s.result = true
  layout : s.layout.check = true
  regionEnd : s.layout.regionStart + s.layout.regionArea ≤ 2 ^ 47
  below : fileBase + P.image.size ≤ dataBase
  dataLo : fileBase ≤ s.data
  data : ∀ i < (X86.Exe.dataBytes s.arity s.data).size,
    P.image[s.data - fileBase + i]? = (X86.Exe.dataBytes s.arity s.data)[i]?

/-- The memory holds `P`'s file at `fileBase`. -/
def FileIn (P : ShellAt) (m : Memory) : Prop :=
  ∀ i < P.image.size, m.bytes (UInt64.ofNat (fileBase + i)) = P.image[i]!

/-- The word the cells shell stores in an argument's slot before `cx_init`: the tagged word
`2n + 1` below `2^63`, else `0` (placed after `cx_init`). -/
def slotWord (n : Nat) : Word := if n < 2 ^ 63 then UInt64.ofNat (2 * n + 1) else 0

/-- The machine after the cells shell's argument loop, for the initial stack at `sp0` holding
`args`, read as the naturals `ns`: `rbp`/`r13` the stack top, `r12` the `argv` array, `r14` the
region, `rsp` the shell's stack top; slot `k` (at `stackTop + 8k`) holds `slotWord ns[k]` (`0`
past the arguments); the file and the argument block (outside the data segments) intact. -/
structure ArgsDone (P : ShellAt) (s : Spec) (sp0 : Word) (args : List (List Nat)) (ns : List Nat)
    (c : Core) : Prop where
  rbp : c.readReg .rbp = UInt64.ofNat s.layout.stackTop
  r12 : c.readReg .r12 = sp0 + 8
  r13 : c.readReg .r13 = UInt64.ofNat s.layout.stackTop
  r14 : c.readReg .r14 = UInt64.ofNat s.layout.regionStart
  rsp : c.readReg .rsp = UInt64.ofNat s.layout.shellTop
  slots : ∀ k < 5, c.memory.read64 (UInt64.ofNat (s.layout.stackTop + 8 * k)) = (ns[k]?.map slotWord).getD 0
  file : FileIn P c.memory
  argv : ArgBlock c.memory sp0 args (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a)

/-! ## Facts of an `ExeAt` shell -/

namespace ExeAt

variable {P : ShellAt} {s : Spec}

theorem lt (hE : ExeAt P s) {b : Nat} (hb : b < 48 := by decide) : b < P.prog.blocks.size := by
  have := hE.size
  omega

theorem numbers (hE : ExeAt P s) :
    let L := s.layout
    256 ≤ L.stackArea ∧
    L.stack + 256 ≤ L.stackArea ∧
    L.stackTop = dataBase + L.stackArea - 256 ∧
    L.shellTop = dataBase + L.stackArea ∧
    L.regionStart = dataBase + L.stackArea + 0x1000 ∧
    L.region ≤ L.regionArea ∧
    L.regionStart + L.regionArea ≤ 2 ^ 47 ∧
    8192 ≤ L.stack ∧ 4096 ≤ L.region ∧ 64 ≤ L.budget ∧ L.budget = L.stack - 4096 := by
  have hL := hE.layout
  simp only [Layout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨_, hs⟩, hr⟩, _⟩ := hL
  have hsa : s.layout.stack + 256 ≤ s.layout.stackArea := by
    simp only [Layout.stackArea, pageAlign, scratch]; omega
  have hra : s.layout.region ≤ s.layout.regionArea := by
    simp only [Layout.regionArea, pageAlign]; omega
  refine ⟨by omega, hsa, rfl, rfl, rfl, hra, hE.regionEnd, hs, hr, ?_, rfl⟩
  simp only [Layout.budget, stackReserve]; omega

end ExeAt

/-- The cells shell holds `--exe`'s blocks and data. -/
theorem cellsExeAt {input : X86.Exe.Input} (ce : Certified input) : ExeAt (cellsAt ce) (cellsSpec ce) := by
  have ff := cellsFileFacts ce
  refine ⟨by rw [cellsAt_size]; decide, fun b hb h6 h7 h9 h12 => cells_block_exe _ hb h6 h7 h9 h12,
    ff.arity, ff.resultOk, ff.layoutCheck, ff.regionEnd, ?_, Nat.le_add_right _ _, ?_⟩
  · show fileBase + ce.bytes.size ≤ dataBase
    rw [ff.size]; exact ff.below
  · intro i hi
    change i < (X86.Exe.dataBytes input.arity (fileBase + ce.plan.placement.dataOffset)).size at hi
    show ce.bytes[fileBase + ce.plan.placement.dataOffset - fileBase + i]? = _
    rw [Nat.add_sub_cancel_left]
    have hsz := tableOffset_ge input.arity (fileBase + ce.plan.placement.dataOffset)
    have hds := dataBytes_size input.arity (fileBase + ce.plan.placement.dataOffset)
    rw [ff.data.2 i (by rw [← ff.data.1, hds]; omega)]
    exact dataBytes_prefix _ _ _ hi

end IxCC.X86.Exe.Cells
