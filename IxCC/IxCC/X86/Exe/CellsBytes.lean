import IxCC.X86.Exe.Bytes
import IxCC.X86.Exe.CellsCode

/-!
# The shell of a counted-cells standard-input executable (`ByteArray → Nat | Enum`)

The shell for `ixcc compile --nat-cells --stdin --exe FILE`. It is `X86.Exe.Bytes.shell` with
block `B.result` (12) redirecting even-word `.nat` results to `X86.Exe.Cells.renderBlocks` over
`[L.regionStart, Bytes.heapEnd L)` (the exact region `Bytes.bytesDriverAt` exposes to `cx_init`
and the root, keeping the input buffer `[Bytes.inputBase L, L.regionStart + L.region)` outside
every call and outside result rendering). At `.enum`, even words still jump to `B.message
.notValue`.

Read-only data (`Bytes.dataBytes`), confinement (`Bytes.filter`), input reading, `cx_init`,
`Bytes.layList` cell building, failure dispatch, and reporting are identical to `X86.Exe.Bytes`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.CellsBytes

open IxCC.X86
open IxCC.X86.Exe (Input Frame Checked Error ResultKind Layout initSymbol fileBase dataBase
  writeFor shellOk exportAt)
open IxCC.X86.Exe.Bytes (heapEnd resultKindOk)

/-! ## Block numbers and render targets -/

namespace B
/-- The first render block (`Cells.renderBlocks`), immediately following `Bytes.shell`'s 49 blocks. -/
def render0 : Nat := 49
end B

/-- Exit targets for `Cells.renderBlocks` inside the counted-cells standard-input shell. -/
def renderTargets : Cells.RenderTargets where
  notValue := Bytes.B.message .notValue
  heap := Bytes.B.message .heap
  write := Bytes.B.write
  exit := Bytes.B.exit

/-! ## The shell -/

/-- **The counted-cells standard-input shell**: `Bytes.shell s` with block `B.result` (12)
redirecting even-word `.nat` results to `Cells.renderBlocks B.render0` bounded by
`[s.layout.regionStart, Bytes.heapEnd s.layout)`, followed by those 26 render blocks (75 blocks
total). -/
def shell (s : Bytes.Spec) : Shell.Program :=
  let L := s.layout
  let resBlock : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .rax (.reg .rdx)),
        .instr (X86.Instr.mov .w64 .rcx (.reg .rdx)),
        .instr (X86.Instr.alu .and .w32 .rcx (.imm 1))]
      terminator := Terminator.compare { width := .w64, left := .rcx, right := .imm 0 } .eq
        (UInt32.ofNat (match s.result with
          | .nat => B.render0
          | .enum _ => Bytes.B.message .notValue))
        (UInt32.ofNat Bytes.B.tag) }
  let base := (Bytes.shell s).blocks.set! Bytes.B.result resBlock
  { blocks := base ++ Cells.renderBlocks B.render0 renderTargets L.regionStart (heapEnd L) }

/-! ## The executable -/

/-- The frame of a counted-cells standard-input executable: `shell` for `input`, calling
`cx_init` and then `input.root`, over `--exe`'s two zero-filled segments. -/
def frame (input : Input) : Frame where
  data := Bytes.dataBytes
  code := fun data => shell { result := input.result, root := input.root, layout := input.layout, data }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- A checked counted-cells standard-input executable: the frame's check, the layout and result
checks, the calls' return addresses inside the text's image, and the shell's text in the file as
the shell check establishes it (`Shell.Valid`). -/
structure CertifiedFor (f : Frame) (input : Input) where
  checked : Checked f input.object
  layoutOk : input.layout.check = true
  resultOk : resultKindOk input.result = true
  calls : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧ c.ret < dataBase
  shell : Shell.Valid (f.code (fileBase + checked.plan.placement.dataOffset)) checked.bytes
    checked.plan.placement.shellOffset (exportAt input.object checked.plan.placement)

/-- A checked counted-cells standard-input executable of `input`. -/
abbrev Certified (input : Input) := CertifiedFor (frame input) input

/-- Write the counted-cells standard-input executable of `input`, check it (`writeFor`'s check
and the shell check), and refuse if any check fails. -/
def writeChecked (input : Input) : Except Error (Certified input) :=
  if hL : input.layout.check = true then
    if hr : resultKindOk input.result = true then
      match writeFor (frame input) input.object with
      | .error e => .error e
      | .ok c =>
        if hc : ∀ x ∈ c.plan.calls,
            fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ x.ret ∧
            x.ret < dataBase then
          if hs : shellOk (frame input) input.object c.plan c.bytes = true then
            .ok (CertifiedFor.mk c hL hr hc (Shell.check_sound hs))
          else .error .invalidExecutable
        else .error .contract
    else .error .enumeration
  else .error .layout

/-! ## Portable x86-64 base-tier check -/

private def blockAllowsBase (b : Shell.Block) : Bool :=
  b.instructions.toList.all (Shell.Instr.allows .base) && Shell.termAllows .base b.terminator

private theorem renderBlocks_allows_base (base : Nat) (t : Cells.RenderTargets) (R E : Nat) :
    (Cells.renderBlocks base t R E).toList.all blockAllowsBase = true := by
  have hmov : ∀ r v, Shell.Instr.allows .base (.instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))) = true :=
    fun r v => Shell.allows_mov_base .w64 r (.imm (UInt64.ofNat v))
  have h1 : ∀ (a : Shell.Instr) (xs : List Shell.Instr),
      Shell.Instr.allows .base a = true → xs.all (Shell.Instr.allows .base) = true →
      (a :: xs).all (Shell.Instr.allows .base) = true := fun a xs ha hxs => by
    simp [ha, hxs]
  simp only [Cells.renderBlocks, blockAllowsBase, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | rfl
    | (repeat' apply h1
       all_goals first | rfl | exact hmov _ _)

private theorem list_all_set {α : Type} {p : α → Bool} {xs : List α} {i : Nat} {v : α}
    (hxs : xs.all p = true) (hv : p v = true) : (xs.set i v).all p = true := by
  rw [List.all_eq_true] at hxs ⊢
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
  · exact hxs x hmem
  · exact hv

/-- Every row of the counted-cells standard-input shell, including `Cells.renderBlocks` and all
branch flag producers, is a portable x86-64 (base tier) row. -/
theorem shell_allows_base (s : Bytes.Spec) : (shell s).allows .base = true := by
  have hbase : (Bytes.shell s).blocks.toList.all blockAllowsBase = true :=
    Bytes.shell_allows_base s
  let resBlock : Shell.Block :=
    { instructions := #[
        .instr (X86.Instr.mov .w64 .rax (.reg .rdx)),
        .instr (X86.Instr.mov .w64 .rcx (.reg .rdx)),
        .instr (X86.Instr.alu .and .w32 .rcx (.imm 1))]
      terminator := Terminator.compare { width := .w64, left := .rcx, right := .imm 0 } .eq
        (UInt32.ofNat (match s.result with
          | .nat => B.render0
          | .enum _ => Bytes.B.message .notValue))
        (UInt32.ofNat Bytes.B.tag) }
  have hres : blockAllowsBase resBlock = true := by
    simp only [resBlock, blockAllowsBase, List.all_cons, List.all_nil,
      Bool.and_eq_true, and_true, Shell.allows_mov_base, Shell.allows_alu_base,
      Shell.termAllows_compare_base]
  change ((shell s).blocks.toList.all blockAllowsBase) = true
  simp only [shell, Array.toList_append, List.all_append, Bool.and_eq_true]
  refine ⟨?_, renderBlocks_allows_base _ _ _ _⟩
  have hset : ((Bytes.shell s).blocks.set! Bytes.B.result resBlock).toList =
      (Bytes.shell s).blocks.toList.set Bytes.B.result resBlock := by
    simp only [Array.set!, Array.setIfInBounds]
    split
    · exact Array.toList_set ..
    · rename_i hlt
      exact (List.set_eq_of_length_le (Nat.le_of_not_lt hlt)).symm
  rw [hset]
  exact list_all_set hbase hres

end IxCC.X86.Exe.CellsBytes
