import IxCC.X86.Exe.ThreadShell
import IxCC.Sys.Thread.Model
import IxCC.X86.Exe.Process.Step

/-!
# Shared `ThreadShell` Region, Guard-Gap & Shell Address Definitions (`IxCC.X86.Exe.Thread.Defs`)

Factored out of `IxCC.X86.Exe.Thread.Proof` (keeping the exact `IxCC.X86.Exe.Thread.Proof`
namespace) so `ProverShell`, `IxckShell`, and `ConIxNativeElf` do not serialize behind the
5,800-line `ByteEval` proofs of `Thread.Proof`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.Proof

open IxCC.Sys.Thread
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell

/-- A `PT_LOAD` (`kind = 1`) ELF program header maps virtual address `a`. -/
def PhdrMapsAddr (ph : Read.ProgramHeader) (a : Nat) : Prop :=
  ph.kind = 1 ∧ ph.address ≤ a ∧ a < ph.address + ph.memorySize

/-- Address `a` lies inside one of `ThreadLayout`'s 4 KiB unmapped MMU guard pages:
- Control-to-slice-0 guard page `[ctrlBase + ctrlArea, stackStart 0)`;
- Any worker `i < maxThreads`'s stack-to-heap guard page `[stackStart i + stackArea, regionStart i)`;
- Any worker `i < maxThreads`'s inter-slice guard page `[regionStart i + regionArea, stackStart (i + 1))`. -/
def InGuardGap (L : ThreadLayout) (a : Nat) : Prop :=
  (ctrlBase + L.ctrlArea ≤ a ∧ a < L.stackStart 0) ∨
  (∃ i < L.maxThreads, L.stackStart i + L.stackArea ≤ a ∧ a < L.regionStart i) ∨
  (∃ i < L.maxThreads, L.regionStart i + L.regionArea ≤ a ∧ a < L.stackStart (i + 1))

/-- Worker `i`'s contiguous stack segment `[stackStart i, stackStart i + stackArea)`. -/
def stackSegment (L : ThreadLayout) (i : Nat) : Segment :=
  ⟨L.stackStart i, L.stackArea⟩

/-- Worker `i`'s contiguous heap region segment `[regionStart i, regionStart i + regionArea)`. -/
def regionSegment (L : ThreadLayout) (i : Nat) : Segment :=
  ⟨L.regionStart i, L.regionArea⟩

/-- Worker `i`'s 64-byte cache-line-aligned slot `[slotAddr i, slotAddr i + 64)`. -/
def slotSegment (i : Nat) : Segment :=
  ⟨ThreadLayout.slotAddr i, slotStride⟩

/-- Complete writable footprint owned exclusively by worker `i`:
`stackSegment L i ∪ regionSegment L i ∪ slotSegment i`. -/
def workerRegion (L : ThreadLayout) (i : Nat) : Region :=
  (Region.ofSegment (stackSegment L i)).union
    ((Region.ofSegment (regionSegment L i)).union (Region.ofSegment (slotSegment i)))

/-- Shared read-only address space during parallel execution:
- all addresses below `dataBase` (`.text`, `.rodata` at `rodataBase`, shell rodata / seccomp BPF);
- the 64-byte immutable launch-argument header `[ctrlBase, ctrlBase + 64)`;
- the widened frozen read-only shared input window `[sharedInputBase, sharedInputEnd)` (`1 TiB`). -/
def roMem (a : Nat) : Prop :=
  a < dataBase ∨ (ctrlBase ≤ a ∧ a < ctrlBase + 64) ∨ (sharedInputBase ≤ a ∧ a < sharedInputEnd)

/-- Virtual address of block `b` inside shell `p` loaded at file offset `origin`. -/
def blockAddr (p : Shell.Program) (origin b : Nat) : Word :=
  UInt64.ofNat (fileBase + (origin + Shell.blockOffset p b))

/-- Virtual address of instruction `j` inside block `b` (`blk`) of shell `p` at `origin`. -/
def instrAddr (p : Shell.Program) (origin b : Nat) (blk : Shell.Block) (j : Nat) : Word :=
  UInt64.ofNat (fileBase + (origin + Shell.blockOffset p b + Shell.instrOffset blk j))

/-- A `ud2` (`0F 0B`) trap instruction resides at virtual address `rip` in `image`. -/
def ud2At (image : ByteArray) (rip : Word) : Prop :=
  image[(rip - Process.fetchBase).toNat]? = some 0x0f ∧
  image[(rip - Process.fetchBase).toNat + 1]? = some 0x0b

end IxCC.X86.Exe.Thread.Proof
