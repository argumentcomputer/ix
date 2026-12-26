/-!
# Base Layout Constants and Sizes for Standalone Executables (`IxCC.X86.Exe.LayoutBase`)

Pure address constants and `Layout` geometry (zero `X86.Driver` dependency), shared by
`X86.Exe.Code`, `X86.Exe.Process.Step`, and `X86.Exe.Layout`.
-/

namespace IxCC.X86.Exe

/-- Where the file is mapped. -/
def fileBase : Nat := 0x400000

/-- Fixed page-aligned virtual address where an object's `.rodata` section (compiled-in
VK digests, SRS anchors, static `ByteArray`/`String`/`BigNat` cells) is mapped strictly
read-only (`PF_R`, non-writable and non-executable). Strictly between `fileBase` (4 MiB)
and `dataBase` (256 MiB), leaving 124 MiB for the RX image and 128 MiB for `.rodata`. -/
def rodataBase : Nat := 0x08000000

/-- Where the zero-filled segment (the stack, then the region) starts. -/
def dataBase : Nat := 0x10000000

theorem rodataBase_aligned_page : rodataBase % 0x1000 = 0 := by decide
theorem rodataBase_aligned_8 : rodataBase % 8 = 0 := by decide
theorem fileBase_lt_rodataBase : fileBase < rodataBase := by decide
theorem rodataBase_lt_dataBase : rodataBase < dataBase := by decide

/-- The part of the stack the budget leaves for the export wrapper's frame and
the largest frameless leaf's slack, as the native suites' test executables
leave it. -/
def stackReserve : Nat := 4096

/-- The largest stack plus region the writer accepts (1 TiB), which keeps every
address below `2^47`. -/
def maxDataBytes : Nat := 2 ^ 40

/-- Unmapped guard page between the stack segment and the heap region (`BE-4`). -/
def guardGap : Nat := 0x1000

/-- Dedicated 256-byte scratch and shell-stack area above the program call stack
(unified with `X86.Exe.Machine.scratch`), holding the 5 parsed argument words
(`[0..40)`), the 64-byte decimal render buffer (`[40..104)`), and the shell's
own call stack (`[104..256)`). -/
def scratch : Nat := 256

/-- Round `n` up to a multiple of the 4 KiB page size. -/
def pageAlign (n : Nat) : Nat := (n + 0x1000 - 1) / 0x1000 * 0x1000

/-- The sizes of the stack and the region, in bytes. The defaults are the C
driver's. -/
structure Layout where
  stack : Nat := 8 * 2 ^ 20
  region : Nat := 64 * 2 ^ 20
  deriving BEq, Repr, Inhabited

namespace Layout

/-- Page-aligned size of the stack `PT_LOAD` segment (program stack + 256-byte
dedicated shell scratch/stack area). -/
def stackArea (L : Layout) : Nat := pageAlign (L.stack + scratch)
/-- Page-aligned size of the heap-region `PT_LOAD` segment. -/
def regionArea (L : Layout) : Nat := pageAlign L.region
/-- Top of the program's call stack (16-aligned; base of the 256-byte shell scratch). -/
def stackTop (L : Layout) : Nat := dataBase + L.stackArea - scratch
/-- Top of the shell's own call stack (end of the stack `PT_LOAD` segment). -/
def shellTop (L : Layout) : Nat := dataBase + L.stackArea
def regionStart (L : Layout) : Nat := dataBase + L.stackArea + guardGap
def budget (L : Layout) : Nat := L.stack - stackReserve
def dataSize (L : Layout) : Nat := L.stack + L.region

/-- The two zero-filled RW segments: the stack segment, then an unmapped
`0x1000` guard page, then the heap region segment (`BE-4`). -/
def segments (L : Layout) : List (Nat × Nat) :=
  [(dataBase, L.stackArea), (L.regionStart, L.regionArea)]

/-- The sizes the writer accepts: a stack that is a multiple of 16 and at least
8 KiB (as the native suites' test executables require), a region of at least
`cx_init`'s 4 KiB, and together at most `maxDataBytes`. -/
def check (L : Layout) : Bool :=
  L.stack % 16 == 0 && decide (8192 ≤ L.stack) && decide (4096 ≤ L.region) &&
    decide (L.stack + L.region ≤ maxDataBytes)

end Layout

end IxCC.X86.Exe
