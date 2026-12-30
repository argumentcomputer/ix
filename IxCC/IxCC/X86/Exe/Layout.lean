import IxCC.X86.Exe.LayoutBase
import IxCC.X86.Driver

/-!
# The standalone executable's memory layout, and the driver contract it gives

A standalone executable is one static ELF file mapped at `fileBase` (read and
execute: the headers, the object's text, the shell's read-only data and the
shell), and one zero-filled segment at `dataBase` (read and write) that no
file bytes back. The zero-filled segment holds the program stack at its
bottom, `[dataBase, dataBase + stack)`, and the region above it,
`[dataBase + stack, dataBase + stack + region)`. Nothing below `dataBase`
down to the end of the file is mapped, so a stack that ran past its bottom
would fault rather than reach other memory. The loader sets all of this up;
the shell makes no system call for memory.

**What the shell is meant to establish** (the instance of `X86.Driver` that
`Layout.driver` builds): the object's text at `fileBase + textOffset`; the
region at `regionStart` of `region` bytes; the stack budget `stack − 4096`
(as the native suites' test executables pass it), stored by the shell at
`region + 16` before `cx_init`; each call entered with `rsp = stackTop − 8`
(the shell sets `rsp` to `stackTop`, 16-aligned, and `call` pushes the
return address); the region's bytes before `cx_init` are the loader's zeros
with that one word stored (`init` is zero, and `Driver.initBytes` adds the
budget). `driver_canonicalOk` proves that for every layout `check` accepts,
the arithmetic clauses of the contract (`Driver.Ok` and the canonical
user-space extension `Driver.CanonicalOk`) hold, whatever the return address
as long as it lies after the object's text and below the zero-filled segment,
which is where the shell's call sites are. That the shell's code realises
this driver (that it really enters each call in `Driver.core`'s state and
does not touch the region between the calls) is not proved here; the shell is
trusted code (`docs/trusted-extern-ledger.md`).

**Two call sites.** `X86.Linked` runs `cx_init` and the root from one
`Driver`, so with one return address `ret`, one flags value and one register
file `other` for both calls. The shell calls them from two call sites (two
return addresses, `driver` at each) and enters them with different
caller-saved registers. `X86.LinkedAt` models such a caller: the root is
called from a `Driver.Site` of its own, and the object theorems hold for it
(`Recheck.sound_at`, `RcReplay.soundUnified_at`).
-/

namespace IxCC.X86.Exe

namespace Layout

/-- The driver the shell gives a call whose return address is `ret`, for
object text at file offset `textOffset`, with arbitrary initial memory `init`,
flags `flags`, and other registers `other`. -/
def driverAt (L : Layout) (textOffset ret : Nat) (init : Word → UInt8)
    (flags : ByteEval.Flags) (other : GPR → Word) : Driver where
  base := UInt64.ofNat (fileBase + textOffset)
  region := UInt64.ofNat L.regionStart
  size := UInt64.ofNat L.region
  budget := UInt64.ofNat L.budget
  sp := UInt64.ofNat (L.stackTop - 8)
  ret := UInt64.ofNat ret
  init
  flags
  other

/-- The driver the shell gives a call whose return address is `ret`, for
object text at file offset `textOffset` (zero-filled initial memory). -/
def driver (L : Layout) (textOffset ret : Nat) : Driver :=
  L.driverAt textOffset ret (fun _ => 0) {} (fun _ => 0)

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-- **The layout keeps the driver contract** for any initial memory, flags, and
other registers: for a layout `check` accepts, object text below the return
address and a return address below the zero-filled segments, `driverAt`
satisfies every clause of `Driver.CanonicalOk`. -/
theorem driverAt_canonicalOk (L : Layout) (hL : L.check = true) {textOffset textSize ret : Nat}
    (hText : fileBase + textOffset + textSize ≤ ret) (hRet : ret < dataBase)
    (init : Word → UInt8) (flags : ByteEval.Flags) (other : GPR → Word) :
    (L.driverAt textOffset ret init flags other).CanonicalOk textSize := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨h16, hs⟩, hr⟩, hmax⟩ := hL
  simp only [maxDataBytes] at hmax
  have hd : dataBase = 268435456 := rfl
  have hf : fileBase = 4194304 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := by
    simp only [stackArea, pageAlign]
    omega
  have hsa_hi : L.stackArea < L.stack + scratch + 4096 := by
    simp only [stackArea, pageAlign]
    omega
  have hsa_16 : L.stackArea % 16 = 0 := by
    simp only [stackArea, pageAlign]
    omega
  have hbase : (UInt64.ofNat (fileBase + textOffset)).toNat = fileBase + textOffset :=
    toNat_small (by omega)
  have hreg : (UInt64.ofNat L.regionStart).toNat = L.regionStart :=
    toNat_small (by simp only [regionStart]; omega)
  have hsize : (UInt64.ofNat L.region).toNat = L.region := toNat_small (by omega)
  have hbud : (UInt64.ofNat L.budget).toNat = L.budget :=
    toNat_small (by simp only [budget, stackReserve]; omega)
  have hsp : (UInt64.ofNat (L.stackTop - 8)).toNat = L.stackTop - 8 :=
    toNat_small (by simp only [stackTop]; omega)
  have hret : (UInt64.ofNat ret).toNat = ret := toNat_small (by omega)
  have hsub : (UInt64.ofNat ret - UInt64.ofNat (fileBase + textOffset)).toNat =
      ret - (fileBase + textOffset) := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hret, hbase]
    · rw [UInt64.le_iff_toNat_le, hret, hbase]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [driverAt, hbase, hreg, hsize, hbud, hsp, hret, hsub] <;>
    (try simp only [regionStart, stackTop, budget, stackReserve]) <;>
    omega

/-- **The layout keeps the driver contract** (`L.driver` specialization of
`driverAt_canonicalOk`). -/
theorem driver_canonicalOk (L : Layout) (hL : L.check = true) {textOffset textSize ret : Nat}
    (hText : fileBase + textOffset + textSize ≤ ret) (hRet : ret < dataBase) :
    (L.driver textOffset ret).CanonicalOk textSize :=
  L.driverAt_canonicalOk hL hText hRet (fun _ => 0) {} (fun _ => 0)

/-- The default layout (an 8 MiB stack and a 64 MiB region) is accepted. -/
theorem default_check : ({} : Layout).check = true := by decide

end Layout

end IxCC.X86.Exe
