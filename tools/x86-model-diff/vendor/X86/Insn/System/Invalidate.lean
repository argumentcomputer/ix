-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Machine.Guest.TlbFlush
public import X86.Machine.Guest.GuestTlb
public import X86.Insn.ReadWrite
public import X86.Sem.PageRoot

/-! Instructions that drop cached translations. SDM 3A 5.10.4.1, APM 2 5.5.3. -/

@[expose] public section
namespace X86

def CpuModel.asidCount (c : CpuModel) : Bits 32 := (c.cpuid 0x8000000A 0).ebx

namespace Insn
open Sem

def invalidate (v : TlbOp) : Sem Unit := changeTlbAfter (fun r => r) v

/-- A non-canonical address does nothing, so it may not serialize. With EFER.UAIE, an address in DS
or ES first loses its tag. SDM 2 and APM 3 INVLPG, APM 2 5.10.2. -/
def execInvlpg (a : Address) : Sem Unit := do
  let r ← regs
  let whole ← linearStart a
  let drops := r.efer.uaie && (a.seg == .ds || a.seg == .es)
  let la := if drops then Segmentation.untag r whole else whole
  when (Segmentation.canonical r la) (invalidate (.invlpg la))

/-- Nothing is cached for an address that paging cannot use. SDM 3A 4.5.4. -/
def invalidatePageIn (pcid : Bits 12) (la : Bits 64) : Sem Unit := do
  if Walk.translatable (← regs).paging la then invalidate (.invpcidAddress pcid la) else serialize

/-- Kinds 0 to 3 drop one address, one context, everything, and all but global pages. -/
def execInvpcid (kind context la : Bits 64) : Sem Unit := do
  let pcid := context.slice 0 12
  gpIf (context >>> 12 != 0#64)
  gpIf (!kind.bit 1 && !(← regs).cr4.pcide && pcid != 0#12)
  match kind.bit 1, kind.bit 0 with
  | false, false => do
    gpIf (!(← cpu).canonical la)
    invalidatePageIn pcid la
  | false, true => invalidate (.invpcidContext pcid)
  | true, false => invalidate .dropAll
  | true, true => invalidate .dropAllButGlobal

/-- Guest 0 is the host. In the running space, other contexts may keep the page.
APM 2 5.5.3, 15.16.2 and 15.25.1. -/
def execInvlpga (guest : Bits 32) (la : Bits 64) : Sem Unit := do
  let r := (← regs).paging
  if guest == r.asid then
    invalidate (.flush { TlbFlush.invlpga guest la .guestTables with pcid := some r.pcid })
  else do
    let spares ← shows .invlpgaSparesNested
    invalidate (.flush (.invlpga guest la (if spares then .nothing else .guestTables)))

/-- The operands of INVLPGB. APM 3 INVLPGB. -/
structure Invlpgb where
  rax : Bits 64
  (ecx edx : Bits 32)

namespace Invlpgb

def validVa (x : Invlpgb) : Bool := x.rax.bit 0
def validPcid (x : Invlpgb) : Bool := x.rax.bit 1
def validAsid (x : Invlpgb) : Bool := x.rax.bit 2
def includeGlobal (x : Invlpgb) : Bool := x.rax.bit 3
def finalOnly (x : Invlpgb) : Bool := x.rax.bit 4
/-- Nested translations, an option that needs EFER bit 24, then reserved bits. -/
def options (x : Invlpgb) : Bits 7 := x.rax.slice 5 7
def extraPages (x : Invlpgb) : Nat := x.ecx.field 0 16
def largeStride (x : Invlpgb) : Bool := x.ecx.bit 31
def asid (x : Invlpgb) : Nat := x.edx.field 0 16
def pcid (x : Invlpgb) : Bits 12 := x.edx.slice 16 12

/-- The addresses named, until they wrap; only the first if it is not aligned to the stride. -/
def addresses (x : Invlpgb) (size : Size) : List (Bits 64) :=
  let stride := if x.largeStride then 512 * pageBytes else pageBytes
  let more := if x.rax.toNat % stride <ᵇ pageBytes then x.extraPages else 0
  let all := (List.range (more + 1)).map fun k => x.rax.toNat + k * stride
  (all.filter (· <ᵇ 2 ^ size.bits)).map (Bits.ofNat 64)

/-- Global pages may stay if a context is named (AMD erratum 1455), and 4 MiB pages if an address
is. A guest reaches only itself. -/
def flush (x : Invlpgb) (r : Regs) (size : Size) : TlbFlush :=
  let pages := if x.validVa then some (x.addresses size) else none
  { pages := pages
    tables := if x.finalOnly then some [] else if r.efer.tce then pages else none
    pcid := if x.validPcid then some x.pcid else none
    globals := x.includeGlobal && !x.validPcid
    widePages := !x.validVa
    asids := if r.virt.inGuest then .only r.paging.asid
      else if x.validAsid then .only (Bits.ofNat 32 x.asid) else .all
    nested := if x.options.bit 0 then .bothTables else .guestTables }

/-- Every processor drops the translations by the end of the issuer's next TLBSYNC. Nothing is
cached for a non-canonical address. -/
def run (x : Invlpgb) (size : Size) : Sem Unit := do
  let c ← cpu
  let r ← regs
  let known := Bits.ofFlags 7 [(0, c.has .invlpgbNested), (1, r.efer.enhancedTlbi)]
  let asids := if r.efer.svme then c.asidCount.toNat else 0
  gpIf (x.options &&& ~~~known != 0#7 || c.addressLeaf.edx.field 0 16 <ᵇ x.extraPages)
  when (x.asid != 0) checkHiddenSvm
  gpIf (x.edx >>> (if r.cr4.pcide then 28 else 16) != 0#32 || asids <ᵇ x.asid)
  gpIf (r.cr0.pg && r.cr4.pse && !r.cr4.pae)
  mayGpIf (x.options.bit 1 || !Segmentation.canonical r x.rax || x.ecx.field 16 15 != 0)
  mayGpIf (!r.cr4.pae || (x.asid != 0 && x.asid == asids))
  let stray ← showsIf .invlpgbSeesHighBits ((r.gpr.get .rax).field 52 5 != x.rax.field 52 5)
  when (!x.validVa || (Segmentation.canonical r x.rax && !stray))
    (askPlatform (.invlpgb (x.flush r size)))

end Invlpgb
end Insn
end X86
