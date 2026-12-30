-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access
public import X86.Machine.Guest.GuestTlb

/-! Loading CR3 under PAE paging reads the four top entries. SDM 3A 5.4.1, APM 2 5.5.3. -/

@[expose] public section
namespace X86.Sem

/-- The low bits of CR3 that count without context identifiers: two cache controls, and under PAE
paging part of the address. -/
def usedRootBits (r : Paging) : Bits 12 := if Walk.topLevel r == .paePdpt then 0xFF8#12 else 0x18#12

/-- The physical address of a guest-physical one. Without nested paging they are equal. -/
def hostAddress (a : PAddr) (kind : AccessKind) : Sem PAddr := do
  if (← regs).paging.nested.isSome then lift (Physical.translatePhysical a kind) else pure a

/-- The top entries, if `r` loads them. APM 2 15.25.10, SDM 3C 32.4.6.2. -/
def pdptes (r : Paging) : Sem (List PageEntry) :=
  if !r.usesPae || r.usesNpt then pure [] else do
    let table ← hostAddress (Walk.topTable r) .read
    when (!r.usesEpt && r.onApicAccessPage table) (stuck .controlBlock)
    when (!(← ask (.virt (.isRam table)))) (stuck .memory)
    parAll ((List.range 4).map fun i => load 64 (List.range' (table + 8 * i) 8))

/-- 32-bit paging with the upper half of CR3 set is not modelled where that half may count. -/
def checkShortRoot (r : Paging) : Sem Unit := do
  let wide := r.cr0.pg && !r.cr4.pae && r.cr3.frame >>> 20 != 0#40
  stuckIf (wide && (← quirk .shortPagingWideRoot))

/-- The top entries with reserved bits. -/
def badPdptes (r : Paging) (top : List PageEntry) : Sem (List PageEntry) := do
  let c ← cpu
  pure (top.filter fun e => PageEntry.hasReservedBit e c r .paePdpt)

def keepPdptes (top : List PageEntry) : Sem Unit := do
  when ((← regs).paging.usesEpt && !top.isEmpty)
    (persist fun r => { r with virt.space.pdptes := top })

def dropPdptes : Sem Unit := do when (← regs).paging.usesPae (ask (.changeTlb .dropPdptes))

/-- Run when an exception is raised (`Tlb.afterFault`). Faults in the second table are left to
`TlbOp.settle`. -/
def dropFaulted : Exception → Sem Unit
  | .pageFault _ _ (.nested _) => pure ()
  | .pageFault la acc _ => ask (.changeTlb (.faulted la acc))
  | _ => pure ()

/-- Change the registers, then the cached translations. Older stores reach memory first. -/
def changeTlbAfter (change : Regs → Regs) (v : TlbOp) : Sem Unit := do
  fence .drain
  persist change
  ask (.changeTlb v)
  serialize

end X86.Sem
