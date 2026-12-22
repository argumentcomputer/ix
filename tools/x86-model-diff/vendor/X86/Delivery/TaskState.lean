-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.PageRoot
public import X86.Delivery.Tss

/-! The registers that a task switch saves in one task-state segment and loads from another.
SDM 3A 10.2.1 and 10.3, APM 2 12.2.4 and 12.3.2. -/

@[expose] public section
namespace X86
open Sem

inductive TaskField
  | root | ip | flags | localTable
  | general (g : Gpr)
  | selector (seg : Seg)
  deriving DecidableEq

namespace Tss

def fieldsAfterRoot (segments : List Seg) : List TaskField :=
  [.ip, .flags] ++ (List.range 8).map (fun i => .general (.ofNumber i))
    ++ segments.map .selector ++ [.localTable]

/-- The registers in slot order. -/
def fields (t : Tss) : List TaskField :=
  match t.size with
  | .b16 => fieldsAfterRoot [.es, .cs, .ss, .ds]
  | .b32 => .root :: fieldsAfterRoot Seg.all

/-- The registers follow the link and the three stacks. -/
abbrev firstField : Nat := 7

def slots (t : Tss) : List (Nat × TaskField) :=
  (List.range' firstField t.fields.length).zip t.fields

def slotOf (t : Tss) (f : TaskField) : Nat := firstField + (t.fields.takeWhile (· != f)).length

def afterFields (t : Tss) : Nat := firstField + t.fields.length

/-- All the slots may be checked for writing. A 32-bit task has one more, with the trap bit. -/
def probe (t : Tss) : Sem Unit :=
  let count := if t.size == .b16 then t.afterFields else t.afterFields + 1
  maybe (void (t.locate 0 (count * t.bits) .write))

/-- An effect of a task switch that a manual allows and not every chip has. -/
def whenEffectsFree (m : Sem Unit) : Sem Unit := do when (← showsBare .taskEffectsFree) m

/-- CR3 and the local table are saved by APM 2 12.3.1 but not by APM 2 12.2.4. -/
def save (t : Tss) (slot : Nat) : TaskField → Sem Unit
  | .root => do whenEffectsFree (t.write slot (← regs).cr3.toBits)
  | .ip => do t.write slot (← regs).rip
  | .flags => do t.write slot (← regs).rflags
  | .localTable => do whenEffectsFree (t.writeSelector slot (← regs).ldtr.selector)
  | .general g => do t.write slot (← gpr g)
  | .selector seg => do t.writeSelector slot ((← regs).segment seg).selector

/-- Unused bits may fault as in a move to CR3. Reserved bits in the top entries of PAE paging are
not modelled. -/
def setRoot (v : Bits 64) : Sem Unit := do
  let used := v.splice 0 (v.slice 0 12 &&& usedRootBits (← regs).paging)
  when (used != v && (← quirk .unusedControlBitsLoose)) (whenEffectsFree gp)
  let kept := if ← showsBare .taskEffectsFree then used else v
  persist fun r => { r with cr3 := .ofBits kept }
  let top ← pdptes (← regs).paging
  stuckUnless (← badPdptes (← regs).paging top).isEmpty
  keepPdptes top
  dropPdptes
  ask (.changeTlb (.invpcidContext 0#12))

/-- Takes effect at once. The SDM skips the load if paging is off or nothing changes. -/
def loadRoot (v : Bits 64) : Sem (Regs → Regs) := scratch do
  let r ← regs
  if !r.cr0.pg then whenEffectsFree (setRoot v)
  else if v.slice 0 32 != r.cr3.toBits.slice 0 32 then setRoot v
  else maybe (setRoot v)
  let loaded := (← regs).cr3
  pure fun s => { s with cr3 := loaded }

/-- The bits of the register above the slot are any value if `free`, else those of `fill`. -/
def widen (t : Tss) (free : Sem Bool) (fill v : Bits 64) : Sem (Bits 64) := do
  let rest := 64 - t.bits
  let high ← if ← free then anyBits rest else pure (fill.slice t.bits rest)
  pure (v.splice t.bits high)

/-- Load a register from the value of its slot. Unless `free`, a 16-bit slot sets bits 16 to 31 of
a general register. -/
def assign (t : Tss) (free : Sem Bool) (v : Bits 64) : TaskField → Sem (Regs → Regs)
  | .root => loadRoot v
  | .ip => pure fun r => { r with rip := v }
  | .flags => do
    let wide ← t.widen free 0#64 v
    let system := { SystemFlags.ofBits wide with vm := (SystemFlags.ofBits v).vm }
    pure fun r => { r with flags := .ofBits v, systemFlags := system }
  | .localTable =>
    pure fun r => { r with ldtr.selector := .ofBits (v.slice 0 16) }
  | .general g => do
    let wide ← t.widen free 0xFFFFFFFF#64 v
    pure fun r => { r with gpr := r.gpr.set g wide }
  | .selector seg =>
    pure fun r => r.setSegment seg { r.segment seg with selector := .ofBits (v.slice 0 16) }

def readField (t : Tss) (slot : Nat) : TaskField → Sem (Bits 64)
  | .localTable | .selector _ => do return Bits.zext 64 (← t.readSelector slot).toBits
  | _ => t.read slot

def restore (t : Tss) (slot : Nat) (f : TaskField) : Sem (Regs → Regs) := do
  t.assign (showsBare .taskEffectsFree) (← t.readField slot f) f

/-- Reads `n` bits of the slot. -/
def trapsOnEntry (t : Tss) (n : Nat) : Sem Bool := do
  if t.size == .b16 then pure false else do
    pure ((← load n (← t.locate t.afterFields n .read)).bit 0)

/-- A null selector may have nothing to update. The selector's table bit is ignored. -/
def release (t : Tss) : Sem Unit :=
  let clear := void (markBusy { t.selector with isLocal := false } false)
  if t.selector.isNull then maybe clear else clear

def loadLocal (present : Descriptor → Bool) : Sem Unit := do
  let s := (← regs).ldtr.selector
  let invalid := Exception.invalidTss ⟨.segment s, false⟩
  raiseIf s.isLocal invalid
  if s.isNull then modifyRegs fun r => { r with ldtr := .empty s } else do
    let d ← readDescriptor s 0 false
    raiseIf (d.type != Descriptor.localTable || !present d) invalid
    modifyRegs fun r => { r with ldtr := d.systemSegment s }

/-- An absent stack may be reported before its level is checked. APM 2 8.2.11 lists no privilege
check for data. -/
def checkedSegment (s : Selector) : Seg → Sem Segment
  | .cs => loadSegment s false (fun d => d.isCode && d.runsAt s.rpl) .segmentNotPresent
  | .ss => do
    maybe (void (loadSegment s false Segment.writable .stackFault))
    loadStack s
  | seg => do
    let strict ← if s.isNull then pure true else anyBool
    if strict then loadData seg s else loadSegment s false Segment.readable .segmentNotPresent

/-- The new local table may be used before it is found to be absent. -/
def enterSegment (seg : Seg) : Sem (Regs → Regs) := do
  let r ← regs
  let s := (r.segment seg).selector
  let x ← if r.inV86Mode then pure (.v86 s) else do
    when s.isLocal (loadLocal fun _ => true)
    checkedSegment s seg
  pure fun r => r.setSegment seg x

/-- A segment that the task does not hold may be loaded again, kept or made unusable. -/
def enterUnsaved (seg : Seg) : Sem (Regs → Regs) := do
  let x := (← regs).segment seg
  if ← anyBool then enterSegment seg else do
    let kind ← anyOf x.kind [.unusable]
    pure fun r => r.setSegment seg { x with kind := kind }

/-- The order of the checks depends on the processor. -/
def enterSegments (t : Tss) : Sem Unit :=
  let table : Sem (Regs → Regs) := scratch do
    loadLocal Descriptor.present
    let x := (← regs).ldtr
    pure fun r => { r with ldtr := x }
  let extra := if t.size == .b16 then enterUnsaved else enterSegment
  parModifyLocking (table :: [Seg.es, .cs, .ss, .ds].map enterSegment ++ [Seg.fs, .gs].map extra)

def forgetSegment (seg : Seg) : Sem Unit := do
  let old := (← regs).segment seg
  let d : Descriptor := ⟨← anyBits 64⟩
  let x ← anyOf old [d.segment old.selector, { d.segment old.selector with limit := old.limit }]
  setSegment seg (if d.present then x else { x with kind := .unusable })

/-- After a late fault only the selectors are known, and the level only in virtual-8086 mode.
SDM 3A 7.15 (vector 10) and 3B 23.2.7, APM 2 8.10.1. -/
def forgetSegments : Sem Unit := do
  Sem.forM forgetSegment Seg.all
  let table : Descriptor := ⟨← anyBits 64⟩
  let others := [(← startRegs).cpl, (← regs).cpl]
  let cpl ← anyOf ring3 (if (← regs).inV86Mode then [] else others)
  modifyRegs fun r => { r with ldtr := table.systemSegment r.ldtr.selector, cpl := cpl }

/-- Any value in the registers a 32-bit task holds, other than CR3. -/
def forgetFields (t : Tss) : Sem Unit :=
  Sem.forM (fun f => do modifyRegs (← t.assign (pure true) (Bits.zext 64 (← anyBits 32)) f))
    (fieldsAfterRoot Seg.all)

end Tss
end X86
