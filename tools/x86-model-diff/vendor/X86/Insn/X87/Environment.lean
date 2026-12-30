-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.X87.Stack
public import X86.Insn.Xsave.Area

/-! The x87 state in memory. SDM 1 8.1.10, APM 2 11.4.4. -/

@[expose] public section
namespace X86.Insn
open Sem

abbrev X87Layout.bits : X87Layout → Nat
  | .b16 => 16
  | .b32 => 32

/-- The length of the environment and the top `registers` of the stack. -/
def X87Layout.bytes (layout : X87Layout) (registers : Nat) : Nat :=
  7 * layout.bits / 8 + 10 * registers

/-- Field `i` of seven. The narrow layout has the low half of each. -/
def X87Layout.field (layout : X87Layout) (i : Nat) (get : X87 → Bits 32)
    (set : Bits 32 → X87 → X87) : XsaveField :=
  .ofX87 (i * (layout.bits / 8)) (layout.bits / 8) 4 get set

/-- A field whose upper half is reserved, and usually all ones. -/
def X87Layout.half (layout : X87Layout) (i : Nat) (get : X87 → Bits 16)
    (set : Bits 32 → X87 → X87) : XsaveField :=
  { layout.field i (fun f => Bits.allOnes 16 ++ get f) set with used := 2 }

def X87Layout.words (layout : X87Layout) : List XsaveField :=
  [layout.half 0 (·.control.toBits) fun x f => { f with control := .ofBits (x.zext 16) },
   layout.half 1 (·.statusWord) fun x f => { f with status := .ofBits (x.zext 16) },
   layout.half 2 (·.tagWord) fun x f => f.withTagWord (x.zext 16)]

def X87Layout.pointers (layout : X87Layout) (c : CpuModel) : List XsaveField :=
  [layout.field 3 (·.lastIp.zext 32) fun x f => { f with lastIp := x.zext 64 },
   layout.field 4 (fun f => f.lastOpcode.zext 16 ++ c.savedSelector f.lastCs) fun x f =>
     { f with lastCs := x.zext 16, lastOpcode := x.slice 16 11 },
   layout.field 5 (·.lastData.zext 32) fun x f => { f with lastData := x.zext 64 },
   layout.half 6 (fun f => c.savedSelector f.lastDs) fun x f => { f with lastDs := x.zext 16 }]

/-- The 8086 modes store linear addresses, each split over two fields, restored low part first. -/
def X87Layout.pointers8086 (layout : X87Layout) (ds : Bits 16) : List XsaveField :=
  let ip := fun (f : X87) => f.lastIp.zext 32 + 16#32 * f.lastCs.zext 32
  let data := fun (f : X87) => f.lastData.zext 32 + 16#32 * ds.zext 32
  let low := fun (x : Bits 32) => Bits.zext 64 (x.zext 16)
  [layout.half 3 (fun f => (ip f).zext 16) fun x f =>
     { f with lastIp := low x, lastCs := 0#16 },
   layout.field 4 (fun f => (ip f >>> 16 <<< 12) ||| f.lastOpcode.zext 32) fun x f =>
     { f with lastIp := f.lastIp.splice 16 (x.slice 12 16), lastOpcode := x.zext 11 },
   layout.half 5 (fun f => (data f).zext 16) fun x f =>
     { f with lastData := low x, lastDs := 0#16 },
   layout.field 6 (fun f => data f >>> 16 <<< 12) fun x f =>
     { f with lastData := f.lastData.splice 16 (x.slice 12 16) }]

/-- If the data offset is recorded only for exceptions, its selector may have moved on. -/
def pointerFields (layout : X87Layout) : Sem (List XsaveField) := do
  if (← regs).in8086Mode then do
    let ds ← if (← cpu).has .x87DataOnException then anyBits 16 else do pure (← x87).lastDs
    pure (layout.pointers8086 ds)
  else do pure (layout.pointers (← cpu))

/-- The environment, followed by the top `registers` of the stack, which are not all aligned.
SDM 3A 7.15, vector 17. -/
def x87Fields (layout : X87Layout) (registers : Nat) (a : Address) (kind : AccessKind) :
    Sem (List XsaveField) := do
  void (linearAligned a.seg (← effectiveAddress a) (layout.bits / 8) kind)
  whenShownIf .x87AreaAlignmentChecked (registers != 0 && checksAlignment (← regs)) alignmentFault
  pure (layout.words ++ (← pointerFields layout) ++
    (List.range registers).map fun i =>
      { XsaveField.stack i with offset := layout.bytes i, bytes := 10 })

def touchX87 (layout : X87Layout) (registers : Nat) (a : Address) (kind : AccessKind) : Sem Unit :=
  let size := layout.bytes registers
  touchSmallArea a kind size [(0, layout.bits / 8), (size - 1, 1)]

def saveX87 (layout : X87Layout) (registers : Nat) (a : Address) : Sem Unit := do
  let fields ← x87Fields layout registers a .write
  touchX87 layout registers a .write
  writeArea .storesReorder a (← fieldWrites (← regs) fields)

/-- A fault may leave a new status, but unmasks no exception. SDM 2 FLDENV. -/
def restoreX87 (layout : X87Layout) (registers : Nat) (a : Address) : Sem Unit := do
  let fields ← x87Fields layout registers a .read
  let probe := touchX87 layout registers a .read
  beforeFault (restoreFields false probe (loadedFrom a fields)) do
    let old ← x87
    persist fun r => { r with x87 := r.x87.keepingControl old }

def execFninit : Sem Unit := setX87 fun f => { X87.initial with reg := f.reg }

end X86.Insn
