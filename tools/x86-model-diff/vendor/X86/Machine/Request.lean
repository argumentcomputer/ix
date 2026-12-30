-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestNotice
public import X86.State.Apic
public import X86.State.Regs
public import X86.Base.Size
public import X86.Machine.Memory
public import X86.State.Translation

/-! The effect signature of instructions: the operations and the type each one returns. `add [x], 1`
asks at least `translate`, `load`, `store`; with LOCK, `translate`, `rmw`. -/

@[expose] public section
namespace X86

structure Port where
  number : Bits 16
  width : Size32Down

abbrev Port.Value (port : Port) := Bits port.width.size.bits

/-- Requests that the platform answers. -/
inductive PlatformReq
  /-- Ask every processor to drop translations. -/
  | invlpgb (f : TlbFlush)
  /-- Whether a shootdown that this processor asked for is still pending. -/
  | tlbsync
  | readMsr (index : Bits 32)
  | writeMsr (index : Bits 32) (v : Bits 64)
  /-- Interrupt other processors. -/
  | ipi (m : ApicMessage)
  /-- Tell devices that a level-triggered interrupt has ended. -/
  | eoi (vector : Bits 8)
  | portIn (port : Port)
  | portOut (port : Port) (v : port.Value)
  /-- Draw from the random number generator. -/
  | random
  | clock

/-- `readMsr` answers `none` when the platform holds no value; `random` answers `none` when no
number is ready. -/
abbrev PlatformReq.Ans : PlatformReq → Type
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => Unit
  | .tlbsync => Bool
  | .readMsr _ | .random => Option (Bits 64)
  | .portIn port => port.Value
  | .clock => Nat

/-- Requests for virtual machines that write nothing. -/
inductive VirtReq
  /-- Asked only by guests, which may exit here instead. -/
  | notify (x : GuestNotice)
  /-- Whether a physical address is ordinary memory. Bytes read ahead there may then be loaded
  (`EarlyRead.claimControl`). -/
  | isRam (a : PAddr)
  /-- Whether translations made in another paging mode are cached for this guest. -/
  | unflushed
  /-- Whether any translation is cached under a guest's ASID. -/
  | caches (asid : Bits 32)
  /-- The pages logged as dirty since the entry. -/
  | logged

abbrev VirtReq.Ans : VirtReq → Type
  | .notify _ => Unit
  | .isRam _ | .unflushed | .caches _ => Bool
  | .logged => List PAddr

/-- What an instruction may ask of the rest of the machine. Each request is one step. -/
inductive Req
  /-- Any number up to `bound`. -/
  | any (bound : Nat)
  /-- Whether to behave as `d` describes. The profile says which answers it admits. -/
  | choice (d : Choice)
  | translate (la : Bits 64) (acc : Access)
  /-- Translate a guest-physical address. -/
  | translatePhysical (a : PAddr) (kind : AccessKind)
  /-- The code at `loc`, in that order, read at once. `none` if it fails on an outdated copy. -/
  | fetch (loc : Loc)
  | load (loc : Loc)
  | store (kind : StoreKind) (bytes : Bytes)
  /-- An atomic read-modify-write. Answers the old value. -/
  | rmw (who : RmwKind) (loc : Loc) (f : loc.Value → loc.Value)
  | fence (f : Fence)
  /-- Change the registers that a fault restores. -/
  | persist (f : Regs → Regs)
  | changeTlb (v : TlbOp)
  | readApic
  | writeApic (f : Apic → Apic)
  | platform (q : PlatformReq)
  | virt (q : VirtReq)

/-- The type of the answer to each request. -/
abbrev Req.Ans : Req → Type
  | .any _ => Nat
  | .choice _ => Bool
  | .translate _ _ | .translatePhysical _ _ => Translation
  | .fetch _ => Option (List Byte)
  | .load loc | .rmw _ loc _ => loc.Value
  | .store _ _ | .fence _ | .persist _ | .changeTlb _ | .writeApic _ => Unit
  | .readApic => Apic
  | .platform q => q.Ans
  | .virt q => q.Ans

end X86
