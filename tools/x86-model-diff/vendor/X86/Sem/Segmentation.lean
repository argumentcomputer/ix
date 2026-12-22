-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Walk
public import X86.Machine.Prog
public import X86.State.Mode

/-! Every memory operand is an offset into one of six segments. Segmentation checks the offset
and adds the segment's base, giving a linear (virtual) address. In 64-bit mode all bases but
those of FS and GS count as zero, and unused top address bits must repeat the sign ("canonical").
A data address may first lose a tag kept in those bits, and the sign may separate user from kernel
addresses. SDM 3A 3.4, 4.3, 4.4, 6.3 and 6.4, APM 2 4.5, 4.12 and 5.10. -/

@[expose] public section
namespace X86

def Segment.allows (s : Segment) : AccessKind → Bool
  | .read | .shadowRead => s.readable
  | .write | .shadowWrite => s.writable
  | .execute => true

namespace Segmentation

/-- The address fits the width that CR4.LA57 selects. -/
def canonical (r : Regs) (la : Bits 64) : Bool := canonicalAt r.cr4.linearBits la

abbrev lastByte (la : Bits 64) (size : Nat) : Bits 64 := la + Bits.ofNat 64 (size - 1)

def canonicalRange (r : Regs) (la : Bits 64) (size : Nat) : Bool :=
  canonical r la && canonical r (lastByte la size)

/-- CR4.LA57 widens a base only in long mode. -/
def canonicalBase (r : Regs) (base : Bits 64) : Bool :=
  if r.efer.lma then canonical r base else canonicalAt 48 base

/-- The bit below the tag is copied over it. Intel keeps bit 63; AMD's tag is the top seven bits. -/
def untag (r : Regs) (la : Bits 64) : Bits 64 :=
  if r.efer.uaie then Bits.sext 64 (la.slice 0 57)
  else (Bits.sext 64 (la.slice 0 (r.tagStart la))).setBit 63 la.msb

def tagged (r : Regs) (la : Bits 64) : Bool := r.ignoresTags && untag r la != la

/-- CR4.LASS gives the lower half of the addresses to user code and the upper half to the kernel. -/
def wrongHalf (r : Regs) (acc : Access) (la : Bits 64) : Bool :=
  if acc.isUser then la.msb else !la.msb && (acc.isFetch || guardsUserPages r.paging acc)

def lassViolation (r : Regs) (acc : Access) (la : Bits 64) (size : Nat) : Bool :=
  r.cr4.lass && r.efer.lma && [la, lastByte la size].any (wrongHalf r acc)

def fault : Seg → Exception
  | .ss => .stackFault .zero
  | _ => .generalProtection .zero

abbrev refuse (seg : Seg) : Prog (Bits 64) := .exit (.raise (fault seg))

/-- Under `d` the fault is #GP even for SS. -/
abbrev refuseUnder (d : Choice) (seg : Seg) : Prog (Bits 64) := do
  refuse (if ← Prog.shows d then .ds else seg)

def longModeBase (r : Regs) : Seg → Bits 64
  | .fs => r.fs.base
  | .gs => r.gs.base
  | _ => 0#64

/-- The linear address of `offset`, before any check. -/
def start (r : Regs) (seg : Seg) (offset : Bits 64) : Bits 64 :=
  r.addressWidth.wrap
    ((if r.in64BitMode then longModeBase r seg else (r.segment seg).base) + offset)

abbrev instructionStart (r : Regs) : Bits 64 := start r .cs r.rip

/-- Base and offset are negative, and the last byte is not. -/
def wrapsUp (base offset : Bits 64) (size : Nat) : Bool :=
  base.msb && offset.msb && !(lastByte (base + offset) size).msb

def checked (r : Regs) (seg : Seg) (la : Bits 64) (size : Nat) : Prog (Bits 64) :=
  if canonicalRange r la size then .ret la else refuse seg

/-- A data address under Intel's tags. The address of the last byte may be untagged and checked on
its own. An access that wraps to address zero may fault (Intel erratum SRF41). -/
def checkedData (r : Regs) (seg : Seg) (la : Bits 64) (size : Nat) : Prog (Bits 64) := do
  let first ← checked r seg (untag r la) size
  let last := lastByte la size
  let refused ← if canonical r (untag r last) && Bits.ule la last then pure false
    else .shows .lastByteChecked
  if refused then refuse seg else pure first

/-- A data address under AMD's tags, which only DS and ES accept. SS may raise #GP instead of #SS.
APM 2 5.10.2, AMD erratum 1453. -/
def checkedUpper (r : Regs) (seg : Seg) (la : Bits 64) (size : Nat) : Prog (Bits 64) := do
  let valid := [la, lastByte la size].all fun x => canonical r (untag r x)
  if canonicalRange r la size || !valid then checked r seg la size
  else if seg == .ds || seg == .es then do
    let refused ← if canonicalRange r (untag r la) size then pure false else .shows .lastByteChecked
    if refused then refuse seg else pure (untag r la)
  else refuseUnder .taggedSsRaisesGp seg

/-- In 64-bit mode. -/
def flat (r : Regs) (seg : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
    Prog (Bits 64) :=
  let la := start r seg offset
  if kind == .execute || !r.ignoresTags then checked r seg la size
  else if r.efer.uaie then checkedUpper r seg la size
  else checkedData r seg la size

/-- Outside 64-bit mode. The 8086 modes read any code segment, and write code through CS. -/
def segmented (r : Regs) (seg : Seg) (offset : Bits 64) (size : Nat)
    (kind : AccessKind) : Prog (Bits 64) := do
  let s := r.segment seg
  let inside := s.contains offset.toNat (offset.toNat + (size - 1))
  let loose := !inside && s.contains 0 (2 ^ 32 - 1)
  let based := s.base.field 0 32 != 0 && kind != .execute
  let excused ← Prog.showsIf (if based then .basedLimitWraps else .largestLimitWraps) loose
  let allowed := s.allows kind || (r.in8086Mode && s.isCode && (seg == .cs || kind == .read))
  if allowed && (inside || excused) then pure (start r seg offset)
  else if seg != .ss || s.readable then refuse seg
  else refuseUnder .nullSsRaisesGp seg

/-- The linear address of the `size` bytes at `offset` in `seg`. -/
def linear (r : Regs) (seg : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
    Prog (Bits 64) :=
  match r.mode with
  | .long64 => flat r seg offset size kind
  | _ => segmented r seg offset size kind

end Segmentation
end X86
