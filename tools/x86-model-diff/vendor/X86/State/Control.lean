-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! Registers made of named bits, under the manuals' names. The `Flags` are carry, parity,
auxiliary carry, zero, sign, overflow and direction. Where `ofBits` is partial, it is `none` when
a bit that is not modelled is set. -/

@[expose] public section
namespace X86

/-- The bits of RFLAGS that ordinary instructions compute and test. -/
structure Flags where
  (cf pf af zf sf of df : Bool)

def Flags.toBits (f : Flags) : Bits 64 :=
  Bits.ofFlags 64 [(0, f.cf), (2, f.pf), (4, f.af), (6, f.zf), (7, f.sf), (10, f.df), (11, f.of)]

def Flags.ofBits (x : Bits 64) : Flags :=
  { cf := x.bit 0, pf := x.bit 2, af := x.bit 4, zf := x.bit 6, sf := x.bit 7, of := x.bit 11
    df := x.bit 10 }

inductive Flag
  | cf | pf | af | zf | sf | of

def Flags.get (f : Flags) : Flag → Bool
  | .cf => f.cf
  | .pf => f.pf
  | .af => f.af
  | .zf => f.zf
  | .sf => f.sf
  | .of => f.of

def Flags.set (f : Flags) (b : Bool) : Flag → Flags
  | .cf => { f with cf := b }
  | .pf => { f with pf := b }
  | .af => { f with af := b }
  | .zf => { f with zf := b }
  | .sf => { f with sf := b }
  | .of => { f with of := b }

/-- Set `flag` to `b` and clear the other arithmetic flags. -/
def Flags.only (flag : Flag) (b : Bool) (f : Flags) : Flags :=
  { Flags.ofBits 0#64 with df := f.df }.set b flag

/-- The bits of RFLAGS that control traps, interrupts and checks. `ie` is IF. -/
structure SystemFlags where
  (tf ie nt rf vm ac vif vip id : Bool)
  iopl : Bits 2

def SystemFlags.toBits (f : SystemFlags) : Bits 64 :=
  Bits.ofFlags 64
    [(1, true), (8, f.tf), (9, f.ie), (12, f.iopl.bit 0), (13, f.iopl.bit 1), (14, f.nt),
     (16, f.rf), (17, f.vm), (18, f.ac), (19, f.vif), (20, f.vip), (21, f.id)]

def SystemFlags.ofBits (x : Bits 64) : SystemFlags :=
  { tf := x.bit 8, ie := x.bit 9, nt := x.bit 14, rf := x.bit 16, vm := x.bit 17, ac := x.bit 18
    vif := x.bit 19, vip := x.bit 20, id := x.bit 21, iopl := x.slice 12 2 }

/-- Protection, paging and caching switches. SDM 3A 2.5, APM 2 3.1.1. -/
structure Cr0 where
  (pe mp em ts ne wp am nw cd pg : Bool)
  /-- Unused bits that a write left set. -/
  spare : Bits 64

def Cr0.unused : Bits 64 := 0x1FFAFFC0#64

def Cr0.toBits (c : Cr0) : Bits 64 :=
  (c.spare &&& Cr0.unused) ||| Bits.ofFlags 64
    [(0, c.pe), (1, c.mp), (2, c.em), (3, c.ts), (4, true), (5, c.ne), (16, c.wp), (18, c.am),
     (29, c.nw), (30, c.cd), (31, c.pg)]

def Cr0.ofBits (x : Bits 64) : Cr0 :=
  { pe := x.bit 0, mp := x.bit 1, em := x.bit 2, ts := x.bit 3, ne := x.bit 5,
    wp := x.bit 16, am := x.bit 18, nw := x.bit 29, cd := x.bit 30, pg := x.bit 31
    spare := 0#64 }

/-- The root of the page tables. `low` is the context identifier when CR4.PCIDE is set,
and holds cache controls otherwise. SDM 3A 5.5.2, APM 2 5.3.2. -/
structure Cr3 where
  low : Bits 12
  frame : Bits 40
  /-- Addresses in the lower half carry a tag from bit 57 or 48. -/
  (lamU57 lamU48 : Bool)

def Cr3.toBits (c : Cr3) : Bits 64 :=
  Bits.zext 64 (c.frame ++ c.low) ||| Bits.ofFlags 64 [(61, c.lamU57), (62, c.lamU48)]

def Cr3.ofBits (x : Bits 64) : Cr3 :=
  { low := x.slice 0 12, frame := x.slice 12 40, lamU57 := x.bit 61, lamU48 := x.bit 62 }

def Cr3.cacheBits (c : Cr3) : Bits 2 := c.low.slice 3 2

/-- Switches for later extensions. SDM 3A 2.5, APM 2 3.1.3. -/
structure Cr4 where
  (vme pvi tsd de pse pae mce pge pce osfxsr osxmmexcpt umip la57 vmxe smxe fsgsbase pcide
   osxsave kl smep smap pke cet pks uintr lass lamSup fred : Bool)

def Cr4.toBits (c : Cr4) : Bits 64 :=
  Bits.ofFlags 64
    [(0, c.vme), (1, c.pvi), (2, c.tsd), (3, c.de), (4, c.pse), (5, c.pae), (6, c.mce),
     (7, c.pge), (8, c.pce), (9, c.osfxsr), (10, c.osxmmexcpt), (11, c.umip), (12, c.la57),
     (13, c.vmxe), (14, c.smxe), (16, c.fsgsbase), (17, c.pcide), (18, c.osxsave), (19, c.kl),
     (20, c.smep), (21, c.smap), (22, c.pke), (23, c.cet), (24, c.pks), (25, c.uintr),
     (27, c.lass), (28, c.lamSup), (32, c.fred)]

def Cr4.ofBits (x : Bits 64) : Cr4 :=
  { vme := x.bit 0, pvi := x.bit 1, tsd := x.bit 2, de := x.bit 3, pse := x.bit 4,
    pae := x.bit 5, mce := x.bit 6, pge := x.bit 7, pce := x.bit 8, osfxsr := x.bit 9,
    osxmmexcpt := x.bit 10, umip := x.bit 11, la57 := x.bit 12, vmxe := x.bit 13,
    smxe := x.bit 14, fsgsbase := x.bit 16, pcide := x.bit 17, osxsave := x.bit 18,
    kl := x.bit 19, smep := x.bit 20, smap := x.bit 21, pke := x.bit 22, cet := x.bit 23,
    pks := x.bit 24, uintr := x.bit 25, lass := x.bit 27, lamSup := x.bit 28, fred := x.bit 32 }

/-- The width of linear addresses in long mode. -/
def Cr4.linearBits (c : Cr4) : Nat := if c.la57 then 57 else 48

/-- Switches for 64-bit mode and AMD's extensions. SDM 3A 2.2.1, APM 2 3.1.7. -/
structure Efer where
  (sce lme lma nxe svme ffxsr tce intwb uaie aibrse enhancedTlbi : Bool)

def Efer.toBits (c : Efer) : Bits 64 :=
  Bits.ofFlags 64
    [(0, c.sce), (8, c.lme), (10, c.lma), (11, c.nxe), (12, c.svme), (14, c.ffxsr), (15, c.tce),
     (18, c.intwb), (20, c.uaie), (21, c.aibrse), (24, c.enhancedTlbi)]

/-- Ignores the bits that are not modelled. -/
def Efer.known (x : Bits 64) : Efer :=
  { sce := x.bit 0, lme := x.bit 8, lma := x.bit 10, nxe := x.bit 11, svme := x.bit 12,
    ffxsr := x.bit 14, tce := x.bit 15, intwb := x.bit 18, uaie := x.bit 20,
    aibrse := x.bit 21, enhancedTlbi := x.bit 24 }

def Efer.initial : Efer := known 0#64

/-- `none` if a bit that is not modelled is set, such as the retired LMSLE and MCOMMIT. -/
def Efer.ofBits (x : Bits 64) : Option Efer :=
  if (known x).toBits == x then some (known x) else none

/-- Which groups of registers are enabled. SDM 3A 2.6. -/
structure Xcr0 where
  (x87 sse avx bndregs bndcsr opmask zmmHi256 hi16Zmm pkru tilecfg tiledata apx : Bool)

def Xcr0.toBits (c : Xcr0) : Bits 64 :=
  Bits.ofFlags 64
    [(0, c.x87), (1, c.sse), (2, c.avx), (3, c.bndregs), (4, c.bndcsr), (5, c.opmask),
     (6, c.zmmHi256), (7, c.hi16Zmm), (9, c.pkru), (17, c.tilecfg), (18, c.tiledata),
     (19, c.apx)]

def Xcr0.ofBits (x : Bits 64) : Option Xcr0 :=
  let c : Xcr0 :=
    { x87 := x.bit 0, sse := x.bit 1, avx := x.bit 2, bndregs := x.bit 3, bndcsr := x.bit 4,
      opmask := x.bit 5, zmmHi256 := x.bit 6, hi16Zmm := x.bit 7, pkru := x.bit 9,
      tilecfg := x.bit 17, tiledata := x.bit 18, apx := x.bit 19 }
  if c.toBits == x then some c else none

def Xcr0.consistent (x : Xcr0) : Bool :=
  x.x87 && (x.sse || !x.avx) && x.bndregs == x.bndcsr && (x.avx || !x.opmask) &&
    x.opmask == x.zmmHi256 && x.opmask == x.hi16Zmm && x.tilecfg == x.tiledata

end X86
