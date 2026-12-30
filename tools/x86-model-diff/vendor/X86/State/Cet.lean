-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Control-flow enforcement (CET). A shadow stack is a protected copy of the return addresses.
Branch tracking makes indirect jumps land on an ENDBR instruction. SDM 1 18, APM 2 18. -/

@[expose] public section
namespace X86

inductive Tracker
  | idle
  /-- The next instruction must be ENDBR. -/
  | waiting
  /-- Near branches are not tracked until ENDBR or a far transfer. -/
  | suppressed
  deriving DecidableEq

structure CetControl where
  /-- Calls and returns use the shadow stack. -/
  shStkEn : Bool
  /-- WRSS may write the shadow stack. -/
  wrShStkEn : Bool
  /-- Indirect branches must land on ENDBR. -/
  endbrEn : Bool
  /-- Pages marked in the legacy map may be entered anywhere. -/
  legIwEn : Bool
  /-- A prefix may exempt a branch. -/
  noTrackEn : Bool
  /-- Entering a legacy page does not suppress tracking. -/
  suppressDis : Bool
  tracker : Tracker
  /-- The page at which a map with one bit for each page of code starts. -/
  legacyMap : Bits 52

def CetControl.toBits (e : CetControl) : Bits 64 :=
  e.legacyMap ++ Bits.ofFlags 12
    [(0, e.shStkEn), (1, e.wrShStkEn), (2, e.endbrEn), (3, e.legIwEn),
     (4, e.noTrackEn), (5, e.suppressDis), (10, e.tracker == .suppressed),
     (11, e.tracker == .waiting)]

def CetControl.ofBits (x : Bits 64) : CetControl :=
  { shStkEn := x.bit 0, wrShStkEn := x.bit 1, endbrEn := x.bit 2, legIwEn := x.bit 3
    noTrackEn := x.bit 4, suppressDis := x.bit 5
    tracker := if x.bit 11 then .waiting else if x.bit 10 then .suppressed else .idle
    legacyMap := x.slice 12 52 }

structure Cet where
  (user kernel : CetControl)
  /-- The shadow stack to enter each privilege level with. -/
  plSsp : Table (Bits 2) (Bits 64)
  /-- The address of a table with a shadow stack for each dedicated interrupt stack. -/
  isstAddr : Bits 64

def Cet.initial : Cet := ⟨.ofBits 0#64, .ofBits 0#64, .const 0#64, 0#64⟩

def Cet.save (c : Cet) (level : Bits 2) (ssp : Bits 64) : Cet :=
  { c with plSsp := c.plSsp.set level ssp }

end X86
