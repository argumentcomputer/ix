-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! MXCSR controls vector floating point. An exception sets a sticky flag; it also faults unless
it is masked. SDM 1 10.2.3, APM 1 4.2.2. -/

@[expose] public section
namespace X86

inductive FloatException
  | invalid | denormal | zeroDivide | overflow | underflow | inexact
  deriving DecidableEq, Hashable

abbrev FloatExceptions := Table FloatException Bool

abbrev FloatException.all : List FloatException :=
  [invalid, denormal, zeroDivide, overflow, underflow, inexact]

/-- Each exception with its bit position. -/
def FloatException.positions : List (FloatException × Nat) := all.zipIdx

def FloatExceptions.toBits (s : FloatExceptions) : Bits 6 :=
  Bits.ofFlags 6 (FloatException.positions.map fun p => (p.2, s.get p.1))

def FloatExceptions.ofBits (x : Bits 6) : FloatExceptions :=
  FloatException.positions.foldl (fun s p => s.set p.1 (x.bit p.2)) (Table.const false)

def FloatExceptions.adding (s : FloatExceptions) (es : List FloatException) : FloatExceptions :=
  es.foldl (fun t e => t.set e true) s

inductive RoundMode | nearest | down | up | towardZero
  deriving DecidableEq

def RoundMode.toBits : RoundMode → Bits 2
  | .nearest => 0#2
  | .down => 1#2
  | .up => 2#2
  | .towardZero => 3#2

def RoundMode.ofBits (x : Bits 2) : RoundMode := [nearest, down, up].getD x.toNat towardZero

structure Mxcsr where
  (raised masked : FloatExceptions)
  mode : RoundMode
  (denormalsAreZero flushToZero : Bool)
  /-- SSE arithmetic accepts misaligned operands. APM 1 4.3.2. -/
  allowsMisaligned : Bool

def Mxcsr.toBits (m : Mxcsr) : Bits 32 :=
  let switches :=
    Bits.ofFlags 32 [(6, m.denormalsAreZero), (15, m.flushToZero), (17, m.allowsMisaligned)]
  ((switches.splice 0 m.raised.toBits).splice 7 m.masked.toBits).splice 13 m.mode.toBits

def Mxcsr.ofBits (x : Bits 32) : Mxcsr :=
  { raised := FloatExceptions.ofBits (x.slice 0 6), masked := FloatExceptions.ofBits (x.slice 7 6)
    mode := RoundMode.ofBits (x.slice 13 2)
    denormalsAreZero := x.bit 6, flushToZero := x.bit 15, allowsMisaligned := x.bit 17 }

def Mxcsr.allMasked (m : Mxcsr) : Mxcsr := { m with masked := Table.const true }

def Mxcsr.flagging (m : Mxcsr) (es : List FloatException) : Mxcsr :=
  { m with raised := m.raised.adding es }

/-- The value after reset: everything masked, round to nearest. -/
def Mxcsr.initial : Mxcsr :=
  { raised := Table.const false, masked := Table.const true, mode := .nearest
    denormalsAreZero := false, flushToZero := false, allowsMisaligned := false }

/-- What bfloat16 instructions use in place of MXCSR. -/
def Mxcsr.flushing : Mxcsr := { Mxcsr.initial with denormalsAreZero := true, flushToZero := true }

/-- Raised by the operands, before anything is rounded. -/
def FloatException.isEarly (e : FloatException) : Bool :=
  [FloatException.invalid, .denormal, .zeroDivide].contains e

end X86
