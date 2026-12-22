-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Prefixes

/-! Writing constants and addresses. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- The low bits of v, if extending their sign gives it back. -/
def signedBytes {n : Nat} (bits : Nat) (v : Bits n) : Option (List Byte) :=
  if Bits.zext n (Bits.sext 64 (v.zext bits)) == v then some (v.zext bits).toBytes else none

/-- The `mod` and `rm` fields of ModRM, and the bytes after it. -/
structure RmBytes where
  (modBits rm : Nat)
  rest : List Byte

def modrmBytes (reg : Nat) (rm : RmBytes) : List Byte :=
  byte (64 * rm.modBits + 8 * (reg % 8) + rm.rm) :: rm.rest

/-- How to write an address. -/
structure Writing where
  /-- The unit of a one-byte displacement. -/
  dispUnit : Nat
  /-- The least value of `mod`. -/
  least : Nat
  sib : Bool

/-- The shortest displacement from a base. -/
def displaced (rm : Nat) (sib : List Byte) (least unit bits : Nat) (disp : Bits 64) :
    Option RmBytes :=
  let short := byte (disp.toNat / unit)
  if least == 0 && disp == 0#64 then some ⟨0, rm, sib⟩
  else if least <ᵇ 2 && Bits.sext 64 short * Bits.ofNat 64 unit == disp then
    some ⟨1, rm, sib ++ [short]⟩
  else (signedBytes bits disp).map fun bytes => ⟨2, rm, sib ++ bytes⟩

def baseless (rm : Nat) (sib : List Byte) (bits : Nat) (disp : Bits 64) : Option RmBytes :=
  (signedBytes bits disp).map fun bytes => ⟨0, rm, sib ++ bytes⟩

def rm16 : Gpr → Option Gpr → Option Nat
  | .rbx, some .rsi => some 0
  | .rbx, some .rdi => some 1
  | .rbp, some .rsi => some 2
  | .rbp, some .rdi => some 3
  | .rsi, none => some 4
  | .rdi, none => some 5
  | .rbp, none => some 6
  | .rbx, none => some 7
  | _, _ => none

def address16 (how : Writing) (disp : Bits 64) : AddrOrigin → Option RmBytes
  | .regs none none => baseless 6 [] 16 disp
  | .regs (some base) index =>
    if index.any (fun i => i.scale.shift != 0) then none
    else (rm16 base (index.map (·.reg))).bind fun rm =>
      displaced rm [] (max how.least (flag (rm == 6))) how.dispUnit 16 disp
  | _ => none

/-- With `mod` 0, a SIB base of 5 means no base, so RBP and R13 take a displacement. -/
def withSib (how : Writing) (scale : Scale) (index : Nat) (disp : Bits 64) :
    Option Gpr → Option RmBytes
  | none => baseless 4 [byte (64 * scale.shift + 8 * (index % 8) + 5)] 32 disp
  | some base =>
    let low := base.number % 8
    displaced 4 [byte (64 * scale.shift + 8 * (index % 8) + low)]
      (max how.least (flag (low == 5))) how.dispUnit 32 disp

/-- A SIB index of 4 means no index, so RSP cannot be one. -/
def address32 (long : Bool) (how : Writing) (disp : Bits 64) : AddrOrigin → Option RmBytes
  | .rip => if long && !how.sib then baseless 5 [] 32 disp else none
  | .regs base (some i) =>
    if i.reg == .rsp then none else withSib how i.scale i.reg.number disp base
  | .regs none none =>
    if long || how.sib then withSib how .x1 4 disp none else baseless 5 [] 32 disp
  | .regs (some base) none =>
    let low := base.number % 8
    if low == 4 || how.sib then withSib how .x1 4 disp (some base)
    else displaced low [] (max how.least (flag (low == 5))) how.dispUnit 32 disp

def addressBytes (long : Bool) (size : Size16Up) (how : Writing) (disp : Bits 64)
    (origin : AddrOrigin) : Option RmBytes :=
  if size == .b16 then address16 how disp origin else address32 long how disp origin

def baseOf : AddrOrigin → Option Gpr
  | .rip => none
  | .regs base _ => base

def indexOf : AddrOrigin → Option Gpr
  | .rip => none
  | .regs _ index => index.map (·.reg)

end X86.Encode
