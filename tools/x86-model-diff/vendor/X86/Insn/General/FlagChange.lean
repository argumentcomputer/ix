-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar

/-! Setting flags, some of them undefined. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- What an operation does to the flags. -/
inductive FlagChange
  | exact (set : Flags → Flags)
  /-- Some flags are undefined; `u` is the processor's function from the operands to them. -/
  | leaving (set : Flags → Flags) (undefined : List Flag) (u : ChipResult) {n : Nat}
      (operands : List (Bits n))

def FlagChange.write : FlagChange → Sem Unit
  | .exact set => setFlags set
  | .leaving set undefined u operands => do
    setFlags set
    undefine u operands undefined

def FlagEffect.write (change : FlagChange) : FlagEffect → Sem Unit
  | .set => change.write
  | .keep => pure ()

def undefinedFlags (u : ChipResult) (operands : List (Bits n)) : FlagChange :=
  .leaving id [.cf, .pf, .af, .zf, .sf, .of] u operands

end X86.Insn
