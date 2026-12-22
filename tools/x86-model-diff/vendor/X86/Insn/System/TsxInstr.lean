-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSwitch
public import X86.Insn.ReadWrite
public import X86.Sem.Stack
public import X86.Syntax.System

/-! Transactions. No modelled state has an RTM transaction. A lock that HLE elides shows only in
XTEST. -/

@[expose] public section
namespace X86.Insn
open Sem

def TsxInstr.run : TsxInstr → Sem Unit
  | .xbegin offset => do
    let r ← regs
    let disabled ← MsrSwitch.anyApplies MsrSwitch.transactionsAbort
    stuckUnless (disabled || (← cpu).has .rtmAlwaysAborts)
    jump (r.addressWidth.wrap (r.rip + offset))
    writeGpr .b32 .rax 0#32
    whenShown .xbeginResetsTracker (setTracker .idle)
  | .xabort _ | .xsusldtrk | .xresldtrk => pure ()
  | .xend => gp
  | .xtest => do
    let elided ← showsIf .lockElided ((← cpu).has .hle)
    setOnlyFlag .zf (!elided)

end X86.Insn
