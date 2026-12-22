-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Machine.ApicRules

/-! The time-stamp counter (APM 2 13.2.4) and its adjustment. A write to either moves both by the
same amount, and leaves the clock itself alone. SDM 3B 20.17.3. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive TscMsr | tsc | tscAdjust

namespace TscMsr

def index : TscMsr → Bits 32
  | tsc => 0x10#32
  | tscAdjust => 0x3B#32

def ofIndex (x : Bits 32) : Option TscMsr := [tsc, tscAdjust].find? (·.index == x)

def implemented (c : CpuModel) : TscMsr → Bool
  | tsc => true
  | tscAdjust => c.has .tscAdjust

def read : TscMsr → Sem (Bits 64)
  | tsc => do return (← regs).timeStamp (← askPlatform .clock)
  | tscAdjust => do return (← regs).tscAdjust

/-- Changing the counter while a timer deadline is set is not modelled. -/
def write (reg : TscMsr) (v : Bits 64) : Sem Unit := do
  let change := v - (← reg.read)
  stuckUnless (change == 0#64 || !(← ask .readApic).timer.countdown.hasDeadline)
  modifyRegs fun r => { r with tscAdjust := r.tscAdjust + change }

def spec (reg : TscMsr) : MsrSpec :=
  .serializing (reg.implemented ·) (fun _ => reg.read) reg.write

end TscMsr
end X86.Insn
