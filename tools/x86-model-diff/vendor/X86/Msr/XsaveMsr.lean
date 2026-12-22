-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.XsaveOffsets

/-! The MSRs that enable and disable state components. SDM 1 13.3 and 13.14. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive XsaveMsr | xss | xfd | xfdErr

namespace XsaveMsr

def ofIndex (index : Bits 32) : Option XsaveMsr :=
  [(0x1C4#32, xfd), (0x1C5#32, xfdErr), (0xDA0#32, xss)].lookup index

def implemented (c : CpuModel) : XsaveMsr → Bool
  | xss => c.has .xsaves
  | xfd | xfdErr => c.has .xfd

def read (r : Regs) : XsaveMsr → Bits 64
  | xss => r.xss
  | xfd => r.xfd
  | xfdErr => r.xfdErr

/-- The manuals describe disabling for tile data only. -/
def admit (c : CpuModel) (v : Bits 64) : XsaveMsr → Sem Unit
  | xss => gpIf (!Bits.subsetOf v c.supervisorComponents)
  | xfd => do
    gpIf (!Bits.subsetOf v c.disableable)
    stuckUnless (Bits.subsetOf v tileDataOnly)
  | xfdErr => gpIf (!Bits.subsetOf v c.disableable)

def forgetTile (t : TReg) : Sem Unit := do
  let old := ((← regs).tiles.tile.get t).row
  when ((List.range 16).any fun i => old.get (Bits.ofNat 4 i) != 0#512) do
    let rows ← Sem.mapM (fun _ => anyBits 512) (List.range 16)
    modifyRegs fun r =>
      { r with tiles := r.tiles.withRows t (.ofFn fun i => rows.getD i.toNat 0#512) }

/-- A tile that holds data while disabled is undefined once enabled again. SDM 1 19.2. -/
def setDisabled (v : Bits 64) : Sem Unit := do
  when (!Bits.subsetOf (← regs).xfd v)
    (Sem.forM forgetTile ((List.range 8).map fun i => ⟨Bits.ofNat 3 i⟩))
  modifyRegs fun r => { r with xfd := v }

def write (reg : XsaveMsr) (v : Bits 64) : Sem Unit := do
  reg.admit (← cpu) v
  match reg with
  | xss => modifyRegs fun r => { r with xss := v }
  | xfd => setDisabled v
  | xfdErr => modifyRegs fun r => { r with xfdErr := v }

def spec (reg : XsaveMsr) : MsrSpec :=
  .serializing (reg.implemented ·) (fun r => pure (reg.read r)) reg.write

end XsaveMsr
end X86.Insn
