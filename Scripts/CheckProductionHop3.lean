import Ix.Cert.Whir.V7Pinned

/-! Check the canonical Rust production export against the Hop 3 program
used by the v7 execution theorem, including the two opcode guards. -/

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Hop3Rom
open Ix.Cert.Whir.V7Rom

private def decode (bs : ByteArray) : Except String (Array VmInstr) := do
  let n := hop3Cdhz25ProdConfig.romLen
  unless bs.size == n * 16 do throw "invalid production ROM size"
  let mut prog := Array.emptyWithCapacity n
  for i in [:n] do
    let j := i * 16
    let value := (TwoCursor.getU64LE bs (j+8)).toNat
    unless value < Goldilocks.order do throw s!"noncanonical immediate at {i}"
    prog := prog.push ⟨bs[j]!.toNat, bs[j+1]!.toNat, bs[j+2]!.toNat, bs[j+3]!.toNat,
      Goldilocks.ofNat value⟩
  unless encodeRomBytes prog == bs do throw "noncanonical program counters"
  return prog

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "provide the exported production ROM")
  let bs ← IO.FS.readBinFile path
  let prog ← IO.ofExcept (decode bs)
  unless Ix.Cert.Whir.V7Pinned.check prog do
    for (ins,i) in startup.zipIdx do
      if prog[i]? != some ins then
        throw (IO.userError s!"startup difference at PC {i}, expected {repr ins}, got {repr prog[i]?}")
    for (ins,i) in prog.toList.zipIdx do
      unless operands ins do throw (IO.userError s!"invalid operands at PC {i}")
    throw (IO.userError "unverified program or subroutine")
  for pc in [1160,1226,1227,1234,1235,1781,1782,1790] do
    let changed := prog.set! pc { prog[pc]! with a0 := prog[pc]!.a0 ^^^ 1 }
    if ProductionRom.checkAt changed 1160 Entry.main || Ix.Cert.Whir.V7System.check changed then
      throw (IO.userError s!"changed circuit entry instruction accepted at PC {pc}")
  for (base, block) in [(1791, Nodes.main), (2359, Zeros.main),
      (2562, Lookups.main), (2847, Widths.main), (3022, Chunks.main), (3588, Prep.main)] do
    for pc in [base, base+block.length-1] do
      let changed := prog.set! pc { prog[pc]! with a2 := prog[pc]!.a2 ^^^ 1 }
      if ProductionRom.checkAt changed base block then
        throw (IO.userError s!"changed circuit instruction accepted at PC {pc}")
  -- Require the same checker used by the acceptance theorem. Exercise the
  -- three draws, the accumulator and both subroutines in addition to startup.
  for pc in [7263,7481,7482,7519,7608,7609,7686,18158,18239,20945,20964] do
    let changed := prog.set! pc { prog[pc]! with a2 := prog[pc]!.a2 ^^^ 1 }
    if Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"changed observation or accumulator instruction accepted at PC {pc}")
  let mut comparisons := 0
  let mut branches := 0
  for ins in prog do
    if ins.op == 6 then
      comparisons := comparisons + 1
      if operands { ins with a1 := 2 } || operands { ins with a2 := 2 } then
        throw (IO.userError "invalid opcode 6 operand accepted")
    if ins.op == 25 then
      branches := branches + 1
      if operands { ins with a1 := 0 } || operands { ins with a1 := 4 } then
        throw (IO.userError "invalid opcode 25 register accepted")
  unless comparisons > 0 && branches > 0 do throw (IO.userError "missing opcode controls")
  for pc in [0,478,479,674,675,870,871,1159] do
    let changed := prog.set! pc { prog[pc]! with a1 := prog[pc]!.a1 ^^^ 1 }
    if ProductionRom.checkAt changed 0 startup || check changed then
      throw (IO.userError s!"changed startup instruction accepted at PC {pc}")
  let truncated := bs.extract 0 (bs.size - 1)
  if (decode truncated).isOk || (decode (bs.set! 4 1)).isOk then
    throw (IO.userError "noncanonical ROM accepted")
  IO.println s!"OK production ROM length {prog.size}, startup {startup.length}, \
    system decoding through PC 3624, message accumulation through PC 7687, \
    op 6 controls {comparisons}, op 25 controls {branches}, startup and encoding controls"
