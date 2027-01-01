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
  -- three draws, both accumulators, both subroutines and the shard restart.
  for pc in [7263,7481,7482,7519,7608,7609,7686,7687,7693,7734,7755,7805,7825,
      7826,7832,7840,7856,7867,7873,7880,7889,7908,18158,18239,20945,20964] do
    let changed := prog.set! pc { prog[pc]! with a2 := prog[pc]!.a2 ^^^ 1 }
    if Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"changed observation, accumulator or restart instruction accepted at PC {pc}")
  -- The guard and back edge delimit the installed active-map loop.
  -- Exercise every instruction there and check selected edits through the pinned ROM check.
  for pc in [7909:8001] do
    let changed := prog.set! pc { prog[pc]! with imm := Goldilocks.ofNat (prog[pc]!.imm.toNat + 1) }
    if ProductionRom.checkAt changed 7909 ActiveMap.main then
      throw (IO.userError s!"changed active-map instruction accepted at PC {pc}")
    if [7916,7917,7934,7956,7969,7981,7990,8000].contains pc && Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"pinned check skipped active-map PC {pc}")
  -- The stage-two commitment must be read and observed at the same RAM address.
  for pc in [8001:8015] do
    let changed := prog.set! pc { prog[pc]! with imm := Goldilocks.ofNat (prog[pc]!.imm.toNat + 1) }
    if ProductionRom.checkAt changed 8001 StageTwo.main || Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"changed stage-two caller instruction accepted at PC {pc}")
  for pc in [17748,17822,24369,24410] do
    let changed := prog.set! pc { prog[pc]! with a2 := prog[pc]!.a2 ^^^ 1 }
    if Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"changed stage-two subroutine accepted at PC {pc}")
  -- Include the witness read, both loop edges, the observer and the alpha store.
  for pc in [8015:8068] do
    let changed := prog.set! pc { prog[pc]! with op := prog[pc]!.op ^^^ 1 }
    if ProductionRom.checkAt changed 8015 Intermediate.main then
      throw (IO.userError s!"changed intermediate or alpha instruction accepted at PC {pc}")
    if [8015,8028,8029,8043,8050,8060,8061,8067].contains pc && Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"pinned check skipped intermediate or alpha PC {pc}")
  -- The quotient reader and observer must agree on the destination.
  -- Include the zeta sample call and the store of the returned extension.
  for pc in [8068:8089] do
    let changed := prog.set! pc { prog[pc]! with imm := Goldilocks.ofNat (prog[pc]!.imm.toNat + 1) }
    if ProductionRom.checkAt changed 8068 Quotient.main then
      throw (IO.userError s!"changed quotient or zeta instruction accepted at PC {pc}")
    if [8068,8074,8075,8081,8082,8083,8088].contains pc && Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"pinned check skipped quotient or zeta PC {pc}")
  -- Exercise the five-limb guards, traced log-degree reads and repeated squaring.
  for (base, block) in [(8089, PointCheck.main), (20965, emitSubExt5Pow2 20965)] do
    for pc in [base:base+block.length] do
      let changed := prog.set! pc { prog[pc]! with imm := Goldilocks.ofNat (prog[pc]!.imm.toNat + 1) }
      if ProductionRom.checkAt changed base block then
        throw (IO.userError s!"changed point-check instruction accepted at PC {pc}")
      if [8089,8122,8156,8160,8179,8196,8218,8270,8314,8327,8364,8374,
          20965,20998,21011,21025].contains pc && Ix.Cert.Whir.V7Pinned.check changed then
        throw (IO.userError s!"pinned check skipped point-check PC {pc}")
  -- Check the three destination slots, all loop exits and the initial batch guard.
  for pc in [8375:8556] do
    let changed := prog.set! pc { prog[pc]! with imm := Goldilocks.ofNat (prog[pc]!.imm.toNat + 1) }
    if ProductionRom.checkAt changed 8375 BatchCom.main then
      throw (IO.userError s!"changed opening-batch instruction accepted at PC {pc}")
    if [8375,8390,8402,8407,8423,8441,8453,8458,8469,8487,8499,8504,8515,8533,
        8538,8555].contains pc && Ix.Cert.Whir.V7Pinned.check changed then
      throw (IO.userError s!"pinned check skipped opening-batch PC {pc}")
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
    system decoding through PC 3624, message and claim accumulation through PC 7826, \
    shard restart through PC 7909, active circuit maps through PC 8001 (92 mutations), \
    stage-two digest through PC 8015 (14 caller and 4 subroutine mutations), \
    intermediate accumulators and alpha through PC 8068 (53 mutations), \
    quotient and zeta through PC 8089 (21 mutations), \
    point checks through PC 8375 (286 caller and 61 repeated-squaring mutations), \
    first three opening commitments through PC 8556 (181 mutations), \
    op 6 controls {comparisons}, op 25 controls {branches}, startup and encoding controls"
