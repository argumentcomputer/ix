-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Matrix
public import X86.Msr.XsaveOffsets
public import X86.Insn.Simd.FloatEnv
public import X86.Insn.Simd.MaskedMove

/-! AMX tiles. Writing a tile clears whatever lies outside its configured shape. Loads and stores
go row by row and can resume. No access is checked for alignment. SDM 1 19.1, SDM 2A 2.10,
ISE ch. 3. -/

@[expose] public section
namespace X86.Insn
open Sem
variable {α : Type}

/-- How a product reads the old result. -/
def TileProduct.control : TileProduct → Sem Mxcsr
  | .fp8 _ _ => do
    pure (if ← follows .tileSumKeepsDenormal then .initial else .flushing)
  | .int8 _ _ | .tdpbf16ps | .tdpfp16ps | .tcmmrlfp16ps | .tcmmimfp16ps => pure Mxcsr.flushing

/-- Tile data may be found disabled before or after the other checks. -/
def useTileData (checks : Sem Unit) : Sem Unit := do
  when (Bits.subsetOf tileDataOnly (← regs).xfd) (maybe checks)
  checkXfd tileDataOnly
  checks

def readTile (t : TReg) : Sem Tile := do return (← regs).tiles.tile.get t

def setTiles (f : Tiles → Tiles) : Sem Unit := modifyRegs fun r => { r with tiles := f r.tiles }

/-- Replace the rows from `first` on with `rows` and then zeros. -/
def writeRows (t : TReg) (first : Nat) (rows : List (Bits 512)) : Sem Unit := do
  let old := (← readTile t).row
  setTiles fun s => s.withRows t (Table.ofFn fun i =>
    if i.toNat <ᵇ first then old.get i else rows.getD (i.toNat - first) 0#512)

def setStartRow (i : Nat) : Sem Unit := setTiles fun s => { s with startRow := Bits.ofNat 8 i }

def TileAddress.row (a : TileAddress) (i : Nat) : Sem Address := do
  let stride := (AddrOrigin.regs none a.stride).value (← regs)
  pure ⟨a.seg, .regs a.base none, a.disp + Bits.ofNat 64 i * stride, a.addressSize⟩

def loadBytes (a : Address) (bytes : Nat) : Sem (Bits 512) := do
  pure ((← loadLinear .bytewise (← linearPart a 0 bytes .read) (8 * bytes)).zext 512)

def storeBytes (a : Address) (bytes : Nat) (x : Bits 512) : Sem Unit := do
  storeLinear .bytewise .plain (← linearPart a 0 bytes .write) (x.zext (8 * bytes))

/-- Stop before row `next`, for a fault or an interrupt. -/
def suspendAt (next : Nat) (leftover : Sem Unit) (fault : Option Exception) : Sem Unit := do
  setStartRow next
  match fault with
  | some e => do
    commitProgress
    leftover
    raise e
  | none => suspendInstruction

/-- `prepare` the remaining rows, or some of them, and `finish` those before the first fault,
which after some progress may wait for the next attempt. `leftover` may do part of the faulting
row. -/
def forRows (t : Tile) (prepare : Nat → Sem α) (finish : Nat → List α → Sem Unit)
    (leftover : Nat → Sem Unit) : Sem Unit := do
  let start := (← regs).tiles.startRow.toNat
  let rows := t.rowCount.toNat
  useTileData (udIf (!t.usable || rows ≤ᵇ start))
  let stops ← showsIf .tileStopsForInterrupt (start + 1 <ᵇ rows)
  let postponed ← anyUpTo (if stops then rows - start - 1 else 0)
  let results ← attemptLanes .loadsReorder prepare (List.range' start (rows - start - postponed))
  let ready := (results.takeWhile (·.2.isRight)).filterMap (·.2.getRight?)
  finish start ready
  let next := start + ready.length
  if next == rows then setStartRow 0 else do
    let waits ← showsIf .gatherDefersFault (next != start)
    suspendAt next (leftover next) (if waits then none else firstFault results)

def storeRows (moves : List (DataMove 512)) : Sem Unit := do
  transfer .ordinary .plain (if ← shows .storesReorder then .free else .inOrder) moves

def Amx.run : Amx → Sem Unit
  | .ldtilecfg src => do
    let x ← loadBytes src 64
    let configures := Tiles.configures x
    gpIf (!configures && x.lane 8 0 != 0#8)
    setTiles fun _ => if configures then Tiles.initial.withConfig x else Tiles.initial
  | .sttilecfg dst => do storeBytes dst 64 (← regs).tiles.config
  | .tilerelease => setTiles fun _ => Tiles.initial
  | .tilezero dst => do
    useTileData (udIf ((← readTile dst).rowCount == 0#8))
    writeRows dst 0 []
    setStartRow 0
  | .tileloadd _ dst src => do
    let t ← readTile dst
    forRows t (fun i => do loadBytes (← src.row i) t.rowBytes.toNat) (writeRows dst)
      fun _ => pure ()
  | .tilestored dst src => do
    let t ← readTile src
    let value := fun i => t.row.get (Bits.ofNat 4 i)
    forRows t
      (fun i => do
        pure (DataMove.mk (.value (value i)) (← locateRun (← dst.row i) 0 t.rowBytes.toNat .write)))
      (fun _ => storeRows)
      fun i => do storeBytes (← dst.row i) t.rowBytes.toNat (value i)
  | .multiplyAdd product dst left right => do  -- TDPBSSD TCMMRLFP16PS and so on
    let old ← readTile dst
    let a ← readTile left
    let b ← readTile right
    let repeated := dst == left || dst == right || left == right
    useTileData (udIf (repeated || !multipliable old a b))
    writeRows dst 0 ((List.range old.rowCount.toNat).map (product.row (← product.control) old a b))
    setStartRow 0
  | .rowToVector conversion dst src row => do  -- TILEMOVROW TCVTROW
    let t ← readTile src
    useTileData do
      when (← regs).cr0.ts (maybe (raise .deviceNotAvailable))
      udIf (!t.usable)
      -- AVX-512 state is checked with the tile, so not by `Instr.unit`.
      requireSimd .evex
    writeVec .evex dst (conversion.row t ((← row.read).field 0 4))
    setStartRow 0

end X86.Insn
