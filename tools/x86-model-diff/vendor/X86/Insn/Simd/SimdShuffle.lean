-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Arith.Shuffle

/-! Rearranging lanes. A block is 128 bits, or all of an MMX register. The mask limits the memory
accessed only in blends, broadcasts, compress and expand. SDM 2A 2.8. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n m : Nat}

def readBroadcast (s : Shape) : VecSource → Sem (Bits s.bits)
  | .reg v => do return replicate s.bits (← readVec s.lane.bits v)
  | .mem a | .broadcast a => do loadBroadcast s.bits s.lane a s.masking (← activeLanes s)

/-- `m` bits to be replicated. A lane is read if one of its copies is active. -/
def loadGroup (s : Shape) (m : Nat) (a : Address) : Sem (Bits m) :=
  match s.masking with
  | .none => loadUnmasked .ordinary m a
  | _ => do
    let count := m / s.lane.bits
    let used := (← activeLanes s).map (· % count)
    let lanes := (List.range count).filter used.contains
    touchEnds m a .read
    let a ← opmaskBase a
    checkMaskedAlignment m s.lane a .read lanes
    loadLanes m s.lane a lanes

def touchGroup (m : Nat) (a : Address) : Masking → Sem Unit
  | .none => pure ()
  | _ => touchMasked m a .read

def readCopies (s : Shape) (m : Nat) : VecMem → Sem (Bits s.bits)
  | .reg v => do return replicate s.bits (← readVec m v)
  | .mem a => do
    touchGroup m a s.masking
    if ← shows .repeatedLoads then do
      let once ← detach (loadGroup s m a)
      let copies ← lift (Prog.interleaveAll ((List.range (s.bits / m)).map fun _ => once))
      pure (Bits.ofList s.bits copies)
    else do pure (replicate s.bits (← loadGroup s m a))

def broadcastGroup (s : Shape) (m : Nat) (dst : VReg) (src : VecMem) : Sem Unit := do
  writeLanes s dst (← readCopies s m src)

/-- As many lanes from the start of memory as the mask has active lanes. -/
def firstLanes (s : Shape) (a : Address) (kind : AccessKind) : Sem (List Nat) := do
  let lanes := List.range (← activeLanes s).length
  checkMaskedAlignment s.bits s.lane a kind lanes
  pure lanes

def readCompressed (s : Shape) : VecMem → Masking → Sem (Bits s.bits)
  | .reg v, _ => readVec s.bits v
  | .mem a, .none => loadVec s .ordinary s.bits a
  | .mem a, _ => do
    touchMasked s.bits a .read
    let a ← opmaskBase a
    loadLanes s.bits s.lane a (← firstLanes s a .read)

def storeCompressed (s : Shape) (dst : Address) (x : Bits n) : Sem Unit := do
  touchUnder .maskedMadeWhole s.bits dst .write
  let dst ← opmaskBase dst
  storeLanes s.lane dst (← firstLanes s dst .write)
    (compressLanes s.lane.bits (← activeLanes s) 0#n x)

/-- A 512-bit compress of bytes may store up to 32 of its first bytes and then start over. -/
def storeFirstHalf (s : Shape) (dst : Address) (x : Bits n) : Sem Unit := do
  whenShownIf .repeatedStores (s.bits == 512 && s.lane == .b8) do
    let active ← activeLanes s
    let lanes := List.range active.length
    when (← succeeds (lanePieces .b8 dst .write lanes)) do
      let early := lanes.take (32 - (← anyUpTo 31))
      storeChecked .plain .b8 dst (compressLanes 8 active 0#n x) early

def writeCompressed (s : Shape) (x : Bits n) : VecDest → Masking → Sem Unit
  | .reg _ dst _, masking => do
    let rest ← inactiveLanes n dst masking
    writeVec s.encoding dst (compressLanes s.lane.bits (← activeLanes s) rest x)
  | .mem _ dst _, .none => do
    storeFirstHalf s dst x
    if ← shows .compressStoresLanes then storeCompressed s dst x else storeVec s .bytewise dst x
  | .mem _ dst _, _ => do
    storeFirstHalf s dst x
    storeCompressed s dst x

def SimdShuffle.run : SimdShuffle → Sem Unit
  | .pack sign size v =>
    v.run (Packed.operands id size.narrow) (Shape.allLanesOf size.wide) fun n _ =>
      zipLanes (blockBits n) (packBlock sign size)
  | .unpck .low lane (.mmx dst (.mem a)) => do
    let x ← loadForMmx (readMem .b32 a)
    writeMmx dst (unpackBlock .low lane.bits (← readMmx dst) (Bits.zext 64 x))
  | .unpck .low lane (.vec (.legacy dst (.mem a))) =>
    runOnLowHalf dst a (unpackBlock .low lane.bits)
  | .unpck half lane v =>
    v.run (Packed.operands id lane.size) Shape.noFaultSuppression fun n _ =>
      zipLanes (blockBits n) (unpackBlock half lane.bits)
  | .shuffle op v control =>
    v.run (Unary.operands id op.lane) Shape.noFaultSuppression fun _ _ _ x => op.apply control x
  | .shufp lane v control =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ _ =>
      shuffleGroups lane.bits (128 / lane.bits) control
  | .vshuf lane v control =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun n _ =>
      shuffleGroups 128 (n / 128) control
  | .vperm2 _ dst left right control =>
    runAt .vex .v256 dst left right fun _ => chooseBlocks control
  | .pshufb v =>
    v.run (Packed.operands VecMem.source .b8) Shape.noFaultSuppression fun _ _ => shuffleBytes
  | .vpermil lane v =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ _ a b => pickInBlocks a b lane
  | .vperm op lane v =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ old a b =>
      op.apply lane.bits old a b
  | .vpmultishiftqb v =>
    (v.operands id .b8).run (Shape.allLanesOf .b64) fun _ _ => zipLanes 64 bytesAt
  | .vpshufbitqmb v => do
    let (a, b) ← readPair (v.shape .b8) v.left v.right.source
    writeBits (v.shape .b8) v.dst fun i => (a.lane 64 (i / 8)).bit (b.field (8 * i) 6)
  | .palignr v count =>
    v.run (Packed.operands VecMem.source .b8) Shape.noFaultSuppression fun n _ =>
      zipLanes (blockBits n) (alignRight (8 * count.toNat))
  | .valign lane v count =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun n _ =>
      alignRight (lane.bits * count.toNat % n)
  | .shiftBytes direction v count =>  -- PSLLDQ PSRLDQ
    v.embed.run (Unary.operands id .b8) Shape.noFaultSuppression fun n _ _ =>
      mapLanes (blockBits n) fun x => direction.shift x (8 * count.toNat)
  | .blend lane v control =>
    (v.operands Empty.elim lane.size).run Shape.faultSuppression fun _ _ =>
      blendLanes lane.bits fun i => control.bit (i % 8)
  | .blendv lane v => do
    let signs ← readVec 256 v.selector
    v.sources.operands.run Shape.faultSuppression fun _ _ =>
      blendLanes lane.bits (laneSign lane.bits signs)
  | .vblendm lane operands => do
    let v := operands.operands id lane.size
    let right ← readSource v.shape v.shape.bits v.right
    let left ← inactiveLanes v.shape.bits v.left v.shape.masking
    let active ← activeLanes v.shape
    writeVec v.shape.encoding v.dst (blendLanes lane.bits active.contains left right)
  | .vbroadcast lane operands => do
    let v := operands.operands VecMem.source lane.size
    writeLanes v.shape v.dst (← readBroadcast v.shape v.right)
  | .vpbroadcastGpr lane length masking dst src => do
    writeLanes ⟨.evex, length, lane, masking⟩ dst (replicate length.bits (← src.read lane))
  | .vbroadcast32x2 _ length masking dst src =>
    broadcastGroup ⟨.evex, length, .b32, masking⟩ 64 dst src
  | .vbroadcastBlock lane block form dst src =>
    broadcastGroup (form.shape id lane.size) block.length.bits dst (.mem src)
  | .vcompress lane v => do
    let s := v.shape lane.size
    writeCompressed s (← readVec s.bits v.src) v s.masking
  | .vexpand lane length masking dst src => do
    let s : Shape := ⟨.evex, length, lane.size, masking⟩
    let x ← readCompressed s src masking
    writeLanes s dst (expandLanes lane.bits (← activeLanes s) x)

end X86.Insn
