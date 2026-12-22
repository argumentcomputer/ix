-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MaskedMove

/-! Vector moves. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n w : Nat} {Mask Source : Type}

def Merged.withLane (v : Merged Mask Source) (i : Nat) (x : Bits w) : Sem (Bits 128) := do
  pure (setLaneAt i (← readVec 128 v.left) x)

/-- Lane `i` of a register, or the one lane in memory. -/
def VecMem.readLane (lane : Size) (i : Nat) : VecMem → Sem (Bits lane.bits)
  | .reg v => do return (← readVec 128 v).lane lane.bits i
  | .mem a => readMem lane a

def checkMoveAlignment (alignment : Alignment) (shape : Shape) (a : Address) : Sem Atomicity := do
  let aligned := alignment == .aligned
  let idle := (← activeLanes shape).isEmpty
  when (← if idle then showsIf .idleMoveAligned aligned else pure aligned)
    (requireAligned a shape.bytes)
  pure (if aligned then .alignedMove else .move)

def streamTo (a : Address) (x : Bits n) : Sem Unit := storeUnmasked .nonTemporal .nonTemporal a x

/-- A 128-bit MOVDDUP reads only the lane it uses, and so may each half of a 256-bit one. -/
def readDuplicated (shape : Shape) : VecSource → Length → Sem (Bits shape.bits)
  | .mem a, .v128 => readSource shape.noFaultSuppression shape.bits (.broadcast a)
  | .mem a, .v256 => do
    if ← shows .vmovddupReadsLess then do
      let (low, high) ← inTurn .partOrderFree (readMem .b64 a) (readMem .b64 (a.plus 16))
      pure (Bits.ofList shape.bits [low, low, high, high])
    else do pure (duplicate 64 .low (← loadUnmasked .ordinary shape.bits a))
  | src, _ => do return duplicate 64 .low (← readSource shape.noFaultSuppression shape.bits src)

/-- Inactive lanes of memory are not written but still fault and match breakpoints. -/
def VecDest.writeCheckingAll (s : Shape) (x : Bits n) : VecDest → Sem Unit
  | .mem (.evex _ (some _)) dst _ => do
    watchRange (do return !(← shows .plainTrapsInexact)) (← linearStart dst) (n / 8) .write
    storeCheckingAll id .plain s.lane (← laneBase (shows .wrapFree) dst) (← activeLanes s) x
  | v => v.write s x

/-- Length zero means 64. The upper half, and a field that passes bit 63, are undefined. -/
def updateField (u : ChipResult) (dst src : VReg) (length index : Bits 6)
    (f : Bits 64 → Nat → Bits 64) : Sem Unit := do
  let width := (length - 1#6).toNat + 1
  let inputs := [(← readVec 128 dst).toNat, (← readVec 128 src).toNat, length.toNat, index.toNat]
  let any := (← undefinedResult u 128) inputs
  let low := f (← readVec 64 dst) width
  writeVec .legacy dst (if index.toNat + width ≤ᵇ 64 then any.splice 0 low else any)

def extractField (dst : VReg) (length index : Bits 6) : Sem Unit :=
  updateField .extrq dst dst length index fun old width =>
    Bits.zext 64 (old.slice index.toNat width)

def insertField (dst src : VReg) (length index : Bits 6) : Sem Unit := do
  let x ← readVec 64 src
  updateField .insertq dst src length index fun old width =>
    old.splice index.toNat (x.slice 0 width)

def SimdMove.shape : SimdMove → Shape
  | .mov _ lane form _ _ => form.shape id lane.size
  | .movStore _ lane form _ _ => form.shape merging lane.size
  | .lddqu form _ _ => form.shape Empty.elim .b64
  | .vmovrs lane length masking _ _ => ⟨.evex, length, lane, masking⟩
  | .movntdq form _ _ | .movntp _ form _ _ | .movntdqa form _ _ =>
    form.shape (fun _ => .none) .b64
  | .movFromInt encoding _ _ _ | .movToInt encoding _ _ _ | .movLowest encoding _ _ _
  | .movHalfStore _ _ encoding _ _ | .pextr encoding _ _ _ _ | .extractps encoding _ _ _
  | .maskmovdqu encoding _ _ _ _ => .whole encoding .v128 .b64
  | .movntScalar _ _ _ | .extrq _ _ | .extrqImm _ _ _ | .insertq _ _ | .insertqImm _ _ _ _ =>
    .whole .legacy .v128 .b64
  | .movScalar lane v => v.form.shape id lane.size
  | .movScalarLoad lane form _ _ => form.shape id lane.size
  | .movScalarStore lane form _ _ => form.shape merging lane.size
  | .movHalf _ _ v | .insertps v _ _ _ => v.form.shape (fun _ => .none) .b64
  | .pinsr _ v _ => v.form.shape (fun _ => .none) .b64
  | .movddup v => (v.operands VecMem.source .b64).shape
  | .duplicateHalf _ v => (v.operands VecMem.source .b32).shape
  | .widen _ widths v => (v.operands VecMem.source widths.wide).shape
  | .narrow _ widths v => v.shape widths.narrow
  | .movmsk lane form _ _ => form.shape Empty.elim lane.size
  | .pmovmskb form _ _ => form.shape Empty.elim .b8
  | .vinsert lane _ v _ => (v.operands VecMem.source lane.size).shape
  | .vextract lane _ v _ => v.shape lane.size
  | .vmaskmovLoad lane length _ _ _ | .vmaskmovStore lane length _ _ _
  | .vgatherVex lane _ length _ _ _ =>
    .whole .vex length.length lane.size
  | .vgather lane _ length _ _ _ | .vscatter lane _ length _ _ _ => .whole .evex length lane.size

def SimdMove.run (instr : SimdMove) : Sem Unit :=
  let shape := instr.shape
  match instr with
  | .mov _ _ _ dst (.reg v) => do  -- MOVAPS MOVUPD MOVDQA and so on
    writeLanes shape dst (← readVec shape.bits v)
  | .mov alignment _ _ dst (.mem a) => do
    writeLanes shape dst (← loadVec shape (← checkMoveAlignment alignment shape a) shape.bits a)
  | .movStore alignment _ _ dst src => do
    storeVec shape (← checkMoveAlignment alignment shape dst) dst (← readVec shape.bits src)
  | .lddqu _ dst src | .vmovrs _ _ _ dst src => do
    writeLanes shape dst (← loadVec shape .move shape.bits src)
  | .movntdq _ dst src | .movntp _ _ dst src => do
    requireAligned dst shape.bytes
    streamTo dst (← readVec shape.bits src)
  | .movntdqa _ dst src => do
    requireAligned src shape.bytes
    let x ← loadVec shape .ordinary shape.bits src
    let early ← shows .nonTemporalLoadsReorder
    writeLanes shape dst (← if early then anyBits shape.bits else pure x)
  | .movntScalar lane dst src => do streamTo dst (← readVec lane.bits src)
  | .movFromInt encoding lane dst src => do  -- VMOVW MOVD MOVQ
    writeVec encoding dst (Bits.zext 128 (← src.read lane.size))
  | .movToInt _ lane dst src => do  -- VMOVW MOVD MOVQ
    dst.write lane.size (← readVec lane.bits src)
  | .movLowest encoding lane dst src => do  -- VMOVW VMOVD MOVQ
    writeVec encoding dst (Bits.zext 128 (← readVec lane.bits src))
  | .movScalar lane v => do
    writeScalar shape v.dst (← v.withLane 0 (← readVec lane.bits v.src))
  | .movScalarLoad _ _ dst src => do
    writeScalar shape dst (Bits.zext 128 (← readScalar shape (.mem src)))
  | .movScalarStore lane _ dst src => do
    if (← activeLanes shape).contains 0 then do
      writeMem lane.size dst (← readVec lane.bits src)
    else touchMasked lane.bits dst .write
  | .movHalf _ half v => do  -- MOVLP MOVHP MOVHLPS MOVLHPS
    writeLanes shape v.dst (← v.withLane half.index (← v.src.readLane .b64 (1 - half.index)))
  | .movHalfStore _ half _ dst src => do  -- MOVLP MOVHP
    writeMem .b64 dst ((← readVec 128 src).lane 64 half.index)
  | .movddup v => do
    let w := v.operands VecMem.source .b64
    writeLanes shape w.dst (← readDuplicated shape w.right shape.length)
  | .duplicateHalf half v =>  -- MOVSLDUP MOVSHDUP
    (v.operands VecMem.source .b32).run Shape.noFaultSuppression fun _ _ _ x => duplicate 32 half x
  | .pinsr lane v index => do
    writeLanes shape v.dst (← v.withLane index.toNat (← v.src.read lane))
  | .pextr _ lane dst src index => do
    dst.write lane (laneAt lane.bits index.toNat (← readVec 128 src))
  | .extractps _ dst src index => do dst.write .b32 (laneAt 32 index.toNat (← readVec 128 src))
  | .insertps v srcIndex dstIndex zeroed => do
    let x ← v.withLane dstIndex.toNat (← v.src.readLane .b32 srcIndex.toNat)
    writeLanes shape v.dst (setLanes x ((Bits.onePositions zeroed).map fun i => (i, 0#32)))
  | .vinsert lane block v index =>
    (v.operands VecMem.source lane.size).run
      (fun s => { s.noFaultSuppression with length := block.length })
      fun _ _ left x => setLaneAt index.toNat left (Bits.zext block.length.bits x)
  | .vextract _ block v index => do
    v.writeCheckingAll shape (laneAt block.length.bits index.toNat (← readVec shape.bits v.src))
  | .extrq dst control => do
    let c ← readVec 64 control
    extractField dst (c.slice 0 6) (c.slice 8 6)
  | .extrqImm dst length index => extractField dst length index
  | .insertq dst src => do
    let c ← readVec 128 src
    insertField dst src (c.slice 64 6) (c.slice 72 6)
  | .insertqImm dst src length index => insertField dst src length index
  | .widen sign widths v => do
    let w := v.operands VecMem.source widths.narrow
    let x ← readSource w.shape (widths.narrowBits shape.bits) w.right
    writeLanes shape w.dst (Bits.ofLanes shape.bits widths.wide.bits fun i =>
      sign.extend widths.wide.bits (x.lane widths.narrow.bits i))
  | .narrow narrowing widths v => do
    let x ← readVec shape.bits v.src
    v.write shape (Bits.ofLanes (widths.narrowBits shape.bits) widths.narrow.bits fun i =>
      narrowing.apply widths.narrow.bits (x.lane widths.wide.bits i))
  | .movmsk _ _ dst src | .pmovmskb _ dst src => do
    setGpr dst (signBits shape.lane.bits (← readVec shape.bits src))
  | .maskmovdqu _ seg addressSize src mask => do
    streamSelectedBytes seg addressSize (← readVec 128 src) (← readVec 128 mask)
  | .vmaskmovLoad _ _ dst mask src => do
    let src ← trySignMasked shape src .read
    let lanes ← maskedLanes shape mask src .read
    writeLanes shape dst (← loadLanes shape.bits shape.lane src lanes)
  | .vmaskmovStore _ _ dst mask src => do
    let dst ← trySignMasked shape dst .write
    let lanes ← maskedLanes shape mask dst .write
    storeSignMasked shape.lane dst lanes (← readVec shape.bits src)
  | .vgatherVex _ index _ dst src mask => gatherLanes shape index.size dst src (.signBits mask)
  | .vgather _ index _ dst src mask => gatherLanes shape index.size dst src (.opmask mask.reg)
  | .vscatter _ index _ dst src mask => scatterLanes shape index.size dst src mask.reg

end X86.Insn
