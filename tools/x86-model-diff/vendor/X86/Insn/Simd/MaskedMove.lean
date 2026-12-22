-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Arith.Shuffle

/-! Moves of the lanes a mask selects. A gather loads, and a scatter stores, one lane at each of
several addresses; a fault keeps the lanes already done. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {α : Type}

/-- The lanes still to do: the sign bits of a vector register, or a mask register. -/
inductive LaneMask
  | signBits (v : VReg)
  | opmask (k : KReg)

def LaneMask.select (lane : Size) (lanes : List Nat) : LaneMask → Sem (List Nat)
  | .signBits v => do return lanes.filter (laneSign lane.bits (← readVec 512 v))
  | .opmask k => do return lanes.filter (← readMask k).bit

/-- Select exactly the given lanes. -/
def LaneMask.assign (lane : Size) (lanes : List Nat) : LaneMask → Sem Unit
  | .signBits v => setVec v (setLanes 0#512 (lanes.map fun i => (i, Bits.allOnes lane.bits)))
  | .opmask k => writeMask k (Bits.ofFlags 64 (lanes.map fun i => (i, true)))

/-- Deselect the given lanes and change nothing else. -/
def LaneMask.clear (lane : Size) (lanes : List Nat) : LaneMask → Sem Unit
  | .signBits v => do
    setVec v (setLanes (← readVec 512 v) (lanes.map fun i => (i, 0#lane.bits)))
  | .opmask k => do
    writeMask k ((← readMask k) &&& ~~~Bits.ofFlags 64 (lanes.map fun i => (i, true)))

/-- An unselected lane, or its first byte, may still be translated, and may fault. -/
def probeLane (lane : Size) (a : Address) (kind : AccessKind) (i : Nat) : Sem Unit := do
  whenShown .unselectedLaneTranslated do
    let firstByte := lanePiece .b8 a kind (i * lane.bytes)
    match ← attempt (if ← anyBool then firstByte else lanePiece lane a kind i) with
    | .inl e => do raiseIf (← shows .maskedLaneFault) e
    | .inr _ => pure ()

/-- A VEX masked move may be tried whole, without alignment checking. An operand that is found
does not wrap, and all of it may match breakpoints. -/
def trySignMasked (shape : Shape) (a : Address) (kind : AccessKind) : Sem Address := do
  let loads := kind == .read
  let apart := laneBase (usually .maskedMadeWhole true) a
  if !(← shows (if loads then .maskedTriedWhole else .maskedMadeWhole)) then apart else do
    let watched :=
      if loads then quirk .maskedLoadWatchedWhole else shows .maskedMadeWhole
    if ← withoutAlignmentCheck (tryWhole watched shape.bits a kind) then unwrapped a else apart

/-- The selected lanes of a VEX masked move. -/
def maskedLanes (shape : Shape) (mask : VReg) (a : Address) (kind : AccessKind) :
    Sem (List Nat) := do
  let lanes ← LaneMask.select shape.lane shape.lanes (.signBits mask)
  Sem.forM (probeLane shape.lane a kind) (shape.lanes.filter fun i => !lanes.contains i)
  pure lanes

/-- A store masked by sign bits. It may write lane 0 and then all lanes, at once or after fetching
the instruction again. RF prevents a second restart. -/
def storeSignMasked (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
  let tried ← showsIf .maskedStoreRestarts (n == 128 && lanes.contains 0)
  let early ← if tried then succeeds (lanePieces lane a .write lanes) else pure false
  when early (storeChecked .plain lane a x [0])
  if ← anyBoolIf (early && !(← startRegs).systemFlags.rf) then do
    setResumeFlag
    restart
  else storeLanes lane a lanes x

/-- A store of some lanes that checks the others too: always (`id`) or `whenShown`. -/
def storeCheckingAll (howOften : Sem Unit → Sem Unit) (kind : StoreKind) (lane : Size) (a : Address)
    (lanes : List Nat) (x : Bits n) : Sem Unit := do
  let all := List.range (n / lane.bits)
  let part := fun (group : List Nat) => do
    howOften (void (lanePieces lane a .write group))
    storeChecked kind lane a x (group.filter lanes.contains)
  howOften (void (linearAligned a.seg (← effectiveAddress a) (n / 8) .write))
  if ← shows .partialStoreOnFault then do
    unlessShown .laterFaultFirst (howOften (void (lanePieces lane a .write all)))
    Sem.forM (fun i => part [i]) (← lift (Prog.shuffle .accessesReorder all))
  else part all

/-- Unselected bytes may fault. SDM 2 and APM 4 MASKMOVDQU, APM 5 MASKMOVQ. -/
def streamSelectedBytes (seg : Seg) (addressSize : Size16Up) (x mask : Bits n) : Sem Unit := do
  let a := Address.inReg seg .rdi addressSize
  let selected := (List.range (n / 8)).filter (laneSign 8 mask)
  whenShownIf .maskmovAlignmentChecked
    (checksAlignment (← regs) && (← linearStart a).toNat % (n / 8) != 0)
    alignmentFault
  whenShownIf .maskmovUpperFirst (n == 128) (void (locateMem (a.plus 8) 8 .write))
  whenShown .maskmovHalvesChecked
    (Sem.forM (fun i => void (locateMem (a.plus (8 * i)) 8 .write)) (List.range (n / 64)))
  let watched := quirk .maskmovWatchedWhole
  Sem.forM (fun i => do watchRange watched (← linearStart (a.plus (8 * i))) 8 .write)
    (List.range (n / 64))
  if ← quirkIf .maskmovInHalves ((← overhang a (n / 8)) != 0) then do
    void (parAll ((List.range (n / 64)).map fun i => do
      let half ← unwrapped (a.plus (8 * i))
      storeCheckingAll (whenShown .maskmovChecksAll) .nonTemporal .b8 half
        ((List.range 8).filter fun j => selected.contains (8 * i + j)) (x.lane 64 i)))
  else storeCheckingAll (whenShown .maskmovChecksAll) .nonTemporal .b8 a selected x

def elementCount (shape : Shape) (indexSize : Size) : Nat :=
  shape.bits / max shape.lane.bits indexSize.bits

def elementOffset (indexSize : Size) (a : Vsib) (i : Nat) : Sem (Bits 64) := do
  let index := Bits.sext 64 ((← readVec 512 a.index).lane indexSize.bits i) <<< a.scale.shift
  effectiveAddress ⟨a.seg, .regs a.base none, a.disp + index, a.addressSize⟩

/-- Try `f` on every lane, in any order under `d`. -/
def attemptAll (d : Choice) (f : Nat → Sem α) (lanes : List Nat) :
    Sem (List (Nat × Sum Exception α)) := do
  let trees ← Sem.mapM (fun i => detach (f i)) lanes
  pure (lanes.zip (← lift (Prog.parAll d (trees.map Prog.attempt))))

def firstFault : List (Nat × Sum Exception α) → Option Exception
  | [] => none
  | (_, .inl e) :: _ => some e
  | (_, .inr _) :: rest => firstFault rest

def untilFault (f : Nat → Sem α) : List Nat → Sem (List (Nat × Sum Exception α))
  | [] => pure []
  | i :: rest => do
    match ← attempt (f i) with
    | .inl e => pure [(i, .inl e)]
    | .inr x => do pure ((i, .inr x) :: (← untilFault f rest))

/-- Lanes above a fault may be tried. -/
def attemptLanes (d : Choice) (f : Nat → Sem α) (lanes : List Nat) :
    Sem (List (Nat × Sum Exception α)) := do
  if !(← shows .laterLanesTried) then untilFault f lanes else do
    let k := lanes.length - (← anyUpTo lanes.length)
    let low ← attemptAll d f (lanes.take k)
    if (firstFault low).isSome then pure low else do pure (low ++ (← attemptAll d f (lanes.drop k)))

/-- The lanes that `find` locates before its first fault may be loaded in any order. -/
def attemptLoads (find : Nat → Sem Loc) (f : Nat → Sem α) (lanes : List Nat) :
    Sem (List (Nat × Sum Exception α)) := do
  let found ← if ← shows .loadsReorder then untilFault find lanes else pure []
  let k := (found.takeWhile (·.2.isRight)).length
  let low ← attemptAll .loadsReorder f (lanes.take k)
  if (firstFault low).isSome then pure low
  else do pure (low ++ (← attemptLanes .loadsReorder f (lanes.drop k)))

/-- Lanes below the first fault complete; lanes above it may. -/
def completed : (faulted : Bool) → List (Nat × Sum Exception α) → Sem (List (Nat × α))
  | _, [] => pure []
  | _, (_, .inl _) :: rest => completed true rest
  | faulted, (i, .inr a) :: rest => do
    let keep ← if faulted then shows .laterFaultFirst else pure true
    let others ← completed faulted rest
    pure (if keep then (i, a) :: others else others)

/-- Rewrite the mask to select exactly those of `lanes` that it selects now. -/
def LaneMask.tidy (mask : LaneMask) (lane : Size) (lanes : List Nat) : Sem Unit := do
  mask.assign lane (← mask.select lane lanes)

def LaneMask.tidied : LaneMask → Choice
  | .signBits _ => .gatherTidiesMask
  | .opmask _ => .opmaskTidied

/-- Record progress in the mask. After some progress a fault may wait for the next attempt. -/
def finishLanes (shape : Shape) (mask : LaneMask) (lanes finished : List Nat) :
    Option Exception → Sem Unit
  | none => mask.assign shape.lane []
  | some e => do
    mask.clear shape.lane finished
    let pending := (lanes.filter fun i => !finished.contains i).headD 0
    whenShown .gatherClearsLowerMask (mask.clear shape.lane (List.range pending))
    whenShown mask.tidied (mask.tidy shape.lane shape.lanes)
    whenShown .gatherTidiesUsedMask (mask.tidy shape.lane lanes)
    commitProgress
    raiseIf (finished.isEmpty || !(← shows .gatherDefersFault)) e
    suspendInstruction

/-- How many low bits of a gather's destination or vector mask are not cleared. -/
def keptBits (shape : Shape) (indexSize : Size) (faulted : Bool) (cuts : Choice) :
    Sem Nat := do
  if !faulted || (← showsIf .gatherClearsUnused faulted) then
    pure (elementCount shape indexSize * shape.lane.bits)
  else do pure (if ← shows cuts then shape.bits else 512)

def LaneMask.cutsResult (progress : Bool) : LaneMask → Choice
  | .signBits _ => if progress then .vexGatherCutsResult else .idleGatherCutsResult
  | .opmask _ => if progress then .evexGatherCutsResult else .idleGatherCutsResult

def LaneMask.keepLow (bits : Nat) : LaneMask → Sem Unit
  | .signBits v => keepLowBits bits v
  | .opmask _ => pure ()

/-- After a fault, the destination and the mask may keep different widths. -/
def gatherLanes (shape : Shape) (indexSize : Size) (dst : VReg) (src : Vsib)
    (mask : LaneMask) : Sem Unit := do
  let lanes ← mask.select shape.lane (List.range (elementCount shape indexSize))
  let atomicity ← atomicUnless .gatherElementTears
  let find := fun i => do locateLane shape.lane src.seg (← elementOffset indexSize src i) .read
  let results ← attemptLoads find (fun i => do loadAs atomicity shape.lane.bits (← find i)) lanes
  let finished ← completed false results
  let cuts := mask.cutsResult (!finished.isEmpty)
  let anyKept := keptBits shape indexSize (firstFault results).isSome
  writeVec shape.encoding dst (setLanes (← readVec (← anyKept cuts) dst) finished)
  mask.keepLow (← anyKept .gatherCutsMask)
  finishLanes shape mask lanes (finished.map (·.1)) (firstFault results)

/-- A store of a scatter, with the offsets its lane covers in the segment. -/
structure Scattered where
  offsets : List Nat
  piece : Piece

def locateScattered (lane indexSize : Size) (a : Vsib) (i : Nat) : Sem Scattered := do
  let offset ← elementOffset indexSize a i
  let loc ← locateLane lane a.seg offset .write
  pure ⟨List.range' offset.toNat lane.bytes, i * lane.bytes, loc⟩

/-- A lane that later lanes overwrite may be skipped. -/
def skipOverwritten : List Scattered → Sem (List Scattered)
  | [] => pure []
  | s :: rest => do
    let later ← skipOverwritten rest
    let covered := s.offsets.all (later.flatMap (·.offsets)).contains
    let skip ← showsIf .accessesReorder covered
    pure (if skip then later else s :: later)

def Scattered.split (atomicity : Atomicity) (s : Scattered) : Sem (List Scattered) := do
  pure ((← lift (Physical.split (← cpu) atomicity true s.piece)).map fun p => { s with piece := p })

def storeScattered (x : Bits n) (lanes : List Scattered) : Sem Unit := do
  let atomicity ← atomicUnless .gatherElementTears
  let stores := (← Sem.mapM (Scattered.split atomicity) (← skipOverwritten lanes)).flatten
  let disjointPass ← shows .storesReorder
  let overlappingPass ← shows .scatterOverlapReorders
  let ordered ← lift (Prog.reorder (fun later earlier =>
    if overlap later.offsets earlier.offsets then overlappingPass else disjointPass) stores)
  lift (Physical.storePieces .plain x (ordered.map (·.piece)))

/-- Whether no two lanes, starting at these offsets, overlap. -/
def apart (lane : Size) : List (Bits 64) → Bool
  | [] => true
  | a :: rest =>
    let covered := fun (b : Bits 64) => List.range' b.toNat lane.bytes
    !overlap (covered a) (rest.flatMap covered) && apart lane rest

/-- The lanes in `done` that overlap no lower lane still to be stored. `waiting` holds the offsets
of those met so far. -/
def settled (lane : Size) (done : List Nat) (waiting : List (Bits 64)) :
    List (Nat × Bits 64) → List Nat
  | [] => []
  | (i, a) :: rest =>
    match done.contains i && waiting.all fun b => apart lane [a, b] with
    | true => i :: settled lane done waiting rest
    | false => settled lane done (a :: waiting) rest

/-- A lane stored above a fault is stored again if a lower lane will overwrite it. -/
def countedLanes (lane : Size) (done : List Nat) (lanes : List (Nat × Bits 64)) :
    Sem (List Nat) := do
  let kept := settled lane done [] lanes
  pure (if ← showsIf .scatterOverlapReorders (kept != done) then done else kept)

/-- Every lane is located first, or under `partialStoreOnFault` just before its store. -/
def scatterLanes (shape : Shape) (indexSize : Size) (dst : Vsib) (src : VReg) (mask : KReg) :
    Sem Unit := do
  let lanes ← (LaneMask.opmask mask).select shape.lane (List.range (elementCount shape indexSize))
  let x ← readVec 512 src
  let late ← shows .partialStoreOnFault
  let offsets ← Sem.mapM (elementOffset indexSize dst) lanes
  let stores := if apart shape.lane offsets then .storesReorder else .scatterOverlapReorders
  let results ← attemptLanes (if late then stores else .accessesReorder)
    (fun i => do
      let s ← locateScattered shape.lane indexSize dst i
      when late (storeScattered x [s])
      pure s) lanes
  let stored := results.filterMap fun r => r.2.getRight?.map fun s => (r.1, s)
  let finished ← if late then pure stored else completed false results
  when (!late) (storeScattered x (finished.map (·.2)))
  let counted ← countedLanes shape.lane (finished.map (·.1)) (lanes.zip offsets)
  finishLanes shape (.opmask mask) lanes counted (firstFault results)

end X86.Insn
