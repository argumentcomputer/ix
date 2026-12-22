-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint
public import X86.Insn.ReadWrite
public import X86.Arith.Lanes
public import X86.Syntax.VecShape

/-! Masks, and vectors in memory. An inactive lane is not loaded or stored and does not fault, but
processors differ in what they check and translate around the active ones. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

def readMask (k : KReg) : Sem (Bits 64) := do return (← regs).mask.get k

def writeMask (k : KReg) (x : Bits 64) : Sem Unit :=
  modifyRegs fun r => { r with mask := r.mask.set k x }

def activeAmong (lanes : List Nat) : Masking → Sem (List Nat)
  | .none => pure lanes
  | .merge k | .zero k => do return lanes.filter (← readMask k.reg).bit

def activeLanes (s : Shape) : Sem (List Nat) := activeAmong s.lanes s.masking

/-- The active lanes of an operand of `n` bits, which may be narrower than the vector. -/
abbrev activeWithin (s : Shape) (n : Nat) : Sem (List Nat) :=
  activeAmong (List.range (n / s.lane.bits)) s.masking

/-! ## Single lanes -/

/-- Single lanes are exempt from alignment checking. -/
def locateLane (lane : Size) (seg : Seg) (offset : Bits 64) (kind : AccessKind) : Sem Loc := do
  locatePages (← linearAddress seg offset lane.bytes kind) lane.bytes kind

/-- The same operand, with no part that wraps. -/
def unwrapped (a : Address) : Sem Address := do
  pure ⟨a.seg, .regs none none, ← effectiveAddress a, .b64⟩

/-- The operand as its lanes see it. Only lanes that are `apart` may wrap, within 64 bytes. -/
def laneBase (apart : Sem Bool) (a : Address) : Sem Address := do
  if (← overhang a 64) == 0 then pure a else do if ← apart then pure a else unwrapped a

def opmaskBase (a : Address) : Sem Address := laneBase (quirk .opmaskLanesApart) a

/-- Whether a lane past the end of the address range usually wraps. -/
def laneWraps (a : Address) : Sem Bool := do
  pure ((a.addressSize == .b32 && !(← regs).in64BitMode) || (← quirk .lanesWrap))

def lanePiece (lane : Size) (a : Address) (kind : AccessKind) (i : Nat) : Sem Piece := do
  pure ⟨i * lane.bytes, ← locateWrapping (← laneWraps a) a (i * lane.bytes) lane.bytes kind⟩

/-- Check one byte, anywhere in the given lanes. -/
def probeAnyByte (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) : Sem Unit :=
  whenShown .maskedFaultAnywhere do
    let bytes := lanes.flatMap fun i => List.range' (i * lane.bytes) lane.bytes
    void (lanePiece .b8 a kind (← anyOf (bytes.headD 0) (bytes.drop 1)))

/-- A fault may report any byte that faults, before or after lower lanes are translated. -/
def lanePieces (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) :
    Sem (List Piece) := do
  whenShownIf .accessesReorder (1 <ᵇ lanes.length) (probeAnyByte lane a kind lanes)
  match ← attempt (Sem.mapM (lanePiece lane a kind) lanes) with
  | .inr pieces => do
    let order := if kind == .write then Choice.storesReorder else .loadsReorder
    lift (Physical.unordered (← cpu) .lane (kind == .write) order pieces)
  | .inl e => do
    probeAnyByte lane a kind lanes
    raise e

/-- The two end bytes of the given lanes. -/
def laneEnds (lane : Size) (lanes : List Nat) : List Nat :=
  (lanes.take 1).map (· * lane.bytes) ++
    (lanes.reverse.take 1).map fun i => (i + 1) * lane.bytes - 1

/-- Check the first and last byte of the lanes against the segment. One past the end of the address
range may be left until it is accessed. -/
def checkLaneRange (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) : Sem Unit :=
  whenShown .maskedRangeFirst do
    Sem.forM (fun k => do
      let beyond := (← overhang a (k + 1)) != 0
      if ← usuallyIf .wrapFree (← laneWraps a) beyond then void (linearPart (a.plus k) 0 1 kind)
      else unlessShownIf .wrapFree beyond (void (linearPart a k 1 kind)))
      (laneEnds lane lanes)

def probeEnds (lane : Size) (a : Address) (lanes : List Nat) : Sem Unit := do
  checkLaneRange lane a .write lanes
  whenShown .maskedStoreProbesEnds
    (Sem.forM (fun k => void (lanePiece .b8 a .write k)) (laneEnds lane lanes))

def loadChecked (n : Nat) (lane : Size) (a : Address) (lanes : List Nat) : Sem (Bits n) := do
  lift (Physical.loadPieces n (← lanePieces lane a .read lanes))

/-- The given lanes of memory, and zero elsewhere. Each may be translated just before its load. -/
def loadLanes (n : Nat) (lane : Size) (a : Address) (lanes : List Nat) : Sem (Bits n) := do
  checkLaneRange lane a .read lanes
  if ← showsIf .accessesReorder (1 <ᵇ lanes.length) then do
    let values ← Sem.mapM (fun i => loadChecked n lane a [i])
      (← lift (Prog.shuffle .maskedFaultAnywhere lanes))
    pure (values.foldl (· ||| ·) 0#n)
  else loadChecked n lane a lanes

def storeChecked (kind : StoreKind) (lane : Size) (a : Address) (x : Bits n) (lanes : List Nat) :
    Sem Unit := do
  lift (Physical.storePieces kind x (← lanePieces lane a .write lanes))

/-- Past the end of the address range, lanes may be checked and stored one at a time. -/
def storeLanes (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
  probeEnds lane a lanes
  let singly ← if (← overhang a (n / 8)) == 0 then pure false else anyBool
  if singly then Sem.forM (fun i => storeChecked .plain lane a x [i]) lanes
  else if ← shows .partialStoreOnFault then do
    unlessShown .laterFaultFirst (void (lanePieces lane a .write lanes))
    Sem.forM (fun i => storeChecked .plain lane a x [i])
      (← lift (Prog.shuffle .storesReorder lanes))
  else storeChecked .plain lane a x lanes

/-! ## Whole vectors -/

/-- Half `i` of an operand of `n` bits. -/
abbrev Address.half (a : Address) (n i : Nat) : Address := a.plus (n / 16 * i)

abbrev checkHalves (n : Nat) (a : Address) : Sem Unit :=
  Sem.forM (fun i => void (locateMem (a.half n i) (n / 16) .write)) [0, 1]

/-- Whether an operand of `n` bits is two accesses, each with its own address and checks. -/
def inHalves (n : Nat) (kind : AccessKind) : Sem Bool :=
  showsIf (if n == 512 && kind == .write then .wideStoreHalvesApart else .upperHalfApart) (256 ≤ᵇ n)

def loadUnmasked (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) := do
  let half := fun i => readWide atomicity (n / 2) (a.half n i)
  if ← inHalves n .read then do
    let (low, high) ← loadInTurn .partOrderFree (half 0) (half 1)
    pure (Bits.zext n (high ++ low))
  else readWide atomicity n a

def mustAlign : Atomicity → Bool
  | .alignedMove | .nonTemporal => true
  | _ => false

def storeUnmasked (atomicity : Atomicity) (kind : StoreKind) (a : Address) (x : Bits n) :
    Sem Unit := do
  let half := fun i => writeWide atomicity kind (a.half n i) (x.lane (n / 2) i)
  when (n == 512 && mustAlign atomicity) (checkAlignedWrap a)
  if ← inHalves n .write then do
    unlessShown .partOrderFree (checkHalves n a)
    void (parUnder .storesReorder (half 0) (half 1))
  else writeWide atomicity kind a x

/-! ## Masked vectors -/

def succeeds {α : Type} (m : Sem α) : Sem Bool := do return (← attempt m).isRight

def withoutAlignmentCheck {α : Type} (m : Sem α) : Sem α := do
  let am := (← regs).cr0.am
  modifyRegs fun r => { r with cr0.am := false }
  let x ← m
  modifyRegs fun r => { r with cr0.am := am }
  pure x

/-- Try the access without its mask, and drop any fault. A hit in the lower half ends the try.
Returns whether the operand was found in one piece. -/
def tryWhole (watched : Sem Bool) (n : Nat) (a : Address) (kind : AccessKind) : Sem Bool := do
  let start ← linearStart a
  if ← inHalves n kind then do
    let low ← succeeds (locateMem a (n / 16) kind)
    when (low && (← rangeHits start (n / 16) kind) == 0#4)
      (void (succeeds (locateMem (a.plus (n / 16)) (n / 16) kind)))
    pure false
  else do
    let found ← succeeds (locateMem a (n / 8) kind)
    when found (watchRange watched start (n / 8) kind)
    pure found

/-- Either end of a masked operand, or of its lower half, may be translated, without a fault. -/
def touchEnds (n : Nat) (a : Address) (kind : AccessKind) : Sem Unit :=
  whenShown .unselectedLaneTranslated
    (Sem.forM (fun i => maybe (void (attempt (lanePiece .b8 a kind i))))
      [0, n / 16 - 1, n / 8 - 1])

/-- A masked operand of `n` bits is also tried whole under `tried`. -/
def touchUnder (tried : Choice) (n : Nat) (a : Address) (kind : AccessKind) : Sem Unit := do
  whenShown tried (void (tryWhole (shows .maskedMadeWhole) n a kind))
  touchEnds n a kind

def touchMasked (n : Nat) (a : Address) (kind : AccessKind) : Sem Unit :=
  touchUnder .maskedTriedWhole n a kind

def checkElementRange (lane : Size) (a : Address) : Masking → Sem Unit
  | .none => pure ()
  | _ => checkLaneRange lane a .read [0]

/-- One element of memory copied to the given lanes. -/
def loadBroadcast (n : Nat) (lane : Size) (a : Address) (masking : Masking) :
    List Nat → Sem (Bits n)
  | [] => do
    touchMasked lane.bits a .read
    pure 0#n
  | i :: rest => do
    checkElementRange lane a masking
    let loc ← locateMem a lane.bytes .read
    if ← shows .repeatedLoads then do
      let pieces := (i :: rest).map fun j => Piece.mk (j * lane.bytes) loc
      let shuffled ← lift (Physical.unordered (← cpu) .ordinary false .repeatedLoads pieces)
      lift (Physical.loadPieces n shuffled)
    else do
      let x ← load lane.bits loc
      pure (setLanes 0#n ((i :: rest).map fun j => (j, x)))

/-- A misaligned masked operand of `n` bits may fault if some lane is accessed. -/
def checkMaskedAlignment (n : Nat) (lane : Size) (a : Address) (kind : AccessKind)
    (lanes : List Nat) : Sem Unit := do
  let checked := n ≤ᵇ 64 || (← quirk .maskedOperandAlignment)
  let start := (← linearStart a).toNat
  when (checked && checksAlignment (← regs) && start % (n / 8) != 0 && !lanes.isEmpty) do
    checkLaneRange lane a kind lanes
    whenShown .firstLaneBeforeAlignment
      (void (linearPart a (lanes.headD 0 * lane.bytes) lane.bytes kind))
    whenShown (if start % lane.bytes == 0 then .maskedWholeAligned else .maskedAlignmentChecked)
      alignmentFault

/-- The active lanes of a masked memory operand of `n` bits. -/
def maskedAccess (s : Shape) (n : Nat) (a : Address) (kind : AccessKind) : Sem (List Nat) := do
  let lanes ← activeWithin s n
  checkMaskedAlignment n s.lane a kind lanes
  pure lanes

/-- The choice under which a masked operand is tried whole. -/
def triedUnder (n : Nat) (a : Address) : Atomicity → Sem Choice
  | .alignedMove => do
    let aligned := (← linearStart a).toNat % (n / 8) == 0
    pure (if aligned then .maskedTriedWhole else .unselectedLaneTranslated)
  | _ => pure .maskedTriedWhole

def loadVec (s : Shape) (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) :=
  match s.masking with
  | .none => loadUnmasked atomicity n a
  | _ => do
    touchUnder (← triedUnder n a atomicity) n a .read
    let a ← opmaskBase a
    loadLanes n s.lane a (← maskedAccess s n a .read)

/-- Whether the upper half of a store wraps and both halves can be written. -/
def halvesFound (tried : Choice) (n : Nat) (a : Address) : Sem Bool := do
  if !(← showsIf tried (n / 16 ≤ᵇ (← overhang a (n / 8)))) then pure false
  else do if ← inHalves n .write then succeeds (checkHalves n a) else pure false

def storeHalf (s : Shape) (a : Address) (x : Bits n) (i : Nat) : Sem Unit := do
  let count := n / 2 / s.lane.bits
  let lanes ← activeAmong (List.range' (count * i) count) s.masking
  let half ← unwrapped (a.half n i)
  storeLanes s.lane half (lanes.map (· - count * i)) (x.lane (n / 2) i)

/-- A 512-bit store of bytes may check its upper half again after it has stored the lower. -/
def storeActive (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
  if ← showsIf .partialStoreOnFault (n == 512 && lane == .b8) then do
    probeEnds lane a lanes
    void (lanePieces lane a .write lanes)
    storeChecked .plain lane a x (lanes.filter (· <ᵇ 32))
    storeLanes lane a (lanes.filter (32 ≤ᵇ ·)) x
  else storeLanes lane a lanes x

def storeVec (s : Shape) (atomicity : Atomicity) (a : Address) (x : Bits n) : Sem Unit :=
  match s.masking with
  | .none => storeUnmasked atomicity .plain a x
  | _ => do
    let tried ← triedUnder n a atomicity
    touchUnder tried n a .write
    if ← halvesFound tried n a then Sem.forM (storeHalf s a x) [0, 1] else do
      let a ← opmaskBase a
      storeActive s.lane a (← maskedAccess s n a .write) x

end X86.Insn
