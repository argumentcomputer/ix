-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.BusLock
public import X86.Sem.Segmentation

/-! How instructions reach memory. `locate` checks segments, alignment and paging, and returns
physical addresses; `load`, `store` and `lockedRmw` cannot fault. An instruction that makes its
checks first therefore faults before it writes anything. -/

@[expose] public section
namespace X86.Sem
variable {n : Nat}

def programAccess (kind : AccessKind) : Sem Access := do
  let r ← regs
  pure ⟨kind, if r.inUserMode then .user else .supervisor r.systemFlags.ac, r.addressWidth⟩

/-! ## Paging for a linear address that segmentation has accepted -/

abbrev translateLinear (la : Bits 64) (kind : AccessKind) : Sem PAddr := do
  lift (Physical.translate la (← programAccess kind))

abbrev locatePages (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
  lift (Physical.locate la size (← programAccess kind))

abbrev loadLinear (atomicity : Atomicity) (la : Bits 64) (n : Nat) : Sem (Bits n) := do
  lift (Physical.loadLinear (← cpu) atomicity (← programAccess .read) la n)

abbrev storeLinear (atomicity : Atomicity) (kind : StoreKind) (la : Bits 64) (v : Bits n) :
    Sem Unit := do
  lift (Physical.storeLinear (← cpu) atomicity kind (← programAccess .write) la v)

/-! ## Segments and alignment -/

def checkLass (s : Seg) (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Unit := do
  let acc ← programAccess kind
  raiseIf (Segmentation.lassViolation (← regs) acc la size) (Segmentation.fault s)

def baseCheck : Size32Up → Choice
  | .b64 => .baseChecked64
  | .b32 => .baseChecked32

/-- FS and GS may also check their base and the offset on their own. -/
def linearAddress (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
    Sem (Bits 64) := do
  let r ← regs
  let la ← lift (Segmentation.linear r s offset size kind)
  let based := s == .fs || s == .gs
  let base := Segmentation.longModeBase r s
  let refused : Sem Unit := raise (Segmentation.fault s)
  whenShownIf .offsetCheckedBeforeBase (based && !Segmentation.canonicalRange r offset size) refused
  whenShownIf (baseCheck r.addressWidth) (based && !Segmentation.canonicalBase r base) refused
  whenShownIf .basedWrapFaults (based && Segmentation.wrapsUp base offset size && la.msb) refused
  when (kind != .execute) (checkLass s la size kind)
  pure la

/-- An access in state `r` that names no segment, such as to a system table; `refused` raises
the fault for a bad address. SDM 3A 4.4 does not say whether the address loses its tag, nor does
APM 2 5.10.2 for shadow stacks. -/
def locateLinear (r : Regs) (la : Bits 64) (size : Nat) (acc : Access) (refused : Sem Unit) :
    Sem Loc := do
  let doubtful := Segmentation.tagged r la && (acc.isShadow || !r.efer.uaie)
  let a ← if doubtful then anyOf la [Segmentation.untag r la] else pure la
  when (Segmentation.tagged r (Segmentation.lastByte la size)) (maybe refused)
  when (!Segmentation.canonicalRange r a size || Segmentation.lassViolation r acc a size) refused
  lift (Physical.locate a size acc)

def checksAlignment (r : Regs) : Bool := r.cr0.am && r.systemFlags.ac && r.inUserMode

/-- User code may ask for misaligned accesses to fault; for vectors the check is optional.
SDM 3A 7.15, vector 17. -/
def checkAlignment (la : Bits 64) (size : Nat) : Sem Unit := do
  let aligned16 := la.toNat % 16 == 0
  when (checksAlignment (← regs) && la.toNat % size != 0)
    (if size ≤ᵇ 8 then alignmentFault
     else whenShown (if aligned16 then .wideAlignmentChecked else .vectorAlignmentChecked)
       alignmentFault)

/-- As `linearAddress`, with the check of alignment. If only the end of the operand is out of range,
its start may fault first. SDM 3A 7.9. -/
def linearAligned (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
    Sem (Bits 64) := do
  match ← attempt (linearAddress s offset size kind) with
  | .inr la => do
    checkAlignment la size
    pure la
  | .inl e => do
    let start ← linearAddress s offset 1 kind
    let r ← regs
    let misaligned := checksAlignment r && r.in64BitMode && size ≤ᵇ 8 && start.toNat % size != 0
    whenShown (if misaligned then .endBeforeAlignment else .endFaultsFirst) (raise e)
    checkAlignment start size
    void (translateLinear start kind)
    raise e

def locate (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
  locatePages (← linearAligned s offset size kind) size kind

/-! ## Loads and stores -/

def loadAs (atomicity : Atomicity) (n : Nat) (loc : Loc) : Sem (Bits n) := do
  lift (Physical.load (← cpu) atomicity n loc)

def load (n : Nat) (loc : Loc) : Sem (Bits n) := loadAs .ordinary n loc

/-- A load of no bytes, which later loads do not pass. -/
def orderLoads : Sem Unit := void (load 8 [])

def storeAs (atomicity : Atomicity) (kind : StoreKind) (loc : Loc) (v : Bits n) : Sem Unit := do
  lift (Physical.store (← cpu) atomicity kind loc v)

def store (loc : Loc) (v : Bits n) : Sem Unit := storeAs .ordinary .plain loc v

/-- An ordinary access, or single bytes under `d`. -/
def atomicUnless (d : Choice) : Sem Atomicity := do
  pure (if ← shows d then .bytewise else .ordinary)

def transfer (atomicity : Atomicity) (kind : StoreKind) (order : MoveOrder)
    (ms : List (DataMove n)) : Sem Unit := do
  lift (Physical.transfer (← cpu) atomicity kind order ms)

/-- Make the moves and run `guard`, one after another if `inOrder`. Otherwise every check comes
first, so that a fault stores nothing, except under `partialStoreOnFault`. -/
def storeFrame (inOrder : Bool) (moves : List (Sem (DataMove n))) (guard : Sem Unit) :
    Sem Unit := do
  let made := moves.map fun m => do transfer .ordinary .plain .inOrder [← m]
  if inOrder then Sem.forM id (made ++ [guard])
  else if ← shows .partialStoreOnFault then void (parAll (made ++ [guard])) else do
    let found ← par guard (parAll moves)
    transfer .ordinary .plain (if ← shows .accessesReorder then .free else .inOrder) found.2

def loadAt (atomicity : Atomicity) (s : Seg) (offset : Bits 64) (n : Nat) : Sem (Bits n) := do
  loadLinear atomicity (← linearAligned s offset (n / 8) .read) n

/-- Locate and store. A wide store may fault part of the way through. -/
def storeAt (atomicity : Atomicity) (kind : StoreKind) (s : Seg) (offset : Bits 64) (v : Bits n) :
    Sem Unit := do
  storeLinear atomicity kind (← linearAligned s offset (n / 8) .write) v

/-- The atomic read-modify-write of an instruction with the LOCK prefix. Returns the old value. -/
def lockedRmw (loc : Loc) (f : Bits n → Bits n) : Sem (Bits n) := do
  when (← detectsBusLocks) (noteBusLock (loc.headD 0) loc.length)
  lift (Physical.rmw .lock loc f)

/-- An atomic update of a system structure, which need not wait for older stores. -/
def implicitRmw (loc : Loc) (f : Bits n → Bits n) : Sem (Bits n) :=
  lift (Physical.rmw .implicit loc f)

def fence (f : Fence) : Sem Unit := ask (.fence f)

def discardPrefetch : Sem Unit := do
  fence .discardPrefetch
  ask (.changeTlb .dropFailedWalks)

/-- Drain stores and drop fetched code. In a kernel, a write through CR8 has then arrived. -/
def serialize : Sem Unit := do
  fence .drain
  discardPrefetch
  when (!(← startRegs).inUserMode) (ask (.writeApic fun a => { a with priorityMoved := false }))

def locateCode (offset : Bits 64) : Sem PAddr := do
  let la ← linearAddress .cs offset 1 .execute
  checkLass .cs la 1 .execute
  translateLinear la .execute

def fetchCode (loc : Loc) : Sem (List Byte) := do
  match ← ask (.fetch loc) with
  | some bytes => pure bytes
  | none => stuck .staleCode

def checkFetch (offset : Bits 64) : Sem Unit := do void (fetchCode [← locateCode offset])

/-- A value to copy, which may be loaded before its slot is translated. -/
def copyFrom (n : Nat) (loc : Loc) : Sem (MoveSource n) := do
  if ← shows .accessesReorder then do pure (.value (← load n loc)) else pure (.memory loc)

end X86.Sem
