-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config
public import X86.Machine.Prog
public import X86.Sem.Interleave

/-! From a linear address to memory requests. An access is translated to the physical address of
each byte, split into the pieces that are atomic, and issued piece by piece. Nothing here reads
or writes registers, so these computations may be interleaved. -/

@[expose] public section
namespace X86

/-- Which atomicity promise covers an access. SDM 3A 11.1.1, APM 2 7.3.2. -/
inductive Atomicity
  /-- Atomic inside an aligned 8 bytes. Intel also promises up to 8 bytes inside a cache line, and
  AMD, with AVX, 16 aligned bytes. -/
  | ordinary
  /-- As `ordinary`, for a vector move of 16 bytes or more that need not be aligned. -/
  | move
  /-- Atomic if 16 aligned bytes, on a processor with AVX. -/
  | alignedMove
  /-- Atomic inside an aligned 8 bytes. -/
  | nonTemporal
  /-- Atomic if aligned to its size, else two parts. SDM 2 and APM 3 MOVDIRI. -/
  | direct
  /-- A lane of a masked vector, for which nothing is promised. -/
  | lane
  /-- Only single bytes are atomic. -/
  | bytewise

/-- A vector move or non-temporal store. -/
def Atomicity.isMove : Atomicity → Bool
  | .move | .alignedMove | .nonTemporal => true
  | .ordinary | .direct | .lane | .bytewise => false

/-- All but `bytewise`, which may be cut between any bytes and land in any order. -/
def Atomicity.isSingle : Atomicity → Bool
  | .bytewise => false
  | _ => true

/-- The bytes at `loc` are those of an operand from byte `offset` on. -/
structure Piece where
  offset : Nat
  loc : Loc

inductive MoveSource (n : Nat)
  | value (v : Bits n)
  | memory (loc : Loc)

/-- One element of an instruction that stores several values. -/
structure DataMove (n : Nat) where
  src : MoveSource n
  dst : Loc

/-- Which accesses of a move may go ahead of older moves. -/
inductive MoveOrder
  /-- None. -/
  | inOrder
  /-- Its loads. -/
  | loadsFree
  /-- Its loads and stores. -/
  | free
  deriving DecidableEq

/-- One atomic access of the move numbered `move`. -/
structure MovePart where
  move : Nat
  isStore : Bool
  piece : Piece

namespace Physical
open Prog
variable {n : Nat}

/-! ## Translation -/

def translate (address : Bits 64) (acc : Access) : Prog PAddr := do
  let la := acc.width.wrap address
  match ← request (.translate la acc) with
  | .ok a => pure a
  | .pageFault cause => .exit (.raise (.pageFault la acc cause))
  | .unmodelled => .exit (.stuck .memory)

def translatePhysical (a : PAddr) (kind : AccessKind) : Prog PAddr := do
  match ← request (.translatePhysical a kind) with
  | .ok b => pure b
  | .pageFault cause => .exit (.raise (.pageFault 0#64 ⟨kind, .implicit, .b64⟩ cause))
  | .unmodelled => .exit (.stuck .memory)

def locateInPage (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
  pure (List.range' (← translate la acc) size)

/-- An access in one page. The bytes after its first cache line may be translated on their own. -/
def locateLines (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
  let first := lineBytes - la.toNat % lineBytes
  if size ≤ᵇ first then locateInPage la size acc
  else if ← shows .linesTranslatedApart then do
    let head ← locateInPage la first acc
    pure (head ++ (← locateInPage (la + Bits.ofNat 64 first) (size - first) acc))
  else locateInPage la size acc

/-- An access may translate its pages twice and use the second result. The first may have set
flags. -/
def retried (pages : Prog (List Loc)) : Prog (List Loc) := do
  let first ← pages
  if ← shows .pagesTranslatedTwice then pages else pure first

/-- Translate each page of an access, lowest first, except under `laterFaultFirst`, or under
`accessesReorder` for implicit and shadow-stack accesses. -/
def locate (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
  let first := min size (pageBytes - la.toNat % pageBytes)
  if first == size then locateLines la size acc else do
    let starts := (List.range ((size - first - 1) / pageBytes + 1)).map (first + pageBytes * ·)
    let later := fun k => locateInPage (la + Bits.ofNat 64 k) (min pageBytes (size - k)) acc
    let system := acc.privilege == .implicit || acc.isShadow
    let d := if system then Choice.accessesReorder else .laterFaultFirst
    pure (← retried (parAll d (locateInPage la first acc :: starts.map later))).flatten

/-! ## Tearing -/

def within (block start size : Nat) : Bool := start % block + size ≤ᵇ block

/-- Whether `start` is a multiple of `size`, which divides 64. -/
def aligned (start size : Nat) : Bool := start % 64 % size == 0

/-- The choice under which an access tears, if any. -/
def tearing (cpu : CpuModel) (atomicity : Atomicity) (start size : Nat) : Option Choice :=
  let aligned16 := size == 16 && within 16 start size && cpu.has .avx
  match atomicity with
  | .ordinary =>
    if within 8 start size then none
    else if size ≤ᵇ 8 && within lineBytes start size then some .tearInLine
    else if aligned16 then some .tearAligned16 else some .tearUnpromised
  | .move => if aligned16 then some .tearAligned16 else some .tearUnpromised
  | .alignedMove => if aligned16 then none else some .tearUnpromised
  | .nonTemporal => if within 8 start size then none else some .tearUnpromised
  | .direct => if aligned start size then none else some .tearUnpromised
  | .lane | .bytewise => if size ≤ᵇ 1 then none else some .tearUnpromised

def tears (cpu : CpuModel) (atomicity : Atomicity) (start size : Nat) : Prog Bool :=
  match tearing cpu atomicity start size with
  | none => pure false
  | some d => shows d

def lineOffset (start : Nat) : Nat := start % lineBytes

/-- Cut at addresses that are multiples of 8, or under `d` everywhere. -/
def words (d : Choice) (skew : Nat) : Prog (Nat → Bool) := do
  let bytes ← shows d
  pure fun k => bytes || (skew + k) % 8 == 0

/-- The finest cuts of an access that begins `skew` bytes into a line. An operand may be accessed
in halves. -/
def fineGrain (atomicity : Atomicity) (skew size : Nat) : Prog (Nat → Bool) :=
  match atomicity with
  | .bytewise => pure fun _ => true
  | .direct => do
    let last ← anyUpTo (size - 2)
    pure fun k => k == last + 1
  | .lane => words .tearIntoBytes skew
  | _ => do
    let wordMove := atomicity.isMove && skew % 8 == 0
    let starts ← words (if wordMove then .tearInsideWord else .tearIntoBytes) skew
    pure fun k => starts k || 2 * k == size

/-- The bytes that start a piece of a torn access. -/
def grain (atomicity : Atomicity) (isStore : Bool) (skew size : Nat) : Prog (Nat → Bool) := do
  let fine ← if atomicity.isSingle then shows .tearInsideLine else pure true
  if fine then fineGrain atomicity skew size else do
    let middle ← showsIf .storeTearsMidLine isStore
    pure fun k => (skew + k) % (if middle then lineBytes / 2 else lineBytes) == 0

/-- The order of the pieces of a torn access. -/
def arrange {α : Type} (atomicity : Atomicity) (isStore : Bool) (ps : List α) : Prog (List α) :=
  if atomicity.isSingle then shuffle (if isStore then .storesReorder else .loadsReorder) ps
  else permute ps

/-- Put `x`, numbered `k`, in a group of its own or in the first of the groups after it. -/
def join {α : Type} (alone : Bool) (k : Nat) (x : α) : List (Nat × List α) → List (Nat × List α)
  | [] => [(k, [x])]
  | next :: rest => if alone then (k, [x]) :: next :: rest else (k, x :: next.2) :: rest

/-- Elements numbered from `k`, in groups that end before each number that `starts` one. Each
group comes with the number of its first element. -/
def groups {α : Type} (starts : Nat → Bool) (k : Nat) : List α → List (Nat × List α)
  | [] => []
  | x :: rest => join (starts (k + 1)) k x (groups starts (k + 1) rest)

def cut (starts : Nat → Bool) (p : Piece) : List Piece :=
  (groups (fun k => starts (k - p.offset)) p.offset p.loc).map fun g => ⟨g.1, g.2⟩

def split (cpu : CpuModel) (atomicity : Atomicity) (isStore : Bool) (p : Piece) :
    Prog (List Piece) := do
  let start := p.loc.headD 0
  if ← tears cpu atomicity start p.loc.length then do
    arrange atomicity isStore (cut (← grain atomicity isStore (lineOffset start) p.loc.length) p)
  else pure [p]

/-- The pieces of several accesses, mixed under `d`. -/
def unordered (cpu : CpuModel) (atomicity : Atomicity) (isStore : Bool) (d : Choice)
    (ps : List Piece) : Prog (List Piece) := do
  shuffle d (← mapM (split cpu atomicity isStore) ps).flatten

/-! ## Loads and stores -/

def loadPiece (n : Nat) (p : Piece) : Prog (Bits n) := do
  pure (Bits.zext n (← request (.load p.loc)) <<< (8 * p.offset))

def loadPieces (n : Nat) (ps : List Piece) : Prog (Bits n) := do
  pure ((← mapM (loadPiece n) ps).foldl (· ||| ·) 0#n)

def storePiece (kind : StoreKind) (v : Bits n) (p : Piece) : Prog Unit :=
  request (.store kind (p.loc.place (v >>> (8 * p.offset))))

/-- The pieces of a store, once or twice. `n` is the width of the value given, even if fewer bytes
are written. -/
def mayRepeat {α : Type} (n : Nat) (ps : List α) : Prog (List α) := do
  let twice ← showsIf .wideStoresRepeat (64 <ᵇ n && 1 <ᵇ ps.length)
  pure (if twice then ps ++ ps else ps)

def storePieces (kind : StoreKind) (v : Bits n) (ps : List Piece) : Prog Unit := do
  forM (storePiece kind v) (← mayRepeat n ps)

def load (cpu : CpuModel) (atomicity : Atomicity) (n : Nat) (loc : Loc) : Prog (Bits n) := do
  loadPieces n (← split cpu atomicity (isStore := false) ⟨0, loc⟩)

def store (cpu : CpuModel) (atomicity : Atomicity) (kind : StoreKind) (loc : Loc) (v : Bits n) :
    Prog Unit := do
  storePieces kind v (← split cpu atomicity (isStore := true) ⟨0, loc⟩)

/-- Never torn. Returns the old value. -/
def rmw (who : RmwKind) (loc : Loc) (f : Bits n → Bits n) : Prog (Bits n) := do
  pure (Bits.zext n (← request (.rmw who loc fun old => Bits.zext _ (f (Bits.zext n old)))))

def locateGroup (acc : Access) (la : Bits 64) (g : Nat × List Nat) : Prog Piece := do
  pure ⟨g.1, ← locate (la + Bits.ofNat 64 g.1) g.2.length acc⟩

/-- The pieces of an access. All bytes are translated before any is accessed. Under `d` a torn
access wider than 8 bytes may translate each just before its piece, again or, under
`laterFaultFirst`, for the first time. -/
def linearPieces (cpu : CpuModel) (atomicity : Atomicity) (isStore : Bool) (d : Choice)
    (acc : Access) (la : Bits 64) (size : Nat) : Prog (List (Prog Piece)) := do
  let whole : Prog Piece := do return ⟨0, ← locate la size acc⟩
  if ← tears cpu atomicity la.toNat size then do
    let late ← showsIf d (8 <ᵇ size)
    let each ← grain atomicity isStore (lineOffset la.toNat) size
    if late then do
      let _ ← if ← shows .laterFaultFirst then pure [] else locate la size acc
      arrange atomicity isStore ((groups each 0 (List.range size)).map (locateGroup acc la))
    else do arrange atomicity isStore ((cut each (← whole)).map .ret)
  else pure [whole]

def loadLinear (cpu : CpuModel) (atomicity : Atomicity) (acc : Access) (la : Bits 64) (n : Nat) :
    Prog (Bits n) := do
  let ps ← linearPieces cpu atomicity (isStore := false) .tornLoadTranslatesLate acc la (n / 8)
  pure ((← mapM (fun p => do loadPiece n (← p)) ps).foldl (· ||| ·) 0#n)

def storeLinear (cpu : CpuModel) (atomicity : Atomicity) (kind : StoreKind) (acc : Access)
    (la : Bits 64) (v : Bits n) : Prog Unit := do
  let late := if atomicity.isMove then Choice.tornMoveTranslatesLate else .partialStoreOnFault
  let ps ← linearPieces cpu atomicity (isStore := true) late acc la (n / 8)
  forM (fun p => do storePiece kind v (← p)) (← mayRepeat n ps)

/-! ## Moves -/

def sourcePieces (cpu : CpuModel) (atomicity : Atomicity) : MoveSource n → Prog (List Piece)
  | .value _ => pure []
  | .memory loc => split cpu atomicity (isStore := false) ⟨0, loc⟩

def known : MoveSource n → Bits n
  | .value v => v
  | .memory _ => 0#n

def parts (cpu : CpuModel) (atomicity : Atomicity) (m : DataMove n) (number : Nat) :
    Prog (List MovePart) := do
  let loads ← sourcePieces cpu atomicity m.src
  let stores ← split cpu atomicity (isStore := true) ⟨0, m.dst⟩
  pure (loads.map (⟨number, false, ·⟩) ++ stores.map (⟨number, true, ·⟩))

def passes (order : MoveOrder) (later earlier : MovePart) : Bool :=
  let conflict := (later.isStore || earlier.isStore) && overlap later.piece.loc earlier.piece.loc
  let free := if later.isStore then order == .free else order != .inOrder
  later.move != earlier.move && free && !conflict

/-- The accesses of the moves in some order. Conflicting accesses keep their order. -/
def schedule (cpu : CpuModel) (atomicity : Atomicity) (order : MoveOrder) (ms : List (DataMove n)) :
    Prog (List MovePart) := do
  reorder (passes order) (← mapM (fun x => parts cpu atomicity x.1 x.2) ms.zipIdx).flatten

/-- `values` holds what each move has loaded so far. -/
def perform (kind : StoreKind) (values : List (Bits n)) : List MovePart → Prog Unit
  | [] => pure ()
  | ⟨move, true, piece⟩ :: rest => do
    storePiece kind (values.getD move 0#n) piece
    perform kind values rest
  | ⟨move, false, piece⟩ :: rest => do
    let v ← loadPiece n piece
    perform kind (values.set move (values.getD move 0#n ||| v)) rest

def transfer (cpu : CpuModel) (atomicity : Atomicity) (kind : StoreKind) (order : MoveOrder)
    (ms : List (DataMove n)) : Prog Unit := do
  perform kind (ms.map (known ·.src)) (← schedule cpu atomicity order ms)

end Physical
end X86
