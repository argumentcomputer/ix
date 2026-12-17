import IxCC.Recheck.Cert

/-!
# Streamed Binary Certificates (`E9 09`)

Compact, deterministic, linear-time binary encoding for `IxCC` back-half
certificates compatible with per-function `Recheck.Split` checking.

## Wire Format (`Ix 1.0`, `TagN(4)` `E9 09`)

Header (20 bytes):
- `[0..2)`   : magic `0xE9 0x09` (`TagN(4)` binary certificate tag)
- `[2..4)`   : `IxVersion` `0x01 0x00`
- `[4..12)`  : `payloadLen : UInt64` (little-endian body byte length)
- `[12..20)` : `payloadHash : UInt64` (little-endian FNV-1a 64-bit checksum of body)

Body (`payloadLen` bytes):
- `targetClass : UInt8` (`0x00` = `"native"`, `0x01` = `"verify-only"`)
- `ctVerified : Bool` (`0x00` / `0x01`)
- `allowRbp : Bool` (`0x00` / `0x01`)
- `functions` : `UInt64` count followed by length-prefixed `FuncCertRecord`s,
  each framed by an exact `UInt64` record byte length for linear O(N) streaming
- `order` : `CompactNat`-prefixed layout order (`List (List Nat)`)

Decoding is fail-closed on bad magic, unsupported version, truncated header or
payload, trailing bytes, checksum mismatch, per-function length mismatch,
non-canonical integer encoding, invalid tag bytes, or excessive slot counts.
-/

set_option autoImplicit false

namespace IxCC.Recheck.BinaryCert

open IxCC.Lir (VReg)

/-! ## Format constants -/

/-- `Ix 1.0` `TagN(4)` binary certificate magic prefix (`E9 09`). -/
def magicTag4 : ByteArray := ByteArray.mk #[0xE9, 0x09]

/-- Wire version bytes (`IxVersion = [0x01, 0x00]`). -/
def ixVersion : ByteArray := ByteArray.mk #[0x01, 0x00]

/-- Fixed binary header length: 2 magic + 2 version + 8 length + 8 checksum. -/
def headerSize : Nat := 20

/-- Exclusive upper bound for 64-bit unsigned wire integers. -/
def u64Limit : Nat := 2 ^ 64

/-- Maximum permitted stack-slot count in an allocation certificate. -/
def maxAllocSlots : Nat := 4096

/-- Maximum permitted stack frame size and byte offset in a frame layout (1 MiB). -/
def maxFrameSize : Nat := 1048576

/-- FNV-1a 64-bit offset basis. -/
def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325

/-- FNV-1a 64-bit prime. -/
def fnvPrime : UInt64 := 0x100000001b3

/-! ## Certificate types -/

/-- Target execution class recorded in a binary certificate. -/
inductive TargetClass where
  | native
  | verifyOnly
  deriving DecidableEq, Repr, Inhabited

def TargetClass.toString : TargetClass → String
  | .native => "native"
  | .verifyOnly => "verify-only"

def TargetClass.toUInt8 : TargetClass → UInt8
  | .native => 0x00
  | .verifyOnly => 0x01

def TargetClass.ofUInt8? : UInt8 → Option TargetClass
  | 0x00 => some .native
  | 0x01 => some .verifyOnly
  | _ => none

/-- One function's streamed back-half certificate record (`Recheck.Split` compatible). -/
structure FuncCertRecord where
  funId : Nat
  alloc : Option Xv.Alloc.Output
  frame : Option Xv.Stacking.FrameLayout
  allowRbp : Bool
  ctVerified : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Streamed binary certificate payload. -/
structure BinaryCert where
  targetClass : TargetClass := .native
  ctVerified : Bool := false
  allowRbp : Bool := false
  functions : List FuncCertRecord := []
  order : X86.Layout.Order := []
  deriving DecidableEq, Repr, Inhabited

private def zipFuncRecords (idx : Nat) (allowRbp ctVerified : Bool) :
    List Xv.Alloc.Output → List Xv.Stacking.FrameLayout → List FuncCertRecord
  | [], [] => []
  | a :: as, [] =>
    { funId := idx, alloc := some a, frame := none, allowRbp, ctVerified } ::
      zipFuncRecords (idx + 1) allowRbp ctVerified as []
  | [], f :: fs =>
    { funId := idx, alloc := none, frame := some f, allowRbp, ctVerified } ::
      zipFuncRecords (idx + 1) allowRbp ctVerified [] fs
  | a :: as, f :: fs =>
    { funId := idx, alloc := some a, frame := some f, allowRbp, ctVerified } ::
      zipFuncRecords (idx + 1) allowRbp ctVerified as fs

/-- Project the back-half slices of a `Recheck.Cert` into a `BinaryCert`. -/
def BinaryCert.ofCert (c : Recheck.Cert) (targetClass : TargetClass := .native)
    (ctVerified : Bool := false) : BinaryCert :=
  { targetClass
    ctVerified
    allowRbp := c.allowRbp
    functions := zipFuncRecords 0 c.allowRbp ctVerified c.alloc c.frames
    order := c.order }

/-- Verify contiguous `funId` numbering (`0, 1, ..., n - 1`) and consistency of per-record
`allowRbp` and `ctVerified` flags with the certificate header (`allowRbp` must match; when the
header claims `ctVerified = true`, every function record must also carry `ctVerified = true`). -/
def funcRecordsConsistentAux (idx : Nat) (allowRbp ctVerified : Bool) :
    List FuncCertRecord → Bool
  | [] => true
  | r :: rest =>
      r.funId == idx &&
      r.allowRbp == allowRbp &&
      (!ctVerified || r.ctVerified) &&
      funcRecordsConsistentAux (idx + 1) allowRbp ctVerified rest

def funcRecordsConsistent (allowRbp ctVerified : Bool) (recs : List FuncCertRecord) : Bool :=
  funcRecordsConsistentAux 0 allowRbp ctVerified recs

def extractBackHalfAux :
    List FuncCertRecord → Except String (List Xv.Alloc.Output × List Xv.Stacking.FrameLayout)
  | [] => .ok ([], [])
  | r :: rest => do
      let (as, fs) ← extractBackHalfAux rest
      match r.alloc, r.frame with
      | some a, some f => .ok (a :: as, f :: fs)
      | none, none =>
          .error s!"binary cert: function #{r.funId} missing both alloc and frame certificates"
      | some _, none =>
          .error s!"binary cert: function #{r.funId} has alloc certificate without frame layout"
      | none, some _ =>
          .error s!"binary cert: function #{r.funId} has frame layout without alloc certificate"

/-- Populate the back-half fields of a `Recheck.Cert` from a `BinaryCert`, failing closed on
inconsistent record metadata or any function record with mismatched `alloc`/`frame` presence. -/
def BinaryCert.toCertBackHalf (bc : BinaryCert) (base : Recheck.Cert := {}) :
    Except String Recheck.Cert := do
  if !funcRecordsConsistent bc.allowRbp bc.ctVerified bc.functions then
    .error "binary cert: inconsistent function record metadata"
  else
    let (alloc, frames) ← extractBackHalfAux bc.functions
    .ok { base with alloc, frames, order := bc.order, allowRbp := bc.allowRbp }

/-! ## Low-level byte & integer primitives -/

/-- Little-endian `k`-byte encoding of `n`. -/
def natToLEBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: natToLEBytes k (n / 256)

/-- Little-endian decoding of a byte list into `Nat`. -/
def leBytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNat bs

/-- Concatenate two byte arrays via `Array.append`. -/
def appendBytes (a b : ByteArray) : ByteArray :=
  ByteArray.mk (a.data ++ b.data)

/-- Append `k` little-endian bytes of `n` to `buf`. -/
def putNatLE : Nat → ByteArray → Nat → ByteArray
  | 0, buf, _ => buf
  | k + 1, buf, n => putNatLE k (buf.push (UInt8.ofNat (n % 256))) (n / 256)

/-- Append a single byte. -/
def putU8 (buf : ByteArray) (b : UInt8) : ByteArray := buf.push b

/-- Append an exact 8-byte little-endian `UInt64`. -/
def putU64LE (buf : ByteArray) (v : UInt64) : ByteArray := putNatLE 8 buf v.toNat

/-- Read one byte at `pos`. -/
def getU8 (bytes : ByteArray) (pos : Nat) : Except String (UInt8 × Nat) :=
  if h : pos < bytes.size then
    .ok (bytes.data[pos], pos + 1)
  else
    .error "binary cert: unexpected end of input"

/-- Read `k` little-endian bytes starting at `pos` into `Nat`. -/
def getNatLE : Nat → ByteArray → Nat → Except String (Nat × Nat)
  | 0, _, pos => .ok (0, pos)
  | k + 1, bytes, pos => do
    let (b, pos1) ← getU8 bytes pos
    let (hi, pos2) ← getNatLE k bytes pos1
    .ok (b.toNat + 256 * hi, pos2)

/-- Read an exact 8-byte little-endian `UInt64`. -/
def getU64LE (bytes : ByteArray) (pos : Nat) : Except String (UInt64 × Nat) := do
  let (n, pos') ← getNatLE 8 bytes pos
  .ok (UInt64.ofNat n, pos')

/-- Canonical CompactSize encoding:
- `n < 253`: 1 byte
- `253 ≤ n < 2^16`: `0xFD` + 2 LE bytes
- `2^16 ≤ n < 2^32`: `0xFE` + 4 LE bytes
- `2^32 ≤ n < 2^64`: `0xFF` + 8 LE bytes -/
def specCompactNat (n : Nat) : List UInt8 :=
  if n < 253 then
    [UInt8.ofNat n]
  else if n < 2 ^ 16 then
    0xFD :: natToLEBytes 2 n
  else if n < 2 ^ 32 then
    0xFE :: natToLEBytes 4 n
  else
    0xFF :: natToLEBytes 8 n

def putCompactNat (buf : ByteArray) (n : Nat) : ByteArray :=
  if n < 253 then
    buf.push (UInt8.ofNat n)
  else if n < 2 ^ 16 then
    putNatLE 2 (buf.push 0xFD) n
  else if n < 2 ^ 32 then
    putNatLE 4 (buf.push 0xFE) n
  else
    putNatLE 8 (buf.push 0xFF) n

def getCompactNat (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (tag, pos1) ← getU8 bytes pos
  if tag.toNat < 253 then
    .ok (tag.toNat, pos1)
  else if tag == 0xFD then
    let (n, pos2) ← getNatLE 2 bytes pos1
    if n < 253 then .error "binary cert: non-canonical 16-bit compact nat"
    else .ok (n, pos2)
  else if tag == 0xFE then
    let (n, pos2) ← getNatLE 4 bytes pos1
    if n < 2 ^ 16 then .error "binary cert: non-canonical 32-bit compact nat"
    else .ok (n, pos2)
  else
    let (n, pos2) ← getNatLE 8 bytes pos1
    if n < 2 ^ 32 then .error "binary cert: non-canonical 64-bit compact nat"
    else .ok (n, pos2)

def specBool (b : Bool) : List UInt8 := [if b then 0x01 else 0x00]

def putBool (buf : ByteArray) (b : Bool) : ByteArray :=
  buf.push (if b then 0x01 else 0x00)

def getBool (bytes : ByteArray) (pos : Nat) : Except String (Bool × Nat) := do
  let (b, pos') ← getU8 bytes pos
  if b == 0x00 then .ok (false, pos')
  else if b == 0x01 then .ok (true, pos')
  else .error "binary cert: invalid boolean tag"

def specTargetClass (tc : TargetClass) : List UInt8 := [tc.toUInt8]

def putTargetClass (buf : ByteArray) (tc : TargetClass) : ByteArray :=
  buf.push tc.toUInt8

def getTargetClass (bytes : ByteArray) (pos : Nat) : Except String (TargetClass × Nat) := do
  let (b, pos') ← getU8 bytes pos
  match TargetClass.ofUInt8? b with
  | some tc => .ok (tc, pos')
  | none => .error "binary cert: invalid target class tag"

/-! ## Generic combinators (List, Option, Pair) -/

def specListBody {α : Type} (specElem : α → List UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => specElem x ++ specListBody specElem xs

def putListBody {α : Type} (putElem : ByteArray → α → ByteArray)
    (buf : ByteArray) : List α → ByteArray
  | [] => buf
  | x :: xs => putListBody putElem (putElem buf x) xs

def getListAux {α : Type} (getElem : ByteArray → Nat → Except String (α × Nat))
    (bytes : ByteArray) : Nat → Nat → List α → Except String (List α × Nat)
  | 0, pos, acc => .ok (acc.reverse, pos)
  | n + 1, pos, acc => do
    let (x, pos') ← getElem bytes pos
    getListAux getElem bytes n pos' (x :: acc)

/-- List prefixed by a `CompactNat` length; every element must occupy ≥ 1 byte. -/
def specListCompact {α : Type} (specElem : α → List UInt8) (xs : List α) : List UInt8 :=
  specCompactNat xs.length ++ specListBody specElem xs

def putListCompact {α : Type} (putElem : ByteArray → α → ByteArray)
    (buf : ByteArray) (xs : List α) : ByteArray :=
  putListBody putElem (putCompactNat buf xs.length) xs

def getListCompact {α : Type} (getElem : ByteArray → Nat → Except String (α × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (List α × Nat) := do
  let (count, pos1) ← getCompactNat bytes pos
  if count > bytes.size - pos1 then
    .error "binary cert: list count exceeds remaining bytes"
  else
    getListAux getElem bytes count pos1 []

/-- List prefixed by an exact 8-byte `UInt64` count; every element must occupy ≥ 1 byte. -/
def specListU64 {α : Type} (specElem : α → List UInt8) (xs : List α) : List UInt8 :=
  natToLEBytes 8 xs.length ++ specListBody specElem xs

def putListU64 {α : Type} (putElem : ByteArray → α → ByteArray)
    (buf : ByteArray) (xs : List α) : ByteArray :=
  putListBody putElem (putNatLE 8 buf xs.length) xs

def getListU64 {α : Type} (getElem : ByteArray → Nat → Except String (α × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (List α × Nat) := do
  let (count, pos1) ← getU64LE bytes pos
  if count.toNat > bytes.size - pos1 then
    .error "binary cert: u64 list count exceeds remaining bytes"
  else
    getListAux getElem bytes count.toNat pos1 []

def specOption {α : Type} (specElem : α → List UInt8) : Option α → List UInt8
  | none => [0x00]
  | some x => 0x01 :: specElem x

def putOption {α : Type} (putElem : ByteArray → α → ByteArray)
    (buf : ByteArray) : Option α → ByteArray
  | none => buf.push 0x00
  | some x => putElem (buf.push 0x01) x

def getOption {α : Type} (getElem : ByteArray → Nat → Except String (α × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (Option α × Nat) := do
  let (tag, pos1) ← getU8 bytes pos
  if tag == 0x00 then .ok (none, pos1)
  else if tag == 0x01 then
    let (x, pos2) ← getElem bytes pos1
    .ok (some x, pos2)
  else .error "binary cert: invalid option tag"

def specPair {α β : Type} (specA : α → List UInt8) (specB : β → List UInt8)
    (p : α × β) : List UInt8 :=
  specA p.1 ++ specB p.2

def putPair {α β : Type} (putA : ByteArray → α → ByteArray) (putB : ByteArray → β → ByteArray)
    (buf : ByteArray) (p : α × β) : ByteArray :=
  putB (putA buf p.1) p.2

def getPair {α β : Type} (getA : ByteArray → Nat → Except String (α × Nat))
    (getB : ByteArray → Nat → Except String (β × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String ((α × β) × Nat) := do
  let (a, pos1) ← getA bytes pos
  let (b, pos2) ← getB bytes pos1
  .ok ((a, b), pos2)

/-! ## Backend certificate codecs (`GPR`, `Loc`, `Alloc`, `FrameLayout`) -/

def gprToUInt8 : X86.GPR → UInt8
  | .rax => 0x00 | .rcx => 0x01 | .rdx => 0x02 | .rbx => 0x03
  | .rsp => 0x04 | .rbp => 0x05 | .rsi => 0x06 | .rdi => 0x07
  | .r8  => 0x08 | .r9  => 0x09 | .r10 => 0x0A | .r11 => 0x0B
  | .r12 => 0x0C | .r13 => 0x0D | .r14 => 0x0E | .r15 => 0x0F

def uInt8ToGpr? : UInt8 → Option X86.GPR
  | 0x00 => some .rax | 0x01 => some .rcx | 0x02 => some .rdx | 0x03 => some .rbx
  | 0x04 => some .rsp | 0x05 => some .rbp | 0x06 => some .rsi | 0x07 => some .rdi
  | 0x08 => some .r8  | 0x09 => some .r9  | 0x0A => some .r10 | 0x0B => some .r11
  | 0x0C => some .r12 | 0x0D => some .r13 | 0x0E => some .r14 | 0x0F => some .r15
  | _ => none

def specGpr (r : X86.GPR) : List UInt8 := [gprToUInt8 r]

def putGpr (buf : ByteArray) (r : X86.GPR) : ByteArray := buf.push (gprToUInt8 r)

def getGpr (bytes : ByteArray) (pos : Nat) : Except String (X86.GPR × Nat) := do
  let (b, pos') ← getU8 bytes pos
  match uInt8ToGpr? b with
  | some r => .ok (r, pos')
  | none => .error "binary cert: invalid GPR code"

/-- Compact location encoding: registers occupy 1 byte (`0x00..0x0F`);
stack/argument cells occupy tag (`0x10`/`0x11`/`0x12`) + `CompactNat`. -/
def specLoc : Xv.Loc → List UInt8
  | .reg r => [gprToUInt8 r]
  | .slot i => 0x10 :: specCompactNat i
  | .inArg i => 0x11 :: specCompactNat i
  | .outArg i => 0x12 :: specCompactNat i

def putLoc (buf : ByteArray) : Xv.Loc → ByteArray
  | .reg r => buf.push (gprToUInt8 r)
  | .slot i => putCompactNat (buf.push 0x10) i
  | .inArg i => putCompactNat (buf.push 0x11) i
  | .outArg i => putCompactNat (buf.push 0x12) i

def getLoc (bytes : ByteArray) (pos : Nat) : Except String (Xv.Loc × Nat) := do
  let (tag, pos1) ← getU8 bytes pos
  match uInt8ToGpr? tag with
  | some r => .ok (.reg r, pos1)
  | none =>
    if tag == 0x10 then
      let (i, pos2) ← getCompactNat bytes pos1
      if i ≥ maxAllocSlots then .error "binary cert: slot index exceeds limit"
      else .ok (.slot i, pos2)
    else if tag == 0x11 then
      let (i, pos2) ← getCompactNat bytes pos1
      if i ≥ maxAllocSlots then .error "binary cert: inArg index exceeds limit"
      else .ok (.inArg i, pos2)
    else if tag == 0x12 then
      let (i, pos2) ← getCompactNat bytes pos1
      if i ≥ maxAllocSlots then .error "binary cert: outArg index exceeds limit"
      else .ok (.outArg i, pos2)
    else
      .error "binary cert: invalid location tag"

def specEdit : Xv.Alloc.Edit → List UInt8
  | .move dst src => specLoc dst ++ specLoc src

def putEdit (buf : ByteArray) : Xv.Alloc.Edit → ByteArray
  | .move dst src => putLoc (putLoc buf dst) src

def getEdit (bytes : ByteArray) (pos : Nat) : Except String (Xv.Alloc.Edit × Nat) := do
  let (dst, pos1) ← getLoc bytes pos
  let (src, pos2) ← getLoc bytes pos1
  .ok (.move dst src, pos2)

def specBlockOut (b : Xv.Alloc.BlockOut) : List UInt8 :=
  specListCompact (specListCompact specLoc) b.locs ++
  specListCompact specLoc b.termLocs ++
  specListCompact (specPair specCompactNat specEdit) b.edits ++
  specListCompact (specPair specLoc (specListCompact specCompactNat)) b.cert

def putBlockOut (buf : ByteArray) (b : Xv.Alloc.BlockOut) : ByteArray :=
  let buf := putListCompact (putListCompact putLoc) buf b.locs
  let buf := putListCompact putLoc buf b.termLocs
  let buf := putListCompact (putPair putCompactNat putEdit) buf b.edits
  putListCompact (putPair putLoc (putListCompact putCompactNat)) buf b.cert

def getBlockOut (bytes : ByteArray) (pos : Nat) : Except String (Xv.Alloc.BlockOut × Nat) := do
  let (locs, pos1) ← getListCompact (getListCompact getLoc) bytes pos
  let (termLocs, pos2) ← getListCompact getLoc bytes pos1
  let (edits, pos3) ← getListCompact (getPair getCompactNat getEdit) bytes pos2
  let (cert, pos4) ← getListCompact (getPair getLoc (getListCompact getCompactNat)) bytes pos3
  .ok ({ locs, termLocs, edits, cert }, pos4)

def specAllocOutput (o : Xv.Alloc.Output) : List UInt8 :=
  specCompactNat o.numSlots ++ specListCompact specBlockOut o.blocks

def putAllocOutput (buf : ByteArray) (o : Xv.Alloc.Output) : ByteArray :=
  putListCompact putBlockOut (putCompactNat buf o.numSlots) o.blocks

def getAllocOutput (bytes : ByteArray) (pos : Nat) : Except String (Xv.Alloc.Output × Nat) := do
  let (numSlots, pos1) ← getCompactNat bytes pos
  if numSlots > maxAllocSlots then
    .error "binary cert: alloc numSlots exceeds limit"
  else
    let (blocks, pos2) ← getListCompact getBlockOut bytes pos1
    .ok ({ blocks, numSlots }, pos2)

def specFrameLayout (fl : Xv.Stacking.FrameLayout) : List UInt8 :=
  specCompactNat fl.size ++
  specListCompact specCompactNat fl.slotOff ++
  specListCompact (specPair specGpr specCompactNat) fl.saveOff ++
  specCompactNat fl.outArgs

def putFrameLayout (buf : ByteArray) (fl : Xv.Stacking.FrameLayout) : ByteArray :=
  let buf := putCompactNat buf fl.size
  let buf := putListCompact putCompactNat buf fl.slotOff
  let buf := putListCompact (putPair putGpr putCompactNat) buf fl.saveOff
  putCompactNat buf fl.outArgs

def getFrameLayout (bytes : ByteArray) (pos : Nat) : Except String (Xv.Stacking.FrameLayout × Nat) := do
  let (size, pos1) ← getCompactNat bytes pos
  if size > maxFrameSize then
    .error "binary cert: frame size exceeds limit"
  else
    let (slotOff, pos2) ← getListCompact getCompactNat bytes pos1
    if slotOff.length > maxAllocSlots then
      .error "binary cert: frame slotOff count exceeds limit"
    else if slotOff.any (· > maxFrameSize) then
      .error "binary cert: frame slot offset exceeds limit"
    else
      let (saveOff, pos3) ← getListCompact (getPair getGpr getCompactNat) bytes pos2
      if saveOff.any (fun p => p.2 > maxFrameSize) then
        .error "binary cert: frame save offset exceeds limit"
      else
        let (outArgs, pos4) ← getCompactNat bytes pos3
        if outArgs > maxAllocSlots then
          .error "binary cert: frame outArgs exceeds limit"
        else
          .ok ({ size, slotOff, saveOff, outArgs }, pos4)

/-! ## Per-function length-prefixed records & full binary certificate stream -/

def specFuncRecordBody (r : FuncCertRecord) : List UInt8 :=
  specCompactNat r.funId ++
  specBool r.allowRbp ++
  specBool r.ctVerified ++
  specOption specAllocOutput r.alloc ++
  specOption specFrameLayout r.frame

def putFuncRecordBody (buf : ByteArray) (r : FuncCertRecord) : ByteArray :=
  let buf := putCompactNat buf r.funId
  let buf := putBool buf r.allowRbp
  let buf := putBool buf r.ctVerified
  let buf := putOption putAllocOutput buf r.alloc
  putOption putFrameLayout buf r.frame

def getFuncRecordBody (bytes : ByteArray) (pos : Nat) : Except String (FuncCertRecord × Nat) := do
  let (funId, pos1) ← getCompactNat bytes pos
  let (allowRbp, pos2) ← getBool bytes pos1
  let (ctVerified, pos3) ← getBool bytes pos2
  let (alloc, pos4) ← getOption getAllocOutput bytes pos3
  let (frame, pos5) ← getOption getFrameLayout bytes pos4
  .ok ({ funId, alloc, frame, allowRbp, ctVerified }, pos5)

/-- Framed per-function record: exact 8-byte `UInt64` body byte length + body. -/
def specFuncRecord (r : FuncCertRecord) : List UInt8 :=
  let body := specFuncRecordBody r
  natToLEBytes 8 body.length ++ body

def putFuncRecord (buf : ByteArray) (r : FuncCertRecord) : ByteArray :=
  let recBuf := putFuncRecordBody ByteArray.empty r
  appendBytes (putNatLE 8 buf recBuf.size) recBuf

def getFuncRecord (bytes : ByteArray) (pos : Nat) : Except String (FuncCertRecord × Nat) := do
  let (recLen, pos1) ← getU64LE bytes pos
  if pos1 + recLen.toNat > bytes.size then
    .error "binary cert: truncated function record"
  else
    let slice := bytes.extract pos1 (pos1 + recLen.toNat)
    let (r, pos2) ← getFuncRecordBody slice 0
    if pos2 != recLen.toNat then
      .error "binary cert: function record length mismatch"
    else
      .ok (r, pos1 + recLen.toNat)

def specBody (bc : BinaryCert) : List UInt8 :=
  specTargetClass bc.targetClass ++
  specBool bc.ctVerified ++
  specBool bc.allowRbp ++
  specListU64 specFuncRecord bc.functions ++
  specListCompact (specListCompact specCompactNat) bc.order

def putBody (buf : ByteArray) (bc : BinaryCert) : ByteArray :=
  let buf := putTargetClass buf bc.targetClass
  let buf := putBool buf bc.ctVerified
  let buf := putBool buf bc.allowRbp
  let buf := putListU64 putFuncRecord buf bc.functions
  putListCompact (putListCompact putCompactNat) buf bc.order

def getBody (bytes : ByteArray) (pos : Nat) : Except String (BinaryCert × Nat) := do
  let (targetClass, pos1) ← getTargetClass bytes pos
  let (ctVerified, pos2) ← getBool bytes pos1
  let (allowRbp, pos3) ← getBool bytes pos2
  let (functions, pos4) ← getListU64 getFuncRecord bytes pos3
  let (order, pos5) ← getListCompact (getListCompact getCompactNat) bytes pos4
  .ok ({ targetClass, ctVerified, allowRbp, functions, order }, pos5)

/-! ## Deterministic FNV-1a 64-bit payload integrity checksum -/

def fnv1aStep (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnvPrime

def fnv1aRangeGo (bytes : ByteArray) (idx : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let b := if h : idx < bytes.size then bytes.data[idx] else 0
    fnv1aRangeGo bytes (idx + 1) n (fnv1aStep acc b)

def fnv1aRange (bytes : ByteArray) (start len : Nat) : UInt64 :=
  fnv1aRangeGo bytes start len fnvOffsetBasis

def fnv1aList (xs : List UInt8) : UInt64 :=
  xs.foldl fnv1aStep fnvOffsetBasis

/-! ## Top-level encode / decode -/

def specBinaryCert (bc : BinaryCert) : List UInt8 :=
  let body := specBody bc
  let hash := fnv1aList body
  [0xE9, 0x09, 0x01, 0x00] ++ natToLEBytes 8 body.length ++ natToLEBytes 8 hash.toNat ++ body

/-- Stream-encode a `BinaryCert` into an `E9 09` binary certificate byte array. -/
def encodeBinaryCert (bc : BinaryCert) : ByteArray :=
  let body := putBody ByteArray.empty bc
  let hash := fnv1aRange body 0 body.size
  let hdr := putU64LE (putNatLE 8 (appendBytes magicTag4 ixVersion) body.size) hash
  appendBytes hdr body

/-- Fail-closed linear-time decoder for `E9 09` binary certificates. -/
def decodeBinaryCert (bytes : ByteArray) : Except String BinaryCert := do
  if h0 : bytes.size < 2 then
    .error "binary cert: truncated header"
  else
    have h0' : 0 < bytes.size := by omega
    have h1' : 1 < bytes.size := by omega
    if bytes.data[0]'h0' != 0xE9 || bytes.data[1]'h1' != 0x09 then
      .error "binary cert: bad magic (expected E9 09)"
    else if h2 : bytes.size < 4 then
      .error "binary cert: truncated version"
    else
      have h2' : 2 < bytes.size := by omega
      have h3' : 3 < bytes.size := by omega
      if bytes.data[2]'h2' != 0x01 || bytes.data[3]'h3' != 0x00 then
        .error "binary cert: unsupported version (expected 01 00)"
      else if bytes.size < headerSize then
        .error "binary cert: truncated header"
      else
        let (payloadLen, pos1) ← getU64LE bytes 4
        let (expectedHash, pos2) ← getU64LE bytes pos1
        if bytes.size < headerSize + payloadLen.toNat then
          .error "binary cert: truncated payload"
        else if bytes.size > headerSize + payloadLen.toNat then
          .error "binary cert: trailing bytes after payload"
        else
          let actualHash := fnv1aRange bytes headerSize payloadLen.toNat
          if actualHash != expectedHash then
            .error "binary cert: payload checksum mismatch"
          else
            let (bc, endPos) ← getBody bytes pos2
            if endPos != headerSize + payloadLen.toNat then
              .error "binary cert: unconsumed bytes inside payload"
            else if !funcRecordsConsistent bc.allowRbp bc.ctVerified bc.functions then
              .error "binary cert: inconsistent function record metadata"
            else
              .ok bc

/-! ## Wire domain well-formedness -/

def Loc.wf : Xv.Loc → Prop
  | .reg _ => True
  | .slot i => i < maxAllocSlots
  | .inArg i => i < maxAllocSlots
  | .outArg i => i < maxAllocSlots

def Edit.wf : Xv.Alloc.Edit → Prop
  | .move dst src => Loc.wf dst ∧ Loc.wf src

def BlockOut.wf (b : Xv.Alloc.BlockOut) : Prop :=
  b.locs.length < u64Limit ∧
  (∀ ls ∈ b.locs, ls.length < u64Limit ∧ ∀ l ∈ ls, Loc.wf l) ∧
  b.termLocs.length < u64Limit ∧
  (∀ l ∈ b.termLocs, Loc.wf l) ∧
  b.edits.length < u64Limit ∧
  (∀ e ∈ b.edits, e.1 < u64Limit ∧ Edit.wf e.2) ∧
  b.cert.length < u64Limit ∧
  (∀ c ∈ b.cert, Loc.wf c.1 ∧ c.2.length < u64Limit ∧ ∀ v ∈ c.2, v < u64Limit)

def AllocOutput.wf (o : Xv.Alloc.Output) : Prop :=
  o.numSlots ≤ maxAllocSlots ∧
  o.blocks.length < u64Limit ∧
  (∀ b ∈ o.blocks, BlockOut.wf b)

def FrameLayout.wf (fl : Xv.Stacking.FrameLayout) : Prop :=
  fl.size ≤ maxFrameSize ∧
  fl.slotOff.length ≤ maxAllocSlots ∧
  (∀ o ∈ fl.slotOff, o ≤ maxFrameSize) ∧
  fl.saveOff.length < u64Limit ∧
  (∀ p ∈ fl.saveOff, p.2 ≤ maxFrameSize) ∧
  fl.outArgs ≤ maxAllocSlots

def FuncCertRecord.wf (r : FuncCertRecord) : Prop :=
  r.funId < u64Limit ∧
  (∀ o, r.alloc = some o → AllocOutput.wf o) ∧
  (∀ fl, r.frame = some fl → FrameLayout.wf fl) ∧
  (specFuncRecordBody r).length < u64Limit

/-- All wire integers, slot counts, frame bounds, record metadata consistency, and byte lengths
lie within the `UInt64`, `maxAllocSlots`, and `maxFrameSize` wire limits. -/
def BinaryCert.wf (bc : BinaryCert) : Prop :=
  bc.functions.length < u64Limit ∧
  (∀ r ∈ bc.functions, r.wf) ∧
  funcRecordsConsistent bc.allowRbp bc.ctVerified bc.functions = true ∧
  bc.order.length < u64Limit ∧
  (∀ g ∈ bc.order, g.length < u64Limit ∧ ∀ x ∈ g, x < u64Limit) ∧
  (specBody bc).length < u64Limit

end IxCC.Recheck.BinaryCert
