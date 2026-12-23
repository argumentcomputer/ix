import IxCC.Recheck.Cert
import IxCC.X86.Ct.Check
import IxCC.Crypto.B2M16
import IxCC.X86.Exe.Cert

/-!
# Streamed Binary Certificates (`E9 09`)

Compact, deterministic, linear-time binary encoding for `IxCC` back-half
certificates compatible with per-function `Recheck.Split` checking.

## Top-Level Wire Format (`Ix 1.0`, `TagN(4)` `E9 09`)

`UnifiedBinaryCertV1` is the sole top-level `E9 09 [0x00, 0x06]` wire format:
the legacy 20-byte FNV-1a top-level header (which overlapped `decodeUnifiedV1`
at `bytes[4] == 0x01`) is retired.

`BinaryCert` (`encodeRecheckBodyV1` / `decodeRecheckBodyV1`) encodes the
internal `PayloadKind.recheckCert` (`0x01`) `innerPayload`:
- `targetClass : UInt8` (`0x00` = `"native"`, `0x01` = `"verify-only"`)
- `ctVerified : Bool` (`0x00` / `0x01`)
- `allowRbp : Bool` (`0x00` / `0x01`)
- `functions` : `UInt64` count followed by length-prefixed `FuncCertRecord`s,
  each framed by an exact `UInt64` record byte length for linear O(N) streaming
- `order` : `CompactNat`-prefixed layout order (`List (List Nat)`)

Decoding is fail-closed on bad magic, unsupported version, truncated header or
payload, trailing bytes, `B2M16` digest mismatch, invalid `FpContract`,
per-function length mismatch, non-canonical integer encoding, invalid tag bytes,
or excessive slot counts.
-/

set_option autoImplicit false

namespace IxCC.Recheck.BinaryCert

open IxCC.Lir (VReg)

/-! ## Format constants -/

/-- `Ix 1.0` `TagN(4)` binary certificate magic prefix (`E9 09`). -/
def magicTag4 : ByteArray := ByteArray.mk #[0xE9, 0x09]

/-- Wire version bytes (`IxVersion = [0x00, 0x06]`). -/
def ixVersion : ByteArray := ByteArray.mk #[0x00, 0x06]

/-- Exclusive upper bound for 64-bit unsigned wire integers. -/
def u64Limit : Nat := 2 ^ 64

/-- Maximum permitted stack-slot count in an allocation certificate. -/
def maxAllocSlots : Nat := 4096

/-- Maximum permitted stack frame size and byte offset in a frame layout (1 MiB). -/
def maxFrameSize : Nat := 1048576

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

/-! ## Internal `PayloadKind.recheckCert` body encode / decode

The colliding top-level 20-byte FNV-1a `[0xE9, 0x09, 0x00, 0x06]` wrapper is
retired; `UnifiedBinaryCertV1` is the sole top-level `E9 09 [0x00, 0x06]` wire
format, carrying this body as `innerPayload` under `PayloadKind.recheckCert` (`0x01`). -/

/-- Serialize a `BinaryCert` record body for `PayloadKind.recheckCert`'s `innerPayload`. -/
def encodeRecheckBodyV1 (bc : BinaryCert) : ByteArray :=
  putBody ByteArray.empty bc

/-- Fail-closed linear-time decoder for `PayloadKind.recheckCert`'s inner `BinaryCert` body. -/
def decodeRecheckBodyV1 (bytes : ByteArray) : Except String BinaryCert := do
  let (bc, endPos) ← getBody bytes 0
  if endPos != bytes.size then
    .error "binary cert: unconsumed bytes inside recheck body"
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

/-! ## Constant-time invariant attestation hook (`X86.Ct.checkInvariants`) -/

/-- Attested x86-64 machine code and inductive constant-time invariant map for one
function recorded with `ctVerified = true` inside an `E9 09` binary certificate. -/
structure CtArtifact where
  funId : Nat
  text : ByteArray
  textBase : X86.Word
  entryOff : Nat
  policy : X86.Ct.CtPolicy
  invariants : X86.Ct.InvMap

/-- Validate a single `FuncCertRecord`'s constant-time claim against `arts`.
Records with `ctVerified = false` pass; records with `ctVerified = true` fail
closed unless a matching `CtArtifact` is supplied and accepted by
`X86.Ct.checkInvariants`. -/
def validateFuncCt (r : FuncCertRecord) (arts : List CtArtifact) : Except String Unit :=
  if !r.ctVerified then .ok ()
  else
    match arts.find? (fun a => a.funId == r.funId) with
    | none =>
      .error s!"binary cert: missing constant-time attestation for function #{r.funId}"
    | some art =>
      (X86.Ct.checkInvariantsE art.text art.textBase art.entryOff art.policy art.invariants).mapError
        fun e => s!"binary cert: function #{r.funId}: {e}"

private def validateFuncsCtAux (arts : List CtArtifact) : List FuncCertRecord → Except String Unit
  | [] => .ok ()
  | r :: rest => do
    validateFuncCt r arts
    validateFuncsCtAux arts rest

/-- Validate every constant-time claim in a decoded `BinaryCert` against `arts`:
requires consistent record metadata, at least one attested function when header
`ctVerified = true`, and `X86.Ct.checkInvariants = true` for every function
record with `ctVerified = true`. -/
def validateBinaryCertCt (bc : BinaryCert) (arts : List CtArtifact) : Except String Unit := do
  if !funcRecordsConsistent bc.allowRbp bc.ctVerified bc.functions then
    .error "binary cert: inconsistent function record metadata"
  if bc.ctVerified && bc.functions.isEmpty then
    .error "binary cert: ctVerified header set with no attested functions"
  validateFuncsCtAux arts bc.functions

/-- Decode a `PayloadKind.recheckCert` inner `BinaryCert` body and validate every
`ctVerified` function record against `X86.Ct.checkInvariants`. -/
def decodeRecheckBodyCheckedV1 (bytes : ByteArray) (arts : List CtArtifact) :
    Except String BinaryCert := do
  let bc ← decodeRecheckBodyV1 bytes
  validateBinaryCertCt bc arts
  .ok bc

/-- Soundness of `validateFuncCt`: any accepted `ctVerified = true` record has a
matching artifact verified by `X86.Ct.checkInvariants`. -/
theorem validateFuncCt_ok_implies_checkInvariants {r : FuncCertRecord} {arts : List CtArtifact}
    (hok : validateFuncCt r arts = .ok ()) (hct : r.ctVerified = true) :
    ∃ art ∈ arts, art.funId = r.funId ∧
      X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true := by
  unfold validateFuncCt at hok
  simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hf : arts.find? (fun a => a.funId == r.funId) with
  | none => simp [hf] at hok
  | some art =>
    simp only [hf, Except.mapError] at hok
    have hmem : art ∈ arts := List.mem_of_find?_eq_some hf
    have hid : art.funId = r.funId := by
      have hp := List.find?_some hf
      simpa [beq_iff_eq] using hp
    cases hc : X86.Ct.checkInvariantsE art.text art.textBase art.entryOff art.policy art.invariants with
    | error e => simp [hc] at hok
    | ok _ =>
      exact ⟨art, hmem, hid, (X86.Ct.checkInvariantsE_ok_iff _ _ _ _ _).mp hc⟩

private theorem validateFuncsCtAux_ok_forall {arts : List CtArtifact} :
    ∀ {recs : List FuncCertRecord},
      validateFuncsCtAux arts recs = .ok () →
      ∀ r ∈ recs, validateFuncCt r arts = .ok ()
  | [], _, _, hr => by cases hr
  | x :: rest, hok, r, hr => by
    unfold validateFuncsCtAux at hok
    simp only [bind, Except.bind] at hok
    cases hx : validateFuncCt x arts with
    | error e => simp [hx] at hok
    | ok _ =>
      simp only [hx] at hok
      rcases List.mem_cons.mp hr with rfl | hrest
      · exact hx
      · exact validateFuncsCtAux_ok_forall hok r hrest

/-- Soundness of `validateBinaryCertCt`: every `ctVerified = true` function record
is backed by an artifact satisfying `X86.Ct.checkInvariants`. -/
theorem validateBinaryCertCt_ok_implies_ct {bc : BinaryCert} {arts : List CtArtifact}
    (hok : validateBinaryCertCt bc arts = .ok ()) :
    ∀ r ∈ bc.functions, r.ctVerified = true →
      ∃ art ∈ arts, art.funId = r.funId ∧
        X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true := by
  unfold validateBinaryCertCt at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · intro r hr hct
      exact validateFuncCt_ok_implies_checkInvariants (validateFuncsCtAux_ok_forall hok r hr) hct

/-! ## Unified `Ix 0.6` `E9 09` `[0x00, 0x06]` `B2M16` Certificate & Argument Envelope

Replaces non-cryptographic 64-bit FNV-1a with a 64-byte `B2M16` (`BLAKE2b-512`)
body digest and adds an explicit 1-byte payload discriminator eliminating the
`E9 09` collision between `RecheckCert` and PQ argument trailers:
- `0x01`: `RecheckCert` (`PayloadKind.recheckCert`)
- `0x02`: `F9 00` Transparent PQ Argument (`PayloadKind.transparentPqArg`)
- `0x03`: `F9 02` ZK PQ Argument (`PayloadKind.zkPqArg`)

Header (exact 77 bytes):
- `[0..2)`   : magic `0xE9 0x09`
- `[2..4)`   : `IxVersion` `0x00 0x06`
- `[4]`      : `PayloadKind` byte (`0x01` | `0x02` | `0x03`)
- `[5..13)`  : `bodyLen : UInt64` (little-endian)
- `[13..77)` : `bodyDigest : AddressV1` (exact 64-byte `B2M16` of `body`)

Body (`bodyLen` bytes) binds the exact 6-tuple (including `fpContract`) plus
optional 64-byte `CommV1` (`0xE1`) private-source/witness commitment slot and
length-prefixed payload (fixed prefix before `privateComm?` and `innerPayload`
is 155 bytes):
- `coreB2m16Root`       (64 B: `B2M16_root(zeroShdr(elf_core))`)
- `publicPropertyClaim` (64 B: `B2M16` digest of public property claim)
- `isaFeatureMask`      (8 B LE: Mode `0x04` ISA feature mask)
- `ctVerified`          (1 B: `0x00` | `0x01`)
- `fpContract`          (1 B: `0x00` = `noHwFp`, `0x01` = `ieeeRne1f80Det`, `>= 0x02` rejected)
- `maxStackBytes`       (8 B LE)
- `seccompEnabled`      (1 B: `0x00` | `0x01`)
- `allowedSyscallMask`  (8 B LE)
- `privateComm?`        (`0x00`, or `0x01 0xE1` ++ 64 B `CommV1` digest)
- `innerPayload`        (`bodyLen` remaining: `u64_le len` ++ `len` bytes;
                         `F9 00` prefix enforced for `0x02`, `F9 02` for `0x03`).

This is the sole top-level `E9 09 [0x00, 0x06]` wire format; `BinaryCert`
(`encodeRecheckBodyV1` / `decodeRecheckBodyV1`) lives strictly inside
`PayloadKind.recheckCert`'s `innerPayload`. -/

/-- Unified `E9 09` `[0x00, 0x06]` header size:
2 magic + 2 version + 1 kind + 8 length + 64 `B2M16` digest = 77 bytes. -/
def unifiedHeaderSizeV1 : Nat := 77

/-- `CommV1` wire tag (`Ix.TagRegistry` `0xE1`). -/
def commV1TagByte : UInt8 := 0xE1

/-- Discriminator for `E9 09` `[0x00, 0x06]` unified trailer payloads. -/
inductive PayloadKind where
  | recheckCert
  | transparentPqArg
  | zkPqArg
  deriving BEq, DecidableEq, Repr, Inhabited

def PayloadKind.toUInt8 : PayloadKind → UInt8
  | .recheckCert      => 0x01
  | .transparentPqArg => 0x02
  | .zkPqArg          => 0x03

def PayloadKind.ofUInt8? : UInt8 → Option PayloadKind
  | 0x01 => some .recheckCert
  | 0x02 => some .transparentPqArg
  | 0x03 => some .zkPqArg
  | _    => none

theorem PayloadKind.ofUInt8?_toUInt8 (k : PayloadKind) :
    PayloadKind.ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

theorem PayloadKind.toUInt8_injective {a b : PayloadKind} (h : a.toUInt8 = b.toUInt8) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Floating-point determinism contract recorded in a `UnifiedPayloadV1` body.
Values `>= 0x02` are reserved and rejected fail-closed by `decodeUnifiedBodyV1`. -/
inductive FpContract where
  /-- No hardware floating-point instructions permitted (`0x00`). -/
  | noHwFp
  /-- Deterministic IEEE-754 round-to-nearest-even with `MXCSR = 0x1F80` (`0x01`). -/
  | ieeeRne1f80Det
  deriving BEq, DecidableEq, Repr, Inhabited

def FpContract.toUInt8 : FpContract → UInt8
  | .noHwFp         => 0x00
  | .ieeeRne1f80Det => 0x01

def FpContract.ofUInt8? : UInt8 → Option FpContract
  | 0x00 => some .noHwFp
  | 0x01 => some .ieeeRne1f80Det
  | _    => none

theorem FpContract.ofUInt8?_toUInt8 (fc : FpContract) :
    FpContract.ofUInt8? fc.toUInt8 = some fc := by
  cases fc <;> rfl

theorem FpContract.toUInt8_injective {a b : FpContract} (h : a.toUInt8 = b.toUInt8) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem FpContract.ofUInt8?_none_of_ge_two (b : UInt8) (h : b.toNat ≥ 2) :
    FpContract.ofUInt8? b = none := by
  unfold FpContract.ofUInt8?
  split
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

def specFpContract (fc : FpContract) : List UInt8 := [fc.toUInt8]

def putFpContract (buf : ByteArray) (fc : FpContract) : ByteArray :=
  buf.push fc.toUInt8

def getFpContract (bytes : ByteArray) (pos : Nat) : Except String (FpContract × Nat) := do
  let (b, pos') ← getU8 bytes pos
  match FpContract.ofUInt8? b with
  | some fc => .ok (fc, pos')
  | none => .error "binary cert v1: invalid FpContract tag (must be 0x00 or 0x01)"

/-- Runtime stack and seccomp syscall envelope bounds attested by a `v1.0` trailer. -/
structure StackSeccompBounds where
  maxStackBytes : UInt64 := 0
  seccompEnabled : Bool := false
  allowedSyscallMask : UInt64 := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact 6-tuple payload + optional `0xE1` `CommV1` private commitment + inner payload. -/
structure UnifiedPayloadV1 where
  /-- 64-byte `B2M16` root over `zeroShdr(elf_core)`. -/
  coreB2m16Root : Crypto.B2M16.AddressV1
  /-- 64-byte `B2M16` commitment over the public property claim (e.g. `CompileClaimV1.commitV1`). -/
  publicPropertyClaim : Crypto.B2M16.AddressV1
  /-- Mode `0x04` ISA feature mask required to execute `elf_core`. -/
  isaFeatureMask : UInt64 := 0
  /-- Constant-time / `DOIT` verification flag (`X86.Ct.checkInvariants`). -/
  ctVerified : Bool := false
  /-- Floating-point determinism contract (`0x00` = no HW FP, `0x01` = IEEE RNE `MXCSR=0x1F80`). -/
  fpContract : FpContract := .noHwFp
  /-- Runtime stack and seccomp bounds. -/
  bounds : StackSeccompBounds := {}
  /-- Optional 64-byte `CommV1` (`0xE1`) commitment digest to private source/witness. -/
  privateComm? : Option Crypto.B2M16.AddressV1 := none
  /-- Inner payload bytes (`RecheckCert`, `F9 00` transparent PQ arg, or `F9 02` ZK PQ arg). -/
  innerPayload : ByteArray := ByteArray.empty
  deriving BEq, DecidableEq, Inhabited

/-- Complete unified `Ix 0.6` `E9 09` `[0x00, 0x06]` executable trailer certificate. -/
structure UnifiedBinaryCertV1 where
  kind : PayloadKind
  payload : UnifiedPayloadV1
  deriving BEq, DecidableEq, Inhabited

/-- Check that `inner` carries the required `F9 00` / `F9 02` inner prefix for PQ argument kinds. -/
def checkInnerPrefixV1 (kind : PayloadKind) (inner : ByteArray) : Bool :=
  match kind with
  | .recheckCert => true
  | .transparentPqArg =>
    if h : 2 ≤ inner.size then
      have h0 : 0 < inner.data.size := by change 0 < inner.size; omega
      have h1 : 1 < inner.data.size := by change 1 < inner.size; omega
      inner.data[0]'h0 == 0xF9 && inner.data[1]'h1 == 0x00
    else false
  | .zkPqArg =>
    if h : 2 ≤ inner.size then
      have h0 : 0 < inner.data.size := by change 0 < inner.size; omega
      have h1 : 1 < inner.data.size := by change 1 < inner.size; omega
      inner.data[0]'h0 == 0xF9 && inner.data[1]'h1 == 0x02
    else false

/-- Well-formedness predicate for `UnifiedBinaryCertV1` wire round-trips. -/
def UnifiedBinaryCertV1.wf (c : UnifiedBinaryCertV1) : Prop :=
  c.payload.coreB2m16Root.hash.size = 64 ∧
  c.payload.publicPropertyClaim.hash.size = 64 ∧
  (∀ cm, c.payload.privateComm? = some cm → cm.hash.size = 64) ∧
  c.payload.innerPayload.size < u64Limit ∧
  checkInnerPrefixV1 c.kind c.payload.innerPayload = true

private def putAddressV1 (buf : ByteArray) (a : Crypto.B2M16.AddressV1) : ByteArray :=
  appendBytes buf a.hash

private def getAddressV1 (bytes : ByteArray) (pos : Nat) :
    Except String (Crypto.B2M16.AddressV1 × Nat) :=
  if pos + 64 ≤ bytes.size then
    .ok (⟨bytes.extract pos (pos + 64)⟩, pos + 64)
  else
    .error "binary cert v1: truncated 64-byte AddressV1"

private def putOptCommV1 (buf : ByteArray) : Option Crypto.B2M16.AddressV1 → ByteArray
  | none => buf.push 0x00
  | some a => appendBytes ((buf.push 0x01).push commV1TagByte) a.hash

private def getOptCommV1 (bytes : ByteArray) (pos : Nat) :
    Except String (Option Crypto.B2M16.AddressV1 × Nat) := do
  let (flag, pos1) ← getU8 bytes pos
  if flag == 0x00 then
    .ok (none, pos1)
  else if flag == 0x01 then
    let (tag, pos2) ← getU8 bytes pos1
    if tag != commV1TagByte then
      .error "binary cert v1: expected 0xE1 CommV1 tag"
    else
      let (a, pos3) ← getAddressV1 bytes pos2
      .ok (some a, pos3)
  else
    .error "binary cert v1: invalid optional CommV1 tag"

/-- Serialize the body of a `UnifiedBinaryCertV1`. -/
def encodeUnifiedBodyV1 (p : UnifiedPayloadV1) : ByteArray :=
  let buf := putAddressV1 ByteArray.empty p.coreB2m16Root
  let buf := putAddressV1 buf p.publicPropertyClaim
  let buf := putU64LE buf p.isaFeatureMask
  let buf := putBool buf p.ctVerified
  let buf := putFpContract buf p.fpContract
  let buf := putU64LE buf p.bounds.maxStackBytes
  let buf := putBool buf p.bounds.seccompEnabled
  let buf := putU64LE buf p.bounds.allowedSyscallMask
  let buf := putOptCommV1 buf p.privateComm?
  let buf := putNatLE 8 buf p.innerPayload.size
  appendBytes buf p.innerPayload

/-- Deserialize and validate the body of a `UnifiedBinaryCertV1`. -/
def decodeUnifiedBodyV1 (kind : PayloadKind) (body : ByteArray) :
    Except String UnifiedPayloadV1 := do
  let (coreB2m16Root, pos1) ← getAddressV1 body 0
  let (publicPropertyClaim, pos2) ← getAddressV1 body pos1
  let (isaFeatureMask, pos3) ← getU64LE body pos2
  let (ctVerified, pos4) ← getBool body pos3
  let (fpContract, pos5) ← getFpContract body pos4
  let (maxStackBytes, pos6) ← getU64LE body pos5
  let (seccompEnabled, pos7) ← getBool body pos6
  let (allowedSyscallMask, pos8) ← getU64LE body pos7
  let (privateComm?, pos9) ← getOptCommV1 body pos8
  let (innerLen, pos10) ← getU64LE body pos9
  if pos10 + innerLen.toNat > body.size then
    .error "binary cert v1: truncated inner payload"
  else if pos10 + innerLen.toNat < body.size then
    .error "binary cert v1: trailing bytes after inner payload"
  else
    let innerPayload := body.extract pos10 (pos10 + innerLen.toNat)
    if !checkInnerPrefixV1 kind innerPayload then
      .error "binary cert v1: inner payload prefix disagrees with E9 09 discriminator"
    else
      .ok {
        coreB2m16Root
        publicPropertyClaim
        isaFeatureMask
        ctVerified
        fpContract
        bounds := { maxStackBytes, seccompEnabled, allowedSyscallMask }
        privateComm?
        innerPayload
      }

/-- Encode a `UnifiedBinaryCertV1` with the 77-byte `E9 09 [0x00, 0x06] [kind] [len] [B2M16]` header. -/
def encodeUnifiedV1 (cert : UnifiedBinaryCertV1) : ByteArray :=
  let body := encodeUnifiedBodyV1 cert.payload
  let digest := Crypto.B2M16.AddressV1.b2m16Pure body
  let hdr0 := (appendBytes magicTag4 ixVersion).push cert.kind.toUInt8
  let hdr1 := putNatLE 8 hdr0 body.size
  let hdr := appendBytes hdr1 digest.hash
  appendBytes hdr body

/-- Fail-closed decoder for unified `Ix 0.6` `E9 09 [0x00, 0x06]` `B2M16` trailers. -/
def decodeUnifiedV1 (bytes : ByteArray) : Except String UnifiedBinaryCertV1 := do
  if h0 : bytes.size < 2 then
    .error "binary cert v1: truncated magic"
  else
    have h0' : 0 < bytes.size := by omega
    have h1' : 1 < bytes.size := by omega
    if bytes.data[0]'h0' != 0xE9 || bytes.data[1]'h1' != 0x09 then
      .error "binary cert v1: bad magic (expected E9 09)"
    else if h2 : bytes.size < 4 then
      .error "binary cert v1: truncated version"
    else
      have h2' : 2 < bytes.size := by omega
      have h3' : 3 < bytes.size := by omega
      if bytes.data[2]'h2' != 0x00 || bytes.data[3]'h3' != 0x06 then
        .error "binary cert v1: unsupported version (expected 00 06)"
      else if h4 : bytes.size < 5 then
        .error "binary cert v1: truncated discriminator"
      else
        have h4' : 4 < bytes.size := by omega
        match PayloadKind.ofUInt8? (bytes.data[4]'h4') with
        | none => .error "binary cert v1: invalid E9 09 payload discriminator"
        | some kind =>
          if bytes.size < unifiedHeaderSizeV1 then
            .error "binary cert v1: truncated 77-byte header"
          else
            let (bodyLen, _) ← getU64LE bytes 5
            let (expectedDigest, _) ← getAddressV1 bytes 13
            if bytes.size < unifiedHeaderSizeV1 + bodyLen.toNat then
              .error "binary cert v1: truncated body"
            else if bytes.size > unifiedHeaderSizeV1 + bodyLen.toNat then
              .error "binary cert v1: trailing bytes after body"
            else
              let body := bytes.extract unifiedHeaderSizeV1 (unifiedHeaderSizeV1 + bodyLen.toNat)
              let actualDigest := Crypto.B2M16.AddressV1.b2m16Pure body
              if actualDigest != expectedDigest then
                .error "binary cert v1: B2M16 body digest mismatch"
              else
                let payload ← decodeUnifiedBodyV1 kind body
                .ok { kind, payload }

/-- Decode a unified `E9 09 [0x00, 0x06]` `PayloadKind.recheckCert` (`0x01`) envelope,
decode and validate its inner `BinaryCert` body against `X86.Ct.checkInvariants`, and
reject any `ctVerified` mismatch between the outer envelope and inner body. -/
def decodeUnifiedRecheckCheckedV1 (bytes : ByteArray) (arts : List CtArtifact) :
    Except String (UnifiedBinaryCertV1 × BinaryCert) := do
  let u ← decodeUnifiedV1 bytes
  if u.kind != .recheckCert then
    .error "binary cert v1: expected E9 09 kind 0x01 (recheckCert)"
  else
    let bc ← decodeRecheckBodyCheckedV1 u.payload.innerPayload arts
    if u.payload.ctVerified != bc.ctVerified then
      .error "binary cert v1: envelope ctVerified disagrees with inner recheck body"
    else
      .ok (u, bc)

/-- Verify that `image[0..coreSz)` has zeroed ELF section-header pointer bytes,
hashes under `B2M16` to `expectedCoreRoot`, and carries a strict `0xCC` (`int3`)
RX page-tail sled over `[coreSz .. alignUp(coreSz, 4096))` (closing
`fs/binfmt_elf.c` RX page-tail code smuggling). -/
def checkCoreAndSledV1 (image : ByteArray) (coreSz : Nat)
    (expectedCoreRoot : Crypto.B2M16.AddressV1) : Except String Unit := do
  if coreSz < 64 || coreSz > image.size then
    throw "binary cert v1: invalid ELF core size"
  let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
    X86.Exe.Cert.certPageSize
  if pageEnd > image.size then
    throw "binary cert v1: image truncated before RX page boundary"
  let coreRaw := image.extract 0 coreSz
  let coreNorm := X86.Exe.Cert.zeroShdr coreRaw
  if Crypto.B2M16.AddressV1.b2m16Pure coreNorm != expectedCoreRoot then
    throw "binary cert v1: B2M16(zeroShdr(elf_core)) mismatch"
  if !X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte then
    throw "binary cert v1: non-0xCC byte in RX page-tail sled"
  pure ()

/-- Pure duplicate-free check on `funId` lists. -/
def hasNoDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDupNat xs

theorem hasNoDupNat_eq_true_iff : ∀ {xs : List Nat}, hasNoDupNat xs = true ↔ xs.Nodup
  | [] => by simp [hasNoDupNat]
  | x :: xs => by
    simp only [hasNoDupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.nodup_cons, hasNoDupNat_eq_true_iff]

/-- Check whether an ELF64 program header is a readable, executable, non-writable
(`PF_R | PF_X`, not `PF_W`) `PT_LOAD` segment bounded inside `coreSz`. -/
def isRxLoadSegment (coreSz : Nat) (ph : X86.Exe.Read.ProgramHeader) : Bool :=
  ph.kind == 1 &&
  (ph.flags &&& 1) != 0 &&
  (ph.flags &&& 4) != 0 &&
  (ph.flags &&& 2) == 0 &&
  ph.offset ≤ coreSz &&
  ph.fileSize ≤ coreSz - ph.offset &&
  ph.fileSize ≤ ph.memorySize

/-- Check whether `art`'s exact `text` bytes sit at virtual address `art.textBase`
inside an RX (non-writable) `PT_LOAD` segment of `image[0..coreSz)`. -/
def artMatchesRxSegment (image : ByteArray) (coreSz : Nat)
    (ph : X86.Exe.Read.ProgramHeader) (art : CtArtifact) : Bool :=
  isRxLoadSegment coreSz ph &&
  art.text.size > 0 &&
  art.entryOff < art.text.size &&
  ph.address ≤ art.textBase.toNat &&
  art.textBase.toNat - ph.address ≤ ph.fileSize &&
  art.text.size ≤ ph.fileSize - (art.textBase.toNat - ph.address) &&
  (let off := ph.offset + (art.textBase.toNat - ph.address)
   image.extract off (off + art.text.size) == art.text)

/-- Check that `art`'s `text` bytes and `entryOff` are bound to an RX `PT_LOAD` segment. -/
def artBoundToElfRx (image : ByteArray) (coreSz : Nat)
    (programs : List X86.Exe.Read.ProgramHeader) (art : CtArtifact) : Bool :=
  programs.any (fun ph => artMatchesRxSegment image coreSz ph art)

/-- Check exact duplicate-free `funId` coverage for `CtArtifact` attestations:
- `expectedFunIds? = none`: exact bijection with `0 .. arts.length - 1`.
- `expectedFunIds? = some expected`: duplicate-free exact set equality with `expected`. -/
def ctFunIdCoverageOk (arts : List CtArtifact) (expectedFunIds? : Option (List Nat)) : Bool :=
  let ids := arts.map (·.funId)
  hasNoDupNat ids &&
  match expectedFunIds? with
  | none => ids.all (fun id => decide (id < arts.length))
  | some expected =>
    hasNoDupNat expected &&
    expected.length == ids.length &&
    expected.all (fun id => ids.contains id)

private def verifyArtsRxAndCt (image : ByteArray) (coreSz : Nat)
    (programs : List X86.Exe.Read.ProgramHeader) : List CtArtifact → Except String Unit
  | [] => .ok ()
  | art :: rest => do
    if !artBoundToElfRx image coreSz programs art then
      throw s!"binary cert v1: function #{art.funId} text bytes not bound to ELF RX segment"
    let _ ← (X86.Ct.checkInvariantsE art.text art.textBase art.entryOff art.policy art.invariants).mapError
      fun e => s!"binary cert v1: function #{art.funId}: {e}"
    verifyArtsRxAndCt image coreSz programs rest

/-- Decode a unified `E9 09` `[0x00, 0x06]` trailer, verify `B2M16(zeroShdr(elf_core))`
and the strict `0xCC` RX page-tail sled, and when `ctVerified = true`, bind every
`CtArtifact`'s `funId` coverage (duplicate-free, contiguous or matching `expectedFunIds?`)
and exact `text` bytes directly against a non-writable RX `PT_LOAD` segment of
`image[0..coreSz)` before validating `X86.Ct.checkInvariants`. -/
def verifyUnifiedCertAgainstElfV1 (image : ByteArray) (coreSz : Nat)
    (certBytes : ByteArray) (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := none) :
    Except String UnifiedBinaryCertV1 := do
  let cert ← decodeUnifiedV1 certBytes
  checkCoreAndSledV1 image coreSz cert.payload.coreB2m16Root
  if cert.payload.ctVerified then
    if arts.isEmpty then
      throw "binary cert v1: ctVerified set with no CtArtifact attestations"
    if !ctFunIdCoverageOk arts expectedFunIds? then
      throw "binary cert v1: CtArtifact funId coverage mismatch or duplicate funId"
    let some elfView := X86.Exe.Read.parse (image.extract 0 coreSz)
      | throw "binary cert v1: unreadable ELF64 program headers for RX text binding"
    verifyArtsRxAndCt image coreSz elfView.programs arts
  pure cert

/-! ## Pure Proofs for Unified `E9 09` `[0x00, 0x06]` `B2M16` Trailers -/

private theorem unified_u8_ofNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat, UInt8.ofNat, Nat.mod_eq_of_lt h]

private theorem unified_u64_ofNat_lt {n : Nat} (h : n < u64Limit) :
    (UInt64.ofNat n).toNat = n := by
  have h' : n < 2 ^ 64 := by simpa [u64Limit] using h
  simp [UInt64.toNat, UInt64.ofNat, Nat.mod_eq_of_lt h']

private theorem unified_le_roundtrip (k : Nat) (n : Nat) (h : n < 256 ^ k) :
    leBytesToNat (natToLEBytes k n) = n := by
  induction k generalizing n with
  | zero => simp [natToLEBytes, leBytesToNat]; omega
  | succ k ih =>
    have hdiv : n / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using h
    simp only [natToLEBytes, leBytesToNat, unified_u8_ofNat_lt (Nat.mod_lt _ (by decide)), ih _ hdiv]
    omega

private theorem unified_natToLEBytes_len (k n : Nat) :
    (natToLEBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToLEBytes, ih]

private theorem unified_appendBytes_toList (a b : ByteArray) :
    (appendBytes a b).data.toList = a.data.toList ++ b.data.toList := by
  simp [appendBytes]

private theorem unified_putNatLE_toList (k : Nat) (buf : ByteArray) (n : Nat) :
    (putNatLE k buf n).data.toList = buf.data.toList ++ natToLEBytes k n := by
  induction k generalizing buf n with
  | zero => simp [putNatLE, natToLEBytes]
  | succ k ih => simp [putNatLE, natToLEBytes, ih, List.append_assoc]

private theorem unified_getElem_of_toList {bs : ByteArray} {xs ys : List UInt8}
    (h : bs.data.toList = xs ++ ys) {k : Nat} (hk : k < ys.length) :
    bs.data[xs.length + k]'(by
      have hs : bs.data.size = (xs ++ ys).length := by rw [← Array.length_toList, h]
      rw [hs, List.length_append]; omega) = ys[k]'hk := by
  have h1 : bs.data.toList[xs.length + k]'(by rw [h, List.length_append]; omega) =
      (xs ++ ys)[xs.length + k]'(by rw [List.length_append]; omega) := by
    congr 1
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
  simpa using h1

private theorem unified_extract_eq_of_toList {bs mid : ByteArray} {xs ys : List UInt8}
    (h : bs.data.toList = xs ++ mid.data.toList ++ ys) :
    bs.extract xs.length (xs.length + mid.size) = mid := by
  have hmidSz : mid.data.toList.length = mid.size := Array.length_toList
  have hbsz : bs.size = xs.length + mid.size + ys.length := by
    rw [ByteArray.size, ← Array.length_toList, h]
    rw [List.length_append, List.length_append, hmidSz]
  have hextSz : (bs.extract xs.length (xs.length + mid.size)).size = mid.size := by
    rw [ByteArray.size_extract]; omega
  apply ByteArray.ext
  apply Array.ext
  · change (bs.extract xs.length (xs.length + mid.size)).size = mid.size
    exact hextSz
  · intro i hi1 hi2
    have hi : i < mid.size := hi2
    have hL : (bs.extract xs.length (xs.length + mid.size)).data[i]'hi1 =
        bs.data[xs.length + i]'(by change xs.length + i < bs.size; omega) :=
      ByteArray.getElem_extract (by omega)
    rw [hL]
    have hsplit : bs.data.toList = xs ++ (mid.data.toList ++ ys) := by
      rw [h, List.append_assoc]
    have he := unified_getElem_of_toList hsplit (k := i) (by rw [List.length_append, hmidSz]; omega)
    rw [List.getElem_append_left (by rw [hmidSz]; exact hi)] at he
    exact he

private theorem unified_getU8_of_toList {bs : ByteArray} {xs ys : List UInt8} {b : UInt8}
    (h : bs.data.toList = xs ++ b :: ys) :
    getU8 bs xs.length = .ok (b, xs.length + 1) := by
  have hlt : xs.length < bs.size := by
    rw [ByteArray.size, ← Array.length_toList, h]; simp
  unfold getU8
  simp only [hlt, ↓reduceDIte]
  have he := unified_getElem_of_toList h (k := 0) (by simp)
  simpa using he

private theorem unified_getNatLE_of_toList {bs : ByteArray} {k n : Nat}
    {xs ys : List UInt8} (h : bs.data.toList = xs ++ natToLEBytes k n ++ ys) :
    getNatLE k bs xs.length = .ok (leBytesToNat (natToLEBytes k n), xs.length + k) := by
  induction k generalizing n xs with
  | zero => simp [getNatLE, natToLEBytes, leBytesToNat]
  | succ k ih =>
    have h1 : bs.data.toList = xs ++ UInt8.ofNat (n % 256) :: (natToLEBytes k (n / 256) ++ ys) := by
      simpa [natToLEBytes, List.append_assoc] using h
    have hu := unified_getU8_of_toList h1
    have h2 : bs.data.toList = (xs ++ [UInt8.ofNat (n % 256)]) ++ natToLEBytes k (n / 256) ++ ys := by
      simpa [natToLEBytes, List.append_assoc] using h
    have hr := ih h2
    simp only [List.length_append, List.length_singleton] at hr
    unfold getNatLE
    simp only [hu, bind, Except.bind, hr, natToLEBytes, leBytesToNat]
    congr 2; omega

private theorem unified_getU64LE_of_toList {bs : ByteArray} {v : UInt64}
    {xs ys : List UInt8} (h : bs.data.toList = xs ++ natToLEBytes 8 v.toNat ++ ys) :
    getU64LE bs xs.length = .ok (v, xs.length + 8) := by
  have hg := unified_getNatLE_of_toList h
  have hlt : v.toNat < 256 ^ 8 := by
    have hv := v.toNat_lt
    simpa using hv
  have hround := unified_le_roundtrip 8 v.toNat hlt
  unfold getU64LE
  simp [hg, hround, bind, Except.bind, UInt64.ofNat_toNat]

private theorem unified_getBool_of_toList {bs : ByteArray} {b : Bool}
    {xs ys : List UInt8} (h : bs.data.toList = xs ++ specBool b ++ ys) :
    getBool bs xs.length = .ok (b, xs.length + 1) := by
  cases b
  · have h1 : bs.data.toList = xs ++ 0x00 :: ys := by simpa [specBool] using h
    unfold getBool; simp [unified_getU8_of_toList h1, bind, Except.bind]
  · have h1 : bs.data.toList = xs ++ 0x01 :: ys := by simpa [specBool] using h
    unfold getBool; simp [unified_getU8_of_toList h1, bind, Except.bind]

private theorem unified_getFpContract_of_toList {bs : ByteArray} {fc : FpContract}
    {xs ys : List UInt8} (h : bs.data.toList = xs ++ specFpContract fc ++ ys) :
    getFpContract bs xs.length = .ok (fc, xs.length + 1) := by
  have h1 : bs.data.toList = xs ++ fc.toUInt8 :: ys := by simpa [specFpContract] using h
  unfold getFpContract
  simp [unified_getU8_of_toList h1, FpContract.ofUInt8?_toUInt8, bind, Except.bind]

private theorem unified_getAddressV1_of_toList {bs : ByteArray} {a : Crypto.B2M16.AddressV1}
    {xs ys : List UInt8} (hsz : a.hash.size = 64)
    (h : bs.data.toList = xs ++ a.hash.data.toList ++ ys) :
    getAddressV1 bs xs.length = .ok (a, xs.length + 64) := by
  have hle : xs.length + 64 ≤ bs.size := by
    rw [ByteArray.size, ← Array.length_toList, h]
    have : a.hash.data.toList.length = 64 := by rw [Array.length_toList]; exact hsz
    simp [List.length_append, this]
  unfold getAddressV1
  simp only [hle, ↓reduceIte]
  have hext := unified_extract_eq_of_toList h
  rw [hsz] at hext
  simp [hext]

private theorem unified_putOptCommV1_toList (buf : ByteArray) (oc : Option Crypto.B2M16.AddressV1) :
    (putOptCommV1 buf oc).data.toList =
      buf.data.toList ++
        match oc with
        | none => [0x00]
        | some a => 0x01 :: commV1TagByte :: a.hash.data.toList := by
  cases oc with
  | none => simp [putOptCommV1]
  | some a => simp [putOptCommV1, unified_appendBytes_toList, List.append_assoc]

private def specOptCommV1 : Option Crypto.B2M16.AddressV1 → List UInt8
  | none => [0x00]
  | some a => 0x01 :: commV1TagByte :: a.hash.data.toList

private theorem unified_getOptCommV1_of_toList {bs : ByteArray} {oc : Option Crypto.B2M16.AddressV1}
    {xs ys : List UInt8}
    (hsz : ∀ cm, oc = some cm → cm.hash.size = 64)
    (h : bs.data.toList = xs ++ specOptCommV1 oc ++ ys) :
    getOptCommV1 bs xs.length =
      .ok (oc, xs.length + (specOptCommV1 oc).length) := by
  cases oc with
  | none =>
    have h1 : bs.data.toList = xs ++ 0x00 :: ys := by simpa [specOptCommV1] using h
    unfold getOptCommV1
    simp [unified_getU8_of_toList h1, bind, Except.bind, specOptCommV1]
  | some a =>
    have h1 : bs.data.toList = xs ++ 0x01 :: (commV1TagByte :: a.hash.data.toList ++ ys) := by
      simpa [specOptCommV1, List.append_assoc] using h
    have h2 : bs.data.toList = (xs ++ [0x01]) ++ commV1TagByte :: (a.hash.data.toList ++ ys) := by
      simpa [specOptCommV1, List.append_assoc] using h
    have h3 : bs.data.toList = (xs ++ [0x01, commV1TagByte]) ++ a.hash.data.toList ++ ys := by
      simpa [specOptCommV1, List.append_assoc] using h
    have hu1 := unified_getU8_of_toList h1
    have hu2 := unified_getU8_of_toList h2
    simp only [List.length_append, List.length_singleton] at hu2
    have haSz : a.hash.size = 64 := hsz a rfl
    have ha := unified_getAddressV1_of_toList haSz h3
    simp only [List.length_append, List.length_cons, List.length_nil] at ha
    have haLen : (specOptCommV1 (some a)).length = 66 := by
      simp [specOptCommV1, Array.length_toList, haSz]
    unfold getOptCommV1
    simp only [hu1, bind, Except.bind, hu2, ha, beq_iff_eq, bne_iff_ne, haLen]
    simp

theorem decodeUnifiedBodyV1_encodeUnifiedBodyV1 (c : UnifiedBinaryCertV1) (hwf : c.wf) :
    decodeUnifiedBodyV1 c.kind (encodeUnifiedBodyV1 c.payload) = .ok c.payload := by
  rcases hwf with ⟨hcore, hprop, hcomm, hinnerLt, hpref⟩
  let p := c.payload
  let lCore := p.coreB2m16Root.hash.data.toList
  let lProp := p.publicPropertyClaim.hash.data.toList
  let lIsa := natToLEBytes 8 p.isaFeatureMask.toNat
  let lCt := specBool p.ctVerified
  let lFp := specFpContract p.fpContract
  let lMax := natToLEBytes 8 p.bounds.maxStackBytes.toNat
  let lSec := specBool p.bounds.seccompEnabled
  let lMask := natToLEBytes 8 p.bounds.allowedSyscallMask.toNat
  let lComm := specOptCommV1 p.privateComm?
  let lLen := natToLEBytes 8 p.innerPayload.size
  let lInner := p.innerPayload.data.toList
  have hbody : (encodeUnifiedBodyV1 p).data.toList =
      lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm ++ lLen ++ lInner := by
    simp only [encodeUnifiedBodyV1, putAddressV1, putU64LE, putBool, putFpContract,
      specBool, specFpContract,
      unified_putOptCommV1_toList, unified_appendBytes_toList, unified_putNatLE_toList,
      lCore, lProp, lIsa, lCt, lFp, lMax, lSec, lMask, lComm, specOptCommV1, lLen, lInner,
      List.append_assoc, ByteArray.data_push, Array.toList_push, List.singleton_append]
    cases p.ctVerified <;> cases p.fpContract <;> cases p.bounds.seccompEnabled <;> simp
  have h1 := unified_getAddressV1_of_toList (a := p.coreB2m16Root) (xs := [])
    (ys := lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm ++ lLen ++ lInner) hcore
    (by rw [hbody]; simp only [List.append_assoc, List.nil_append]; rfl)
  have h2 := unified_getAddressV1_of_toList (a := p.publicPropertyClaim) (xs := lCore)
    (ys := lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm ++ lLen ++ lInner) hprop
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h3 := unified_getU64LE_of_toList (v := p.isaFeatureMask) (xs := lCore ++ lProp)
    (ys := lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm ++ lLen ++ lInner)
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h4 := unified_getBool_of_toList (b := p.ctVerified) (xs := lCore ++ lProp ++ lIsa)
    (ys := lFp ++ lMax ++ lSec ++ lMask ++ lComm ++ lLen ++ lInner)
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h5 := unified_getFpContract_of_toList (fc := p.fpContract) (xs := lCore ++ lProp ++ lIsa ++ lCt)
    (ys := lMax ++ lSec ++ lMask ++ lComm ++ lLen ++ lInner)
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h6 := unified_getU64LE_of_toList (v := p.bounds.maxStackBytes) (xs := lCore ++ lProp ++ lIsa ++ lCt ++ lFp)
    (ys := lSec ++ lMask ++ lComm ++ lLen ++ lInner)
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h7 := unified_getBool_of_toList (b := p.bounds.seccompEnabled) (xs := lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax)
    (ys := lMask ++ lComm ++ lLen ++ lInner)
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h8 := unified_getU64LE_of_toList (v := p.bounds.allowedSyscallMask) (xs := lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec)
    (ys := lComm ++ lLen ++ lInner)
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h9 := unified_getOptCommV1_of_toList (oc := p.privateComm?) (xs := lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask)
    (ys := lLen ++ lInner) hcomm
    (by rw [hbody]; simp only [List.append_assoc]; rfl)
  have h10 := unified_getNatLE_of_toList (k := 8) (n := p.innerPayload.size) (xs := lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm)
    (ys := lInner)
    (by rw [hbody])
  have hlenCore : lCore.length = 64 := by rw [Array.length_toList]; exact hcore
  have hlenProp : lProp.length = 64 := by rw [Array.length_toList]; exact hprop
  have hlenIsa : lIsa.length = 8 := unified_natToLEBytes_len 8 _
  have hlenCt : lCt.length = 1 := by simp [lCt, specBool]
  have hlenFp : lFp.length = 1 := by simp [lFp, specFpContract]
  have hlenMax : lMax.length = 8 := unified_natToLEBytes_len 8 _
  have hlenSec : lSec.length = 1 := by simp [lSec, specBool]
  have hlenMask : lMask.length = 8 := unified_natToLEBytes_len 8 _
  have hlenLen : lLen.length = 8 := unified_natToLEBytes_len 8 _
  have hlenComm : lComm.length = match p.privateComm? with | none => 1 | some _ => 66 := by
    cases hc : p.privateComm? with
    | none => simp [lComm, specOptCommV1, hc]
    | some a =>
      have haSz : a.hash.data.toList.length = 64 := by rw [Array.length_toList]; exact hcomm a hc
      simp [lComm, specOptCommV1, hc, haSz]
  have hlenRound : leBytesToNat lLen = p.innerPayload.size :=
    unified_le_roundtrip 8 p.innerPayload.size (by simpa [u64Limit] using hinnerLt)
  have hu64Round : (UInt64.ofNat p.innerPayload.size).toNat = p.innerPayload.size :=
    unified_u64_ofNat_lt hinnerLt
  have hpos : (lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm).length =
      0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length := by
    simp only [List.length_append, hlenCore, hlenProp, hlenIsa, hlenCt, hlenFp, hlenMax, hlenSec, hlenMask]
  have hget10 : getU64LE (encodeUnifiedBodyV1 p)
      (0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length) =
      .ok (UInt64.ofNat p.innerPayload.size,
        (0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length) + 8) := by
    unfold getU64LE
    rw [← hpos, h10, hlenRound]
    simp [bind, Except.bind]
  have hpos10 : (lCore ++ lProp ++ lIsa ++ lCt ++ lFp ++ lMax ++ lSec ++ lMask ++ lComm ++ lLen).length =
      (0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length) + 8 := by
    rw [List.length_append, hpos, hlenLen]
  have hbodySz : (encodeUnifiedBodyV1 p).size =
      ((0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length) + 8) +
        p.innerPayload.size := by
    rw [ByteArray.size, ← Array.length_toList, hbody, List.length_append, hpos10]
    have : lInner.length = p.innerPayload.size := Array.length_toList
    rw [this]
  have hext : (encodeUnifiedBodyV1 p).extract
      ((0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length) + 8)
      (((0 + 64 + 64 + 8 + 1 + 1 + 8 + 1 + 8 + lComm.length) + 8) +
        p.innerPayload.size) = p.innerPayload := by
    rw [← hpos10]
    exact unified_extract_eq_of_toList (ys := []) (by simpa [List.append_assoc] using hbody)
  simp only [List.length_nil] at h1
  simp only [hlenCore] at h2
  simp only [List.length_append, hlenCore, hlenProp] at h3
  simp only [List.length_append, hlenCore, hlenProp, hlenIsa] at h4
  simp only [List.length_append, hlenCore, hlenProp, hlenIsa, hlenCt] at h5
  simp only [List.length_append, hlenCore, hlenProp, hlenIsa, hlenCt, hlenFp] at h6
  simp only [List.length_append, hlenCore, hlenProp, hlenIsa, hlenCt, hlenFp, hlenMax] at h7
  simp only [List.length_append, hlenCore, hlenProp, hlenIsa, hlenCt, hlenFp, hlenMax, hlenSec] at h8
  simp only [List.length_append, hlenCore, hlenProp, hlenIsa, hlenCt, hlenFp, hlenMax, hlenSec, hlenMask] at h9
  rw [Nat.zero_add] at hget10 hbodySz hext
  unfold decodeUnifiedBodyV1
  rw [h1]; dsimp only [bind, Except.bind]
  rw [h2]; dsimp only
  rw [h3]; dsimp only
  rw [h4]; dsimp only
  rw [h5]; dsimp only
  rw [h6]; dsimp only
  rw [h7]; dsimp only
  rw [h8]; dsimp only
  rw [h9]; dsimp only
  rw [hget10]; dsimp only
  rw [hu64Round, hbodySz, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), hext, hpref]
  rfl

/-- Fail-closed: `decodeUnifiedBodyV1` rejects any reserved/invalid `FpContract` byte (`>= 0x02`). -/
theorem decodeUnifiedBodyV1_bad_fpContract (kind : PayloadKind) (body : ByteArray)
    (core prop : Crypto.B2M16.AddressV1) (isa : UInt64) (ct : Bool)
    (pos1 pos2 pos3 pos4 pos5 : Nat) (b : UInt8)
    (h1 : getAddressV1 body 0 = .ok (core, pos1))
    (h2 : getAddressV1 body pos1 = .ok (prop, pos2))
    (h3 : getU64LE body pos2 = .ok (isa, pos3))
    (h4 : getBool body pos3 = .ok (ct, pos4))
    (h5 : getU8 body pos4 = .ok (b, pos5))
    (hb : b.toNat ≥ 2) :
    (decodeUnifiedBodyV1 kind body).isOk = false := by
  unfold decodeUnifiedBodyV1
  simp only [h1, h2, h3, h4, getFpContract, h5, FpContract.ofUInt8?_none_of_ge_two b hb,
    bind, Except.bind, Except.isOk, Except.toBool]

/-- **Lossless round-trip for unified `Ix 0.6` `E9 09` `[0x00, 0x06]` `B2M16` trailers.** -/
theorem decodeUnifiedV1_encodeUnifiedV1 (c : UnifiedBinaryCertV1) (hwf : c.wf)
    (hbodyLt : (encodeUnifiedBodyV1 c.payload).size < u64Limit) :
    decodeUnifiedV1 (encodeUnifiedV1 c) = .ok c := by
  let body := encodeUnifiedBodyV1 c.payload
  let digest := Crypto.B2M16.AddressV1.b2m16Pure body
  have hdSz : digest.hash.size = 64 := Crypto.B2M16.AddressV1.b2m16Pure_size body
  have hdListLen : digest.hash.data.toList.length = 64 := by rw [Array.length_toList]; exact hdSz
  have hEncList : (encodeUnifiedV1 c).data.toList =
      [0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8] ++
        natToLEBytes 8 body.size ++ digest.hash.data.toList ++ body.data.toList := by
    unfold encodeUnifiedV1
    change (appendBytes (appendBytes (putNatLE 8 ((appendBytes magicTag4 ixVersion).push c.kind.toUInt8) body.size)
        digest.hash) body).data.toList = _
    simp only [unified_appendBytes_toList, unified_putNatLE_toList, ByteArray.data_push,
      Array.toList_push, List.append_assoc]
    rfl
  have hEncSz : (encodeUnifiedV1 c).size = unifiedHeaderSizeV1 + body.size := by
    rw [ByteArray.size, ← Array.length_toList, hEncList]
    have hbSz : body.data.size = body.size := rfl
    simp only [unifiedHeaderSizeV1, List.length_append, List.length_cons, List.length_nil,
      unified_natToLEBytes_len, hdListLen, Array.length_toList, hbSz]
  have hlenEq : getU64LE (encodeUnifiedV1 c) 5 = .ok (UInt64.ofNat body.size, 13) := by
    have h1 := unified_getNatLE_of_toList (k := 8) (n := body.size)
      (xs := [0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8])
      (ys := digest.hash.data.toList ++ body.data.toList)
      (by rw [hEncList]; simp only [List.append_assoc])
    have hr := unified_le_roundtrip 8 body.size (by simpa only [u64Limit] using hbodyLt)
    unfold getU64LE
    rw [show (5 : Nat) = ([0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8] : List UInt8).length from rfl, h1]
    simp only [hr, bind, Except.bind, List.length_cons, List.length_nil]
  have hdigEq : getAddressV1 (encodeUnifiedV1 c) 13 = .ok (digest, 77) := by
    have h1 := unified_getAddressV1_of_toList (a := digest)
      (xs := [0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8] ++ natToLEBytes 8 body.size)
      (ys := body.data.toList) hdSz
      (by rw [hEncList])
    have hpx : ([0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8] ++ natToLEBytes 8 body.size).length = 13 := by
      simp only [List.length_append, List.length_cons, List.length_nil, unified_natToLEBytes_len]
    rw [hpx] at h1
    exact h1
  have hbodyExt : (encodeUnifiedV1 c).extract unifiedHeaderSizeV1 (unifiedHeaderSizeV1 + body.size) = body := by
    have hpre : ([0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8] ++
        natToLEBytes 8 body.size ++ digest.hash.data.toList).length = unifiedHeaderSizeV1 := by
      simp only [unifiedHeaderSizeV1, List.length_append, List.length_cons, List.length_nil,
        unified_natToLEBytes_len, hdListLen]
    rw [← hpre]
    exact unified_extract_eq_of_toList (ys := []) (by rw [hEncList]; simp only [List.append_nil])
  have hbd : ∀ k, k < 5 → k < (encodeUnifiedV1 c).data.size := by
    intro k hk; change k < (encodeUnifiedV1 c).size; rw [hEncSz]; unfold unifiedHeaderSizeV1; omega
  have h0' (k : Nat) (hk : k < 5) :=
    unified_getElem_of_toList (xs := [])
      (ys := [0xE9, 0x09, 0x00, 0x06, c.kind.toUInt8] ++ (natToLEBytes 8 body.size ++ digest.hash.data.toList ++ body.data.toList))
      (by rw [hEncList]; simp only [List.nil_append, List.append_assoc]) (k := k)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have h0 : (encodeUnifiedV1 c).data[0]'(hbd 0 (by omega)) = 0xE9 := by
    have := h0' 0 (by omega)
    rw [List.getElem_append_left (by simp)] at this
    simpa only [List.length_nil, Nat.zero_add, List.getElem_cons_zero] using this
  have h1 : (encodeUnifiedV1 c).data[1]'(hbd 1 (by omega)) = 0x09 := by
    have := h0' 1 (by omega)
    rw [List.getElem_append_left (by simp)] at this
    simpa only [List.length_nil, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] using this
  have h2 : (encodeUnifiedV1 c).data[2]'(hbd 2 (by omega)) = 0x00 := by
    have := h0' 2 (by omega)
    rw [List.getElem_append_left (by simp)] at this
    simpa only [List.length_nil, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] using this
  have h3 : (encodeUnifiedV1 c).data[3]'(hbd 3 (by omega)) = 0x06 := by
    have := h0' 3 (by omega)
    rw [List.getElem_append_left (by simp)] at this
    simpa only [List.length_nil, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] using this
  have h4 : (encodeUnifiedV1 c).data[4]'(hbd 4 (by omega)) = c.kind.toUInt8 := by
    have := h0' 4 (by omega)
    rw [List.getElem_append_left (by simp)] at this
    simpa only [List.length_nil, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] using this
  have hu64 : (UInt64.ofNat body.size).toNat = body.size := unified_u64_ofNat_lt hbodyLt
  have hnotLt2 : ¬ (encodeUnifiedV1 c).size < 2 := by rw [hEncSz]; unfold unifiedHeaderSizeV1; omega
  have hnotLt4 : ¬ (encodeUnifiedV1 c).size < 4 := by rw [hEncSz]; unfold unifiedHeaderSizeV1; omega
  have hnotLt5 : ¬ (encodeUnifiedV1 c).size < 5 := by rw [hEncSz]; unfold unifiedHeaderSizeV1; omega
  have hnotLt77 : ¬ (encodeUnifiedV1 c).size < unifiedHeaderSizeV1 := by rw [hEncSz]; omega
  have hdecBody := decodeUnifiedBodyV1_encodeUnifiedBodyV1 c hwf
  unfold decodeUnifiedV1
  rw [dite_eq_right hnotLt2]
  simp only [h0, h1, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_right hnotLt4]
  simp only [h2, h3, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_right hnotLt5, h4, PayloadKind.ofUInt8?_toUInt8]
  dsimp only
  rw [ite_eq_right hnotLt77]
  simp only [hlenEq, hdigEq, bind, Except.bind, hu64, hEncSz, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte,
    hbodyExt]
  change (if (digest != digest) = true then Except.error _ else do
    let payload ← decodeUnifiedBodyV1 c.kind body
    Except.ok { kind := c.kind, payload := payload }) = Except.ok c
  rw [ite_eq_right (by rw [bne_self_eq_false]; decide)]
  rw [show body = encodeUnifiedBodyV1 c.payload from rfl, hdecBody]
  rfl

/-- Injectivity of `encodeUnifiedV1` on well-formed certificates. -/
theorem encodeUnifiedV1_injective {c₁ c₂ : UnifiedBinaryCertV1}
    (hwf₁ : c₁.wf) (hwf₂ : c₂.wf)
    (hlt₁ : (encodeUnifiedBodyV1 c₁.payload).size < u64Limit)
    (hlt₂ : (encodeUnifiedBodyV1 c₂.payload).size < u64Limit)
    (heq : encodeUnifiedV1 c₁ = encodeUnifiedV1 c₂) :
    c₁ = c₂ := by
  have h := congrArg decodeUnifiedV1 heq
  rw [decodeUnifiedV1_encodeUnifiedV1 c₁ hwf₁ hlt₁,
      decodeUnifiedV1_encodeUnifiedV1 c₂ hwf₂ hlt₂] at h
  exact Except.ok.inj h

/-- Fail-closed: `decodeUnifiedV1` rejects any input shorter than 77 bytes. -/
theorem decodeUnifiedV1_truncated_header (bytes : ByteArray) (hsz : bytes.size < unifiedHeaderSizeV1) :
    (decodeUnifiedV1 bytes).isOk = false := by
  unfold decodeUnifiedV1
  by_cases h0 : bytes.size < 2
  · rw [dite_eq_left h0]; rfl
  · rw [dite_eq_right h0]
    by_cases hm : (bytes.data[0]'(by change 0 < bytes.size; omega) != 0xE9 ||
        bytes.data[1]'(by change 1 < bytes.size; omega) != 0x09) = true
    · rw [ite_eq_left hm]; rfl
    · rw [ite_eq_right hm]
      by_cases h2 : bytes.size < 4
      · rw [dite_eq_left h2]; rfl
      · rw [dite_eq_right h2]
        by_cases hv : (bytes.data[2]'(by change 2 < bytes.size; omega) != 0x00 ||
            bytes.data[3]'(by change 3 < bytes.size; omega) != 0x06) = true
        · rw [ite_eq_left hv]; rfl
        · rw [ite_eq_right hv]
          by_cases h4 : bytes.size < 5
          · rw [dite_eq_left h4]; rfl
          · rw [dite_eq_right h4]; dsimp only
            cases hk : PayloadKind.ofUInt8? (bytes.data[4]'(by change 4 < bytes.size; omega)) with
            | none => rfl
            | some _ => dsimp only; rw [ite_eq_left hsz]; rfl

/-- Fail-closed: `decodeUnifiedV1` rejects any unknown `E9 09` discriminator byte. -/
theorem decodeUnifiedV1_bad_kind (bytes : ByteArray) (hsz : 5 ≤ bytes.size)
    (hk : PayloadKind.ofUInt8? (bytes.data[4]'(by show 4 < bytes.size; omega)) = none) :
    (decodeUnifiedV1 bytes).isOk = false := by
  have hn0 : ¬ bytes.size < 2 := by omega
  have hn2 : ¬ bytes.size < 4 := by omega
  have hn4 : ¬ bytes.size < 5 := by omega
  unfold decodeUnifiedV1
  rw [dite_eq_right hn0]
  by_cases hm : (bytes.data[0]'(by change 0 < bytes.size; omega) != 0xE9 ||
      bytes.data[1]'(by change 1 < bytes.size; omega) != 0x09) = true
  · rw [ite_eq_left hm]; rfl
  · rw [ite_eq_right hm, dite_eq_right hn2]
    by_cases hv : (bytes.data[2]'(by change 2 < bytes.size; omega) != 0x00 ||
        bytes.data[3]'(by change 3 < bytes.size; omega) != 0x06) = true
    · rw [ite_eq_left hv]; rfl
    · rw [ite_eq_right hv, dite_eq_right hn4]; dsimp only; rw [hk]; rfl

/-- Fail-closed: any 1-bit tamper in the body or 64-byte `B2M16` digest is rejected. -/
theorem decodeUnifiedV1_digest_mismatch (bytes : ByteArray) (hsz : unifiedHeaderSizeV1 ≤ bytes.size)
    (hm0 : bytes.data[0]'(by show 0 < bytes.size; unfold unifiedHeaderSizeV1 at hsz; omega) = 0xE9)
    (hm1 : bytes.data[1]'(by show 1 < bytes.size; unfold unifiedHeaderSizeV1 at hsz; omega) = 0x09)
    (hv2 : bytes.data[2]'(by show 2 < bytes.size; unfold unifiedHeaderSizeV1 at hsz; omega) = 0x00)
    (hv3 : bytes.data[3]'(by show 3 < bytes.size; unfold unifiedHeaderSizeV1 at hsz; omega) = 0x06)
    (kind : PayloadKind)
    (hk : PayloadKind.ofUInt8? (bytes.data[4]'(by show 4 < bytes.size; unfold unifiedHeaderSizeV1 at hsz; omega)) = some kind)
    (bodyLen : UInt64) (expectedDigest : Crypto.B2M16.AddressV1)
    (hlen : getU64LE bytes 5 = .ok (bodyLen, 13))
    (hdig : getAddressV1 bytes 13 = .ok (expectedDigest, 77))
    (hexact : bytes.size = unifiedHeaderSizeV1 + bodyLen.toNat)
    (hmismatch : Crypto.B2M16.AddressV1.b2m16Pure
      (bytes.extract unifiedHeaderSizeV1 (unifiedHeaderSizeV1 + bodyLen.toNat)) ≠ expectedDigest) :
    (decodeUnifiedV1 bytes).isOk = false := by
  have hn2 : ¬ bytes.size < 2 := by unfold unifiedHeaderSizeV1 at hsz; omega
  have hn4 : ¬ bytes.size < 4 := by unfold unifiedHeaderSizeV1 at hsz; omega
  have hn5 : ¬ bytes.size < 5 := by unfold unifiedHeaderSizeV1 at hsz; omega
  have hn77 : ¬ bytes.size < unifiedHeaderSizeV1 := by omega
  unfold decodeUnifiedV1
  rw [dite_eq_right hn2]
  simp only [hm0, hm1, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_right hn4]
  simp only [hv2, hv3, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_right hn5, hk]
  dsimp only
  rw [ite_eq_right hn77]
  simp only [hlen, hdig, bind, Except.bind, hexact, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte]
  have hbne : (Crypto.B2M16.AddressV1.b2m16Pure
      (bytes.extract unifiedHeaderSizeV1 (unifiedHeaderSizeV1 + bodyLen.toNat)) != expectedDigest) = true := by
    rw [bne_iff_ne]; exact hmismatch
  rw [ite_eq_left hbne]; rfl

/-- Soundness of `checkCoreAndSledV1`: acceptance guarantees exact `B2M16` match over
`zeroShdr(image[0..coreSz))` and every byte in the RX page-tail sled equals `0xCC`. -/
theorem checkCoreAndSledV1_ok_implies_core_and_sled
    {image : ByteArray} {coreSz : Nat} {expectedCoreRoot : Crypto.B2M16.AddressV1}
    (hok : checkCoreAndSledV1 image coreSz expectedCoreRoot = .ok ()) :
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) = expectedCoreRoot ∧
      X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true := by
  unfold checkCoreAndSledV1 at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  dsimp only at hok ⊢
  by_cases hcore : coreSz < 64 ∨ coreSz > image.size
  · have hb : (decide (coreSz < 64) || decide (coreSz > image.size)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hcore
    rw [ite_eq_left hb] at hok; cases hok
  · have hb : (decide (coreSz < 64) || decide (coreSz > image.size)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hcore
    rw [ite_eq_right (by rw [hb]; decide)] at hok
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    by_cases hpage : pageEnd > image.size
    · rw [ite_eq_left hpage] at hok; cases hok
    · rw [ite_eq_right hpage] at hok
      by_cases hdig : Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) ≠ expectedCoreRoot
      · have hd : (Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) != expectedCoreRoot) = true := by
          rw [bne_iff_ne]; exact hdig
        rw [ite_eq_left hd] at hok; cases hok
      · have hdigEq : Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) = expectedCoreRoot :=
          Classical.not_not.mp hdig
        have hd : (Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) != expectedCoreRoot) = false := by
          rw [hdigEq]; exact bne_self_eq_false _
        rw [ite_eq_right (by rw [hd]; decide)] at hok
        by_cases hsled : X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true
        · rcases not_or.mp hcore with ⟨h1, h2⟩
          exact ⟨by omega, by omega, by omega, hdigEq, hsled⟩
        · have hs : (!X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte) = true := by
            cases hval : X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte with
            | false => rfl
            | true => exact absurd hval hsled
          rw [ite_eq_left hs] at hok; cases hok

private theorem verifyArtsRxAndCt_ok_forall (image : ByteArray) (coreSz : Nat)
    (programs : List X86.Exe.Read.ProgramHeader) :
    ∀ {arts : List CtArtifact},
      verifyArtsRxAndCt image coreSz programs arts = .ok () →
      ∀ art ∈ arts,
        artBoundToElfRx image coreSz programs art = true ∧
        X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true
  | [], _, _, hmem => by cases hmem
  | a :: rest, hok, art, hmem => by
    unfold verifyArtsRxAndCt at hok
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    by_cases hbound : artBoundToElfRx image coreSz programs a = true
    · simp only [hbound, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hc : X86.Ct.checkInvariantsE a.text a.textBase a.entryOff a.policy a.invariants with
      | error e => simp [hc, Except.mapError] at hok
      | ok _ =>
        simp only [hc, Except.mapError] at hok
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact ⟨hbound, (X86.Ct.checkInvariantsE_ok_iff _ _ _ _ _).mp hc⟩
        · exact verifyArtsRxAndCt_ok_forall image coreSz programs hok art hrest
    · have hb : (!artBoundToElfRx image coreSz programs a) = true := by
        cases hv : artBoundToElfRx image coreSz programs a with
        | false => rfl
        | true => exact absurd hv hbound
      simp only [hb, ↓reduceIte] at hok; cases hok

/-- Soundness of `verifyUnifiedCertAgainstElfV1`: acceptance guarantees a valid decoded
`UnifiedBinaryCertV1`, verified `B2M16(zeroShdr(elf_core))` + `0xCC` RX tail sled, and when
`ctVerified = true`, non-empty duplicate-free exact `funId` coverage with every artifact's
`text` bytes bound verbatim to a non-writable RX `PT_LOAD` segment of `image[0..coreSz)` and
passing `X86.Ct.checkInvariants`. -/
theorem verifyUnifiedCertAgainstElfV1_ok_implies_bound
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {cert : UnifiedBinaryCertV1}
    (hok : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert) :
    decodeUnifiedV1 certBytes = .ok cert ∧
    checkCoreAndSledV1 image coreSz cert.payload.coreB2m16Root = .ok () ∧
    (cert.payload.ctVerified = true →
      arts ≠ [] ∧
      ctFunIdCoverageOk arts expectedFunIds? = true ∧
      (arts.map (·.funId)).Nodup ∧
      ∃ elfView, X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView ∧
        ∀ art ∈ arts,
          artBoundToElfRx image coreSz elfView.programs art = true ∧
          X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true) := by
  unfold verifyUnifiedCertAgainstElfV1 at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  cases hdec : decodeUnifiedV1 certBytes with
  | error e => simp [hdec] at hok
  | ok c =>
    simp only [hdec] at hok
    cases hcs : checkCoreAndSledV1 image coreSz c.payload.coreB2m16Root with
    | error e => simp [hcs] at hok
    | ok _ =>
      simp only [hcs] at hok
      cases hct : c.payload.ctVerified with
      | false =>
        simp only [hct, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        exact ⟨rfl, hcs, fun h => by rw [hct] at h; cases h⟩
      | true =>
        simp only [hct, ↓reduceIte] at hok
        cases hemp : arts.isEmpty with
        | true => simp [hemp] at hok
        | false =>
          simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hok
          cases hcov : ctFunIdCoverageOk arts expectedFunIds? with
          | false => simp [hcov] at hok
          | true =>
            simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            cases helf : X86.Exe.Read.parse (image.extract 0 coreSz) with
            | none => simp [helf] at hok
            | some elfView =>
              simp only [helf] at hok
              cases hl : verifyArtsRxAndCt image coreSz elfView.programs arts with
              | error e => simp [hl] at hok
              | ok u =>
                cases u
                simp only [hl, Except.ok.injEq] at hok
                subst hok
                have hne : arts ≠ [] := by
                  intro hnil; subst hnil; cases hemp
                have hnodup : (arts.map (·.funId)).Nodup := by
                  unfold ctFunIdCoverageOk at hcov
                  simp only [Bool.and_eq_true] at hcov
                  exact hasNoDupNat_eq_true_iff.mp hcov.1
                exact ⟨rfl, hcs, fun _ =>
                  ⟨hne, rfl, hnodup, elfView, rfl,
                    verifyArtsRxAndCt_ok_forall image coreSz elfView.programs hl⟩⟩

end IxCC.Recheck.BinaryCert
