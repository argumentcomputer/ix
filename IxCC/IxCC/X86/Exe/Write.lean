import IxCC.X86.Exe.Code
import IxCC.X86.Exe.Layout
import IxCC.X86.ELFValidate
import IxCC.X86.ELFLink
import IxCC.X86.Exe.Read
import IxCC.X86.Exe.ShellCheck

/-!
# The standalone executable writer

`Exe.write` lays out one static ELF64 executable (`ET_EXEC`, x86-64, System V)
from an object `ixcc compile` wrote and the root it runs. No linker,
assembler or C compiler takes part: the object's `.text` is copied byte for
byte (it has no relocations; a relocation is refused), the shell is encoded
here, and its two calls into the object are direct `call rel32`s whose
displacements are computed from the object's own symbol table.

The file, in order (offsets from the start of the file, which is mapped at
`fileBase`):

| Part | Offset | Contents |
| --- | --- | --- |
| ELF header | 0 | entry point at the shell's first byte |
| program headers | 64 | four: the file (`PT_LOAD`, read and execute), the stack and region (`PT_LOAD` at `dataBase`, read and write, no file bytes, so zero-filled), the provenance note (`PT_NOTE`), and `PT_GNU_STACK` (no executable stack) |
| note | 288 | the object's `.note.ixcc` section, unchanged |
| object text | next multiple of 64 | the object's `.text`, unchanged |
| data | next multiple of 8 | the seccomp filter and the messages (`dataBytes`) |
| shell | next multiple of 16 | `shell`, encoded |

There are no section headers. The gaps are zero bytes.

**Frames.** The layout is written for any *frame*: the platform code an
executable embeds (its read-only data and its shell program), the exports
that code calls (one call site each, in order) and the zero-filled
read-and-write segments the loader maps for it (one program header each,
after the file's). The production executable is the frame `Input.frame`:
the shell of `Code.lean`, calling `cx_init` and then the root, over one
segment at `dataBase` holding the stack and the region. A test harness may
embed another frame (more exports, more segments); the writer and its check
(`checkFor`) treat every frame alike, and the production names (`plan`,
`assemble`, `checkWith`, `check`, `writeChecked`) are the production frame's
instances.
-/

namespace IxCC.X86.Exe

open IxCC.X86

/-- What the writer is given. -/
structure Input where
  /-- The ELF object, as `ixcc compile` wrote it. -/
  object : ByteArray
  /-- The root's export symbol (`cx_<root>`). -/
  root : String
  /-- The root's parameter count. -/
  arity : Nat
  result : ResultKind
  layout : Layout := {}
  deriving Inhabited

/-- The platform code an executable embeds, the exports it calls, and the
zero-filled memory the loader maps for it. -/
structure Frame where
  /-- The read-only data, placed at an absolute address. -/
  data : Nat → ByteArray
  /-- The shell, given the absolute address of its read-only data. -/
  code : Nat → Shell.Program
  /-- The exports the shell calls: one call site each, in the order of the
  call sites in the encoded shell. -/
  exports : List String
  /-- The zero-filled read-and-write segments, each as (address, size). -/
  segments : List (Nat × Nat)

/-- The production frame: the shell of `Code.lean` for `input`, calling
`cx_init` and then the root, over two zero-filled RW segments separated by an
unmapped guard page (`input.layout.segments`, `BE-4`). -/
def Input.frame (input : Input) : Frame where
  data := dataBytes input.arity
  code := fun data =>
    shell { arity := input.arity, result := input.result, root := input.root, layout := input.layout, data }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- Where each part of the file is. When the object carries a non-empty `.rodata`
section, `rodataSize > 0` and `rodataOffset` is 4 KiB-aligned (page-congruent with
`rodataBase`) between `.text` and the shell's `data`; otherwise `rodataSize = 0` and
`rodataOffset = textOffset + textSize`. -/
structure Placement where
  noteOffset : Nat
  noteSize : Nat
  textOffset : Nat
  textSize : Nat
  rodataOffset : Nat := 0
  rodataSize : Nat := 0
  dataOffset : Nat
  dataSize : Nat
  shellOffset : Nat
  shellSize : Nat
  deriving BEq, Repr, Inhabited

/-- Whether this placement carries a non-empty `.rodata` `PT_LOAD` (`PF_R`) segment. -/
def Placement.hasRodata (p : Placement) : Bool := decide (0 < p.rodataSize)

def Placement.fileSize (p : Placement) : Nat := p.shellOffset + p.shellSize

def alignUp (value alignment : Nat) : Nat := (value + alignment - 1) / alignment * alignment

/-- The number of program headers of a frame with `segments` zero-filled
segments and no `.rodata` `PT_LOAD`: the file, the segments, the note and `PT_GNU_STACK`. -/
def programCount (segments : Nat) : Nat := 3 + segments

/-- The number of program headers of a frame with `segments` zero-filled
segments and an optional read-only `.rodata` `PT_LOAD` segment. -/
def programCountWith (segments : Nat) (hasRodata : Bool) : Nat :=
  programCount segments + if hasRodata then 1 else 0

/-- The ELF header and the program headers of a frame with `segments`
zero-filled segments (without `.rodata`). -/
def headersSizeFor (segments : Nat) : Nat := 64 + programCount segments * 56

/-- The ELF header and the program headers of a frame with `segments`
zero-filled segments and an optional `.rodata` `PT_LOAD` segment. -/
def headersSizeWith (segments : Nat) (hasRodata : Bool) : Nat :=
  64 + programCountWith segments hasRodata * 56

/-- The ELF header and five program headers (the production frame's without `.rodata`:
file, stack, heap region, note, and `PT_GNU_STACK`). -/
def headersSize : Nat := 64 + 5 * 56

/-- A shell call into the object. -/
structure Call where
  symbol : String
  /-- The file offset of the call's four-byte displacement. -/
  field : Nat
  /-- The address the call returns to. -/
  ret : Nat
  deriving BEq, Repr, Inhabited

/-- The program headers of a frame with zero-filled `segments`, as (type,
flags, offset, address, file size, memory size, alignment). When `p.hasRodata`,
a strictly read-only, non-executable `PT_LOAD` (`PF_R = 4`) maps
`[p.rodataOffset, p.rodataOffset + p.rodataSize)` at `rodataBase`. -/
def programHeadersFor (segments : List (Nat × Nat)) (p : Placement) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 5, 0, fileBase, p.fileSize, p.fileSize, 0x1000)] ++
    (if p.hasRodata then [(1, 4, p.rodataOffset, rodataBase, p.rodataSize, p.rodataSize, 0x1000)] else []) ++
    segments.map (fun (address, size) => (1, 6, 0, address, 0, size, 0x1000)) ++
    [(4, 4, p.noteOffset, fileBase + p.noteOffset, p.noteSize, p.noteSize, 4),
     (0x6474e551, 6, 0, 0, 0, 0, 16)]

/-- The production frame's program headers. -/
def programHeaders (L : Layout) (p : Placement) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  programHeadersFor L.segments p

/-- The ELF header's bytes, for `count` program headers. -/
def headerBytesFor (count : Nat) (p : Placement) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
    le16 2 ++ le16 62 ++ le32 1 ++ le64 (fileBase + p.shellOffset) ++ le64 64 ++ le64 0 ++
    le32 0 ++ le16 64 ++ le16 56 ++ le16 count ++ le16 64 ++ le16 0 ++ le16 0

/-- The production frame's ELF header (five program headers without `.rodata`, six with `.rodata`). -/
def headerBytes (p : Placement) : List UInt8 := headerBytesFor (programCountWith 2 p.hasRodata) p

def programHeaderBytes (h : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : List UInt8 :=
  let (kind, flags, offset, address, fileSize, memorySize, alignment) := h
  le32 kind ++ le32 flags ++ le64 offset ++ le64 address ++ le64 address ++ le64 fileSize ++
    le64 memorySize ++ le64 alignment

inductive Error where
  | unreadableObject
  | relocations
  | rodataUnsupported
  | missingExport (symbol : String)
  | arity (n : Nat)
  | enumeration
  | layout
  | shell (error : Shell.Error)
  | tooLarge (size : Nat)
  | contract
  | invalidExecutable
  | segments
  | link (error : ELFLink.LinkError)
  deriving BEq, Repr, Inhabited

def Error.render : Error → String
  | .unreadableObject => "the object is not one ixcc wrote"
  | .relocations => "the object has relocations"
  | .rodataUnsupported => "the object has a .rodata section, which standalone executables do not yet support"
  | .missingExport s => s!"the object does not export {s}"
  | .arity n => s!"the root takes {n} parameters; the shell passes at most 5"
  | .enumeration => "an enumeration result needs at least one constructor"
  | .layout => "the stack must be a multiple of 16 of at least 8192 bytes, the region at least \
      4096 bytes, and the two together at most 2^40 bytes"
  | .shell _ => "the shell does not encode"
  | .tooLarge n => s!"the file ({n} bytes) does not fit below the stack and region"
  | .contract => "the layout does not keep the driver contract"
  | .invalidExecutable => "the written executable does not pass its check"
  | .segments => "the zero-filled segments must be page-aligned, nonempty, in increasing order \
      without overlap, and below 2^47"
  | .link e => s!"modular object linking failed: {e.render}"

/-- What the object gives the executable: its text, its note, the offset
in its text of each export the shell calls, and its optional non-empty `.rodata` section. -/
structure ObjectParts where
  text : ByteArray
  note : ByteArray
  offsets : List (String × Nat)
  rodata : Option ByteArray := none

/-- Normalize an optional `.rodata` section: an empty section needs no `PT_LOAD`. -/
def normalizeRodata : Option ByteArray → Option ByteArray
  | some ro => if ro.size == 0 then none else some ro
  | none => none

/-- The object's parts for a frame calling `exports`. Preserves non-empty `.rodata`
sections so standalone executables place and map them read-only at `rodataBase`. -/
def objectPartsFor (object : ByteArray) (exports : List String) : Except Error ObjectParts := do
  let some view := ELFRead.parse object | throw .unreadableObject
  unless view.relocations.isEmpty do throw .relocations
  let some noteSection := view.sections[3]? | throw .unreadableObject
  let offsets ← exports.mapM fun symbol =>
    match ELF.symbol? object symbol with
    | some offset => pure (symbol, offset)
    | none => throw (.missingExport symbol)
  return { text := view.text, note := noteSection.data, offsets, rodata := normalizeRodata view.rodata }

/-- The object's parts for the production frame: `cx_init` and the root. -/
def objectParts (object : ByteArray) (root : String) : Except Error ObjectParts :=
  objectPartsFor object [initSymbol, root]

/-- The planned file: its placement, the shell's patched bytes and its calls. -/
structure Plan where
  placement : Placement
  shell : ByteArray
  calls : List Call
  /-- The file offsets of the shell's `syscall` instructions. -/
  syscalls : List Nat
  deriving Inhabited

/-- The file, `size` bytes mapped at `fileBase`, and the segment
`(address, n)` do not overlap. -/
def apart (size : Nat) (segment : Nat × Nat) : Bool :=
  decide (fileBase + size ≤ segment.1) || decide (segment.1 + segment.2 ≤ fileBase)

/-- The `.rodata` `PT_LOAD` (`alignUp roSize 0x1000` bytes mapped at `rodataBase`)
and the segment `(address, n)` do not overlap. -/
def rodataApart (roSize : Nat) (segment : Nat × Nat) : Bool :=
  decide (rodataBase + alignUp roSize 0x1000 ≤ segment.1) || decide (segment.1 + segment.2 ≤ rodataBase)

/-- The segments are page-aligned and nonempty, in increasing order without
overlap, and end below `2^47`. -/
def segmentsOk : List (Nat × Nat) → Bool
  | [] => true
  | [(a, n)] => a % 0x1000 == 0 && decide (0 < n) && decide (a + n ≤ 2 ^ 47)
  | (a, n) :: (b, m) :: rest =>
    a % 0x1000 == 0 && decide (0 < n) && decide (a + n ≤ b) && segmentsOk ((b, m) :: rest)

/-- File offset of `.rodata` given whether `.rodata` is present and the end of `.text`. -/
def rodataOffsetFor (hasRodata : Bool) (afterText : Nat) : Nat :=
  if hasRodata then alignUp afterText 0x1000 else afterText

/-- File offset of shell `data` given whether `.rodata` is present and the end of `.rodata`.
When `.rodata` is present, `data` begins on the next 4 KiB page so `PT_LOAD[rodata]`'s
tail page is strictly zero padding (`gapsZero`) and never overlaps shell data or code. -/
def dataOffsetFor (hasRodata : Bool) (afterRodata : Nat) : Nat :=
  if hasRodata then alignUp afterRodata 0x1000 else alignUp afterRodata 8

/-- Lay out the executable of frame `f` (everything but the byte assembly). -/
def planFor (f : Frame) (parts : ObjectParts) : Except Error Plan := do
  unless segmentsOk f.segments do throw .segments
  let roSize := (parts.rodata.map ByteArray.size).getD 0
  let hasRodata := decide (0 < roSize)
  let noteOffset := headersSizeWith f.segments.length hasRodata
  let textOffset := alignUp (noteOffset + parts.note.size) 64
  let rodataOffset := rodataOffsetFor hasRodata (textOffset + parts.text.size)
  let dataOffset := dataOffsetFor hasRodata (rodataOffset + roSize)
  let data := f.data (fileBase + dataOffset)
  let shellOffset := alignUp (dataOffset + data.size) 16
  let program := f.code (fileBase + dataOffset)
  let encoded ← (Shell.encode program).mapError Error.shell
  let placement : Placement :=
    { noteOffset, noteSize := parts.note.size, textOffset, textSize := parts.text.size,
      rodataOffset, rodataSize := roSize,
      dataOffset, dataSize := data.size, shellOffset, shellSize := encoded.text.size }
  unless f.segments.all (apart placement.fileSize) do throw (.tooLarge placement.fileSize)
  unless !hasRodata || (decide (fileBase + placement.fileSize ≤ rodataBase) &&
      decide (rodataBase + alignUp roSize 0x1000 ≤ dataBase) &&
      f.segments.all (rodataApart roSize)) do
    throw (.tooLarge placement.fileSize)
  let mut text := encoded.text
  let mut calls := []
  for (field, symbol) in encoded.exportCalls do
    let some target := parts.offsets.lookup symbol | throw (.missingExport symbol)
    let displacement := Int.ofNat (textOffset + target) - Int.ofNat (shellOffset + field + 4)
    unless Encode.fitsSigned32 displacement do throw .contract
    text ← (Encode.patchSigned32 text field displacement).mapError fun _ => .contract
    calls := calls ++ [{ symbol, field := shellOffset + field, ret := fileBase + shellOffset + field + 4 }]
  let syscalls := (Shell.syscallOffsets program encoded).map (shellOffset + ·)
  return { placement, shell := text, calls, syscalls }

/-- Lay out the production executable for `input`. -/
def plan (input : Input) (parts : ObjectParts) : Except Error Plan := do
  unless input.arity ≤ 5 do throw (.arity input.arity)
  match input.result with
  | .enum n => if n == 0 || n ≥ 2 ^ 31 then throw .enumeration
  | .nat => pure ()
  unless input.layout.check do throw .layout
  planFor input.frame parts

/-- `bytes` padded with zeros to `size`. -/
def padTo (bytes : List UInt8) (size : Nat) : List UInt8 := bytes ++ List.replicate (size - bytes.length) 0

/-- The file's bytes, for frame `f`. -/
def assembleFor (f : Frame) (parts : ObjectParts) (pl : Plan) : ByteArray :=
  let p := pl.placement
  let headers := headerBytesFor (programCountWith f.segments.length p.hasRodata) p ++
    (programHeadersFor f.segments p).flatMap programHeaderBytes
  let withNote := padTo headers p.noteOffset ++ parts.note.toList
  let withText := padTo withNote p.textOffset ++ parts.text.toList
  let withRodata := match parts.rodata with
    | some ro => if 0 < ro.size then padTo withText p.rodataOffset ++ ro.toList else withText
    | none => withText
  let withData := padTo withRodata p.dataOffset ++ (f.data (fileBase + p.dataOffset)).toList
  ⟨(padTo withData p.shellOffset ++ pl.shell.toList).toArray⟩

/-- The production executable's bytes. -/
def assemble (input : Input) (parts : ObjectParts) (pl : Plan) : ByteArray :=
  assembleFor input.frame parts pl

/-- An executable before its check: the bytes and the plan they follow. -/
structure Output where
  bytes : ByteArray
  plan : Plan
  deriving Inhabited

/-- Write the executable (unchecked; `writeChecked` checks it). -/
def write (input : Input) : Except Error Output := do
  let parts ← objectParts input.object input.root
  let pl ← plan input parts
  return { bytes := assemble input parts pl, plan := pl }

/-! ## Certified Multi-Object Modular Linking (`linkObjectsToExe` & `writeLinkedChecked`)

Lifts the single-object executable writer so IxCC links a non-empty list of
separately-compiled relocatable ELF64 `.o` units (resolving cross-unit
`R_X86_64_PC32` call relocations, deduplicating `.rodata`, and emitting a
deterministic `B2M16` provenance `PT_NOTE`) into a single static `ET_EXEC`
W^X zero-`PT_INTERP`/zero-`PT_DYNAMIC` ELF64 executable. -/

/-- Multi-object modular executable input. -/
structure LinkedInput where
  /-- Non-empty list of separately-compiled relocatable ELF64 `.o` objects. -/
  objects : List ByteArray
  /-- The root's export symbol (`cx_<root>`), defined in one of `objects`. -/
  root : String
  /-- The root's parameter count (`0..5`). -/
  arity : Nat
  result : ResultKind
  layout : Layout := {}
  deriving Inhabited

/-- The production frame for a multi-object modular executable. -/
def LinkedInput.frame (input : LinkedInput) : Frame where
  data := dataBytes input.arity
  code := fun data =>
    shell { arity := input.arity, result := input.result, root := input.root, layout := input.layout, data }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- Link `objects` via `ELFLink.linkObjects` and extract the merged `ObjectParts`
for a frame calling `exports`. -/
def linkedPartsFor (objects : List ByteArray) (exports : List String) :
    Except Error (ELFLink.LinkedUnit × ObjectParts) := do
  let unit ← (ELFLink.linkObjects objects).mapError Error.link
  let offsets ← exports.mapM fun symbol =>
    match unit.symbols.lookup symbol with
    | some offset => pure (symbol, offset)
    | none => throw (.missingExport symbol)
  return (unit, {
    text := unit.mergedText
    note := unit.note
    offsets
    rodata := normalizeRodata unit.rodata
  })

/-- Link `objects` for the production frame (`cx_init` and `root`). -/
def linkedParts (objects : List ByteArray) (root : String) :
    Except Error (ELFLink.LinkedUnit × ObjectParts) :=
  linkedPartsFor objects [initSymbol, root]

/-- Plan a multi-object executable for `input`. -/
def planLinked (input : LinkedInput) (parts : ObjectParts) : Except Error Plan := do
  unless input.arity ≤ 5 do throw (.arity input.arity)
  match input.result with
  | .enum n => if n == 0 || n ≥ 2 ^ 31 then throw .enumeration
  | .nat => pure ()
  unless input.layout.check do throw .layout
  planFor input.frame parts

/-- Assemble the bytes of a multi-object executable. -/
def assembleLinked (input : LinkedInput) (parts : ObjectParts) (pl : Plan) : ByteArray :=
  assembleFor input.frame parts pl

/-- Link separately-compiled relocatable `.o` objects into one static `ET_EXEC`
ELF64 executable (unchecked; use `writeLinkedChecked` for certified emission). -/
def linkObjectsToExe (input : LinkedInput) : Except Error Output := do
  let (_, parts) ← linkedParts input.objects input.root
  let pl ← planLinked input parts
  return { bytes := assembleLinked input parts pl, plan := pl }

/-- Expected ELF64 header of a linked executable with `count` program headers. -/
def linkedExpectedHeaderFor (count : Nat) (p : Placement) : ELFRead.Header :=
  ⟨⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    2, 62, 1, fileBase + p.shellOffset, 64, 0, 0, 64, 56, count, 64, 0, 0⟩

/-- Expected ELF64 header for the production linked executable frame. -/
def linkedExpectedHeader (p : Placement) : ELFRead.Header :=
  linkedExpectedHeaderFor (programCountWith 2 p.hasRodata) p

/-- Expected program headers of a linked executable for `segments` and `p`. -/
def linkedExpectedProgramsFor (segments : List (Nat × Nat)) (p : Placement) :
    List Read.ProgramHeader :=
  (programHeadersFor segments p).map fun (kind, flags, offset, address, fileSize, memorySize, alignment) =>
    ⟨kind, flags, offset, address, address, fileSize, memorySize, alignment⟩

/-- Expected program headers for the production linked executable frame. -/
def linkedExpectedPrograms (L : Layout) (p : Placement) : List Read.ProgramHeader :=
  linkedExpectedProgramsFor L.segments p

/-- Check that `[lo, hi)` of `bytes` are all zero bytes. -/
def linkedZerosBetween (bytes : ByteArray) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun i => bytes[lo + i]? == some 0

/-- Check that every inter-part gap in `bytes` is strictly zero-filled. -/
def linkedGapsZero (bytes : ByteArray) (p : Placement) : Bool :=
  linkedZerosBetween bytes (p.noteOffset + p.noteSize) p.textOffset &&
    linkedZerosBetween bytes (p.textOffset + p.textSize) p.rodataOffset &&
    linkedZerosBetween bytes (p.rodataOffset + p.rodataSize) p.dataOffset &&
    linkedZerosBetween bytes (p.dataOffset + p.dataSize) p.shellOffset

/-- Check that deduplicated `.rodata` placement and file bytes match `unit.rodata`
and that `rodataBase` mapping is page-congruent and disjoint from `fileBase`,
`dataBase`, and every segment in `segments`. -/
def linkedRodataMatches (segments : List (Nat × Nat)) (ro? : Option ByteArray) (p : Placement)
    (bytes : ByteArray) : Bool :=
  match ro? with
  | none => !p.hasRodata
  | some ro =>
    if ro.size == 0 then !p.hasRodata
    else
      p.hasRodata && p.rodataOffset % 0x1000 == 0 && p.dataOffset % 0x1000 == 0 &&
        decide (fileBase + p.fileSize ≤ rodataBase) &&
        decide (rodataBase + alignUp ro.size 0x1000 ≤ dataBase) &&
        segments.all (rodataApart ro.size) &&
        ELFRead.slice bytes p.rodataOffset p.rodataSize == some ro

/-- Each shell export call lands on its resolved symbol offset in the merged `.text`. -/
def linkedCallLands (unit : ELFLink.LinkedUnit) (bytes : ByteArray) (p : Placement) (c : Call) : Bool :=
  match unit.symbols.lookup c.symbol with
  | some offset => Read.callTarget bytes fileBase c.field == some ((fileBase + p.textOffset + offset : Nat) : Int)
  | none => false

/-- Each cross-unit `R_X86_64_PC32` relocation in `unit.relocations` is realized in `bytes`
at `p.textOffset + r.offset` with the exact signed 32-bit `S + A - P` displacement. -/
def linkedRelocLands (unit : ELFLink.LinkedUnit) (bytes : ByteArray) (p : Placement)
    (r : ELFRead.Relocation) : Bool :=
  match ELFLink.symbolName r.symbolName with
  | none => false
  | some name =>
      if name.toUTF8 != r.symbolName || r.relocationType != 2 then false
      else match unit.symbols.lookup name with
        | none => false
        | some target =>
            let disp := ELFLink.pc32 (Int.ofNat target) r.addend r.offset
            Encode.fitsSigned32 disp &&
              ELFRead.slice bytes (p.textOffset + r.offset) 4 == some (Encode.signed32Bytes disp)

/-- File offset of exported symbol `symbol` in the linked executable. -/
def linkedExportAt (unit : ELFLink.LinkedUnit) (p : Placement) (symbol : String) : Option Nat :=
  (unit.symbols.lookup symbol).map (p.textOffset + ·)

/-- Independent shell byte-decoder check (`Shell.check`) for a linked executable. -/
def shellOkLinked (f : Frame) (unit : ELFLink.LinkedUnit) (pl : Plan) (bytes : ByteArray) : Bool :=
  Shell.check (f.code (fileBase + pl.placement.dataOffset)) bytes pl.placement.shellOffset
    (linkedExportAt unit pl.placement)

/-- Full structural, W^X header/PHDR, `.rodata`, provenance, relocation, and call-target
check for a linked multi-object executable against frame `f` and `unit`. -/
def checkLinkedFor (f : Frame) (unit : ELFLink.LinkedUnit) (pl : Plan) (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match Read.parse bytes with
  | some view =>
    view.header == linkedExpectedHeaderFor (programCountWith f.segments.length p.hasRodata) p &&
      view.programs == linkedExpectedProgramsFor f.segments p &&
      bytes.size == p.fileSize &&
      linkedGapsZero bytes p &&
      ELFRead.slice bytes p.noteOffset p.noteSize == some unit.note &&
      ELFRead.slice bytes p.textOffset p.textSize == some unit.mergedText &&
      linkedRodataMatches f.segments unit.rodata p bytes &&
      ELFRead.slice bytes p.dataOffset p.dataSize == some (f.data (fileBase + p.dataOffset)) &&
      ELFRead.slice bytes p.shellOffset p.shellSize == some pl.shell &&
      pl.calls.map (·.symbol) == f.exports &&
      pl.calls.all (linkedCallLands unit bytes p) &&
      unit.relocations.all (linkedRelocLands unit bytes p)
  | none => false

/-- Production-frame structural and relocation check for a linked multi-object executable. -/
def checkLinkedWith (input : LinkedInput) (unit : ELFLink.LinkedUnit) (pl : Plan)
    (bytes : ByteArray) : Bool :=
  checkLinkedFor input.frame unit pl bytes

/-- End-to-end re-check of `bytes` against `input`: re-links `input.objects`, re-plans,
and verifies `checkLinkedWith` and `shellOkLinked`. -/
def checkLinked (input : LinkedInput) (bytes : ByteArray) : Bool :=
  match linkedParts input.objects input.root with
  | .error _ => false
  | .ok (unit, parts) =>
    match planLinked input parts with
    | .error _ => false
    | .ok pl =>
        checkLinkedWith input unit pl bytes &&
          shellOkLinked input.frame unit pl bytes

/-- Prop-level statement of `linkedRodataMatches`. -/
def LinkedRodataValid (segments : List (Nat × Nat)) (ro? : Option ByteArray) (pl : Plan)
    (bytes : ByteArray) : Prop :=
  match ro? with
  | none => pl.placement.hasRodata = false
  | some ro =>
      if ro.size = 0 then pl.placement.hasRodata = false
      else
        pl.placement.hasRodata = true ∧
        pl.placement.rodataOffset % 0x1000 = 0 ∧
        pl.placement.dataOffset % 0x1000 = 0 ∧
        fileBase + pl.placement.fileSize ≤ rodataBase ∧
        rodataBase + alignUp ro.size 0x1000 ≤ dataBase ∧
        segments.all (rodataApart ro.size) = true ∧
        ELFRead.slice bytes pl.placement.rodataOffset pl.placement.rodataSize = some ro

theorem linkedRodataMatches_sound {segments : List (Nat × Nat)} {ro? : Option ByteArray}
    {pl : Plan} {bytes : ByteArray}
    (hr : linkedRodataMatches segments ro? pl.placement bytes = true) :
    LinkedRodataValid segments ro? pl bytes := by
  unfold linkedRodataMatches at hr
  unfold LinkedRodataValid
  cases hro : ro? with
  | none =>
    simp only [hro, Bool.not_eq_true'] at hr
    exact hr
  | some ro =>
    simp only [hro] at hr
    by_cases hsz : ro.size = 0
    · simp only [hsz, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hr
      simp only [hsz, ↓reduceIte]
      exact hr
    · have hbeq : (ro.size == 0) = false := beq_false_of_ne hsz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hr
      simp only [hsz, ↓reduceIte]
      exact ⟨hr.1.1.1.1.1.1, hr.1.1.1.1.1.2, hr.1.1.1.1.2, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2⟩

/-- Formal facts established by `checkLinkedFor`. -/
structure LinkedFieldsFor (f : Frame) (unit : ELFLink.LinkedUnit) (pl : Plan)
    (bytes : ByteArray) : Prop where
  header : ∃ view, Read.parse bytes = some view ∧
    view.header = linkedExpectedHeaderFor (programCountWith f.segments.length pl.placement.hasRodata) pl.placement ∧
    view.programs = linkedExpectedProgramsFor f.segments pl.placement
  size : bytes.size = pl.placement.fileSize
  gaps : linkedGapsZero bytes pl.placement = true
  note : ELFRead.slice bytes pl.placement.noteOffset pl.placement.noteSize = some unit.note
  text : ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some unit.mergedText
  rodata : LinkedRodataValid f.segments unit.rodata pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (f.data (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  calls : pl.calls.map (·.symbol) = f.exports
  lands : ∀ c ∈ pl.calls, ∃ offset, unit.symbols.lookup c.symbol = some offset ∧
    Read.callTarget bytes fileBase c.field = some ((fileBase + pl.placement.textOffset + offset : Nat) : Int)
  relocs : ∀ r ∈ unit.relocations, ∃ name target,
    name.toUTF8 = r.symbolName ∧ r.relocationType = 2 ∧
    unit.symbols.lookup name = some target ∧
    Encode.fitsSigned32 (ELFLink.pc32 (Int.ofNat target) r.addend r.offset) = true ∧
    ELFRead.slice bytes (pl.placement.textOffset + r.offset) 4 =
      some (Encode.signed32Bytes (ELFLink.pc32 (Int.ofNat target) r.addend r.offset))

theorem checkLinkedFor_sound {f : Frame} {unit : ELFLink.LinkedUnit} {pl : Plan}
    {bytes : ByteArray} (h : checkLinkedFor f unit pl bytes = true) :
    LinkedFieldsFor f unit pl bytes := by
  unfold checkLinkedFor at h
  cases hv : Read.parse bytes with
  | none => simp [hv] at h
  | some view =>
      simp only [hv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hp⟩, hs⟩, hg⟩, hn⟩, ht⟩, hro⟩, hd⟩, hsh⟩, hc⟩, hl⟩, hrel⟩ := h
      refine ⟨⟨view, hv, hh, hp⟩, hs, hg, hn, ht, linkedRodataMatches_sound hro, hd, hsh, hc, ?_, ?_⟩
      · intro c hm
        have hlc := hl c hm
        unfold linkedCallLands at hlc
        cases hsym : unit.symbols.lookup c.symbol with
        | none => simp [hsym] at hlc
        | some offset =>
            simp only [hsym, beq_iff_eq] at hlc
            exact ⟨offset, rfl, hlc⟩
      · intro r hm
        have hlr := hrel r hm
        unfold linkedRelocLands at hlr
        cases hname : ELFLink.symbolName r.symbolName with
        | none => simp [hname] at hlr
        | some name =>
            simp [hname] at hlr
            obtain ⟨⟨hutf, hkind⟩, hmatch⟩ := hlr
            cases hsym : unit.symbols.lookup name with
            | none => simp [hsym] at hmatch
            | some target =>
                simp only [hsym, Bool.and_eq_true, beq_iff_eq] at hmatch
                exact ⟨name, target, hutf, hkind, hsym, hmatch.1, hmatch.2⟩

/-- Formal facts established by `checkLinkedWith` for the production frame. -/
abbrev LinkedFields (input : LinkedInput) (unit : ELFLink.LinkedUnit) (pl : Plan)
    (bytes : ByteArray) : Prop :=
  LinkedFieldsFor input.frame unit pl bytes

theorem checkLinkedWith_sound {input : LinkedInput} {unit : ELFLink.LinkedUnit} {pl : Plan}
    {bytes : ByteArray} (h : checkLinkedWith input unit pl bytes = true) :
    LinkedFields input unit pl bytes :=
  checkLinkedFor_sound h

/-- Certified multi-object modular ELF64 executable: carries its bytes, linked unit
(with `RelocsDisjoint` + `Applied` relocation trace and `B2M16` provenance), plan,
structural/relocation `LinkedFields`, driver contract (`CanonicalOk`), and independent
byte-decoder `Shell.Valid` proof. -/
structure CertifiedLinked (input : LinkedInput) where
  bytes : ByteArray
  unit : ELFLink.LinkedUnit
  plan : Plan
  valid : ∃ parts, linkedParts input.objects input.root = .ok (unit, parts) ∧
    planLinked input parts = .ok plan ∧ LinkedFields input unit plan bytes
  contract : ∀ c ∈ plan.calls,
    (input.layout.driver plan.placement.textOffset c.ret).CanonicalOk plan.placement.textSize
  shell : Shell.Valid (input.frame.code (fileBase + plan.placement.dataOffset)) bytes
    plan.placement.shellOffset (linkedExportAt unit plan.placement)

/-- Link `input.objects`, assemble a static `ET_EXEC` W^X zero-`PT_INTERP`/zero-`PT_DYNAMIC`
ELF64 executable, verify every structural/relocation/shell/driver-contract obligation, and
refuse fail-closed if any check fails. -/
def writeLinkedChecked (input : LinkedInput) : Except Error (CertifiedLinked input) :=
  match hp : linkedParts input.objects input.root with
  | .error e => .error e
  | .ok (unit, parts) =>
    match hq : planLinked input parts with
    | .error e => .error e
    | .ok pl =>
      let bytes := assembleLinked input parts pl
      if hv : checkLinkedWith input unit pl bytes = true then
        if hL : input.layout.check = true then
          if hc : ∀ c ∈ pl.calls, fileBase + pl.placement.textOffset + pl.placement.textSize ≤ c.ret ∧
              c.ret < dataBase then
            if hs : shellOkLinked input.frame unit pl bytes = true then
              .ok {
                bytes
                unit
                plan := pl
                valid := ⟨parts, hp, hq, checkLinkedWith_sound hv⟩
                contract := fun c hm => input.layout.driver_canonicalOk hL (hc c hm).1 (hc c hm).2
                shell := Shell.check_sound hs
              }
            else .error .invalidExecutable
          else .error .contract
        else .error .layout
      else .error .invalidExecutable

/-- Certified multi-object executable for an arbitrary frame `f`. -/
structure CheckedLinked (f : Frame) (objects : List ByteArray) where
  bytes : ByteArray
  unit : ELFLink.LinkedUnit
  plan : Plan
  valid : ∃ parts, linkedPartsFor objects f.exports = .ok (unit, parts) ∧
    planFor f parts = .ok plan ∧ LinkedFieldsFor f unit plan bytes
  shell : Shell.Valid (f.code (fileBase + plan.placement.dataOffset)) bytes
    plan.placement.shellOffset (linkedExportAt unit plan.placement)

/-- Link `objects` into an executable for arbitrary frame `f` and certify it fail-closed. -/
def writeLinkedFor (f : Frame) (objects : List ByteArray) : Except Error (CheckedLinked f objects) :=
  match hp : linkedPartsFor objects f.exports with
  | .error e => .error e
  | .ok (unit, parts) =>
    match hq : planFor f parts with
    | .error e => .error e
    | .ok pl =>
      let bytes := assembleFor f parts pl
      if hv : checkLinkedFor f unit pl bytes = true then
        if hs : shellOkLinked f unit pl bytes = true then
          .ok {
            bytes
            unit
            plan := pl
            valid := ⟨parts, hp, hq, checkLinkedFor_sound hv⟩
            shell := Shell.check_sound hs
          }
        else .error .invalidExecutable
      else .error .invalidExecutable

end IxCC.X86.Exe
