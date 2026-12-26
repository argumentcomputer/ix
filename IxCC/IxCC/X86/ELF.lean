import IxCC.X86.Encode
import IxCC.Ixon.Address

/-!
# Minimal ELF64 relocatable-object writer

The writer packages one encoded x86-64 text world, its named runtime PC32
relocations, an exported entry symbol and any further exported function
symbols (one per export root), and a mandatory IxCC provenance
note.  It emits no program headers, dynamic-linking metadata, debug
surface, or arbitrary sections.

Like the instruction encoder, this executable writer is not yet connected
to a kernel-checked ELF parser/linker theorem.  `readelf`, `objdump`, and a
native link/run fixture provide independent staging evidence.
-/

namespace IxCC.X86.ELF

open IxCC.X86
open IxCC.X86.Encode
open IxCC.Ixon

def zeros (count : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate count 0)

def naturalBytes (count value : Nat) : ByteArray :=
  littleEndian count (UInt64.ofNat value)

def u16 (value : Nat) : ByteArray := naturalBytes 2 value
def u32 (value : Nat) : ByteArray := naturalBytes 4 value
def u64 (value : Nat) : ByteArray := naturalBytes 8 value
def word64 (value : UInt64) : ByteArray := littleEndian 8 value

def alignUp (value alignment : Nat) : Nat :=
  if alignment == 0 then value
  else ((value + alignment - 1) / alignment) * alignment

/-- Power-of-2 alignments via pure `Nat.add`/`Nat.sub`/`Nat.land` (avoids `Nat.div`/`Nat.mul`). -/
def alignUp4 (n : Nat) : Nat := let m := n + 3; m - (m &&& 3)
def alignUp8 (n : Nat) : Nat := let m := n + 7; m - (m &&& 7)
def alignUp16 (n : Nat) : Nat := let m := n + 15; m - (m &&& 15)

theorem alignUp4_eq (n : Nat) : alignUp4 n = alignUp n 4 := by
  unfold alignUp4 alignUp; dsimp only
  simp only [show (4 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have h : (n + 3) &&& 3 = (n + 3) % 4 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (n + 3) 2
  rw [h]; omega

theorem alignUp8_eq (n : Nat) : alignUp8 n = alignUp n 8 := by
  unfold alignUp8 alignUp; dsimp only
  simp only [show (8 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have h : (n + 7) &&& 7 = (n + 7) % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (n + 7) 3
  rw [h]; omega

theorem alignUp16_eq (n : Nat) : alignUp16 n = alignUp n 16 := by
  unfold alignUp16 alignUp; dsimp only
  simp only [show (16 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have h : (n + 15) &&& 15 = (n + 15) % 16 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (n + 15) 4
  rw [h]; omega

def padTo (input : ByteArray) (size : Nat) : ByteArray :=
  input ++ zeros (size - input.size)

def padAlignment (input : ByteArray) (alignment : Nat) : ByteArray :=
  padTo input (alignUp input.size alignment)

def padAlignment4 (input : ByteArray) : ByteArray :=
  padTo input (alignUp4 input.size)

theorem padAlignment4_eq (input : ByteArray) : padAlignment4 input = padAlignment input 4 := by
  simp only [padAlignment4, padAlignment, alignUp4_eq]

def zerosK (count : Nat) : List UInt8 := List.replicate count 0

def naturalBytesK (count value : Nat) : List UInt8 := le count (UInt64.ofNat value)

def u16K (value : Nat) : List UInt8 := naturalBytesK 2 value
def u32K (value : Nat) : List UInt8 := naturalBytesK 4 value
def u64K (value : Nat) : List UInt8 := naturalBytesK 8 value
def word64K (value : UInt64) : List UInt8 := le 8 value

def padToK (input : List UInt8) (size : Nat) : List UInt8 :=
  input ++ zerosK (size - input.length)

def padAlignmentK (input : List UInt8) (alignment : Nat) : List UInt8 :=
  padToK input (alignUp input.length alignment)

def padAlignment4K (input : List UInt8) : List UInt8 :=
  padToK input (alignUp4 input.length)

inductive RootKind where
  /-- IxIR₁ root plus deterministic lowering/pass policy versions. -/
  | ixir1Policy
  /-- Canonically serialized IxIR₂ root, once that codec exists. -/
  | ixir2
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def RootKind.tag : RootKind → UInt8
  | .ixir1Policy => 0
  | .ixir2 => 1

/-- Mandatory object provenance. An IxIR₁ root must carry the policy fields
that prevent it from silently identifying different deterministic IxIR₂
lowerings. A directly addressed IxIR₂ root has no such extraneous fields. -/
inductive Provenance where
  | ixir1Policy (root : Address) (loweringVersion passPolicyVersion : UInt32)
  | ixir2 (root : Address)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def Provenance.kind : Provenance → RootKind
  | .ixir1Policy .. => .ixir1Policy
  | .ixir2 .. => .ixir2

def Provenance.root : Provenance → Address
  | .ixir1Policy root .. => root
  | .ixir2 root => root

def provenanceDomain : ByteArray :=
  "ixcc/x86-object-provenance/1".toUTF8 ++ byte 0

def Provenance.bytes : Provenance → ByteArray
  | .ixir1Policy root loweringVersion passPolicyVersion =>
      provenanceDomain ++ byte RootKind.ixir1Policy.tag ++ root.hash ++
        imm32Bytes loweringVersion ++ imm32Bytes passPolicyVersion
  | .ixir2 root =>
      provenanceDomain ++ byte RootKind.ixir2.tag ++ root.hash

def noteName : ByteArray := "IXCC".toUTF8 ++ byte 0

def provenanceNote (provenance : Provenance) : ByteArray :=
  let description := provenance.bytes
  u32 noteName.size ++ u32 description.size ++ u32 0x43495801 ++
    padAlignment4 noteName ++ padAlignment4 description

/-- A named global read-only object exported from `.rodata` (e.g., an immortal
static string, `ByteArray`, `BigNat` limb cell, or closed constructor tree). -/
structure RodataSymbol where
  name : String
  offset : Nat
  size : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

structure Input where
  encoded : Encode.Output
  entryBlock : BlockId
  exportName : String := "ixcc_main"
  /-- Further exported function symbols, by name and block, after the entry
  symbol (one per export root beyond the entry). -/
  exports : List (String × BlockId) := []
  provenance : Provenance
  /-- Optional read-only `.rodata` section holding immortal static cells
  (DR1 statics: string/`ByteArray` literals, `>= 2^63` `BigNat` limb cells,
  closed constructor trees). When `none`, the exact 8-section layout is emitted. -/
  rodata : Option ByteArray := none
  /-- Optional global `STT_OBJECT` symbols defined inside `.rodata`. Must be
  empty when `rodata` is `none`. -/
  rodataExports : List RodataSymbol := []

inductive Error where
  | invalidExportName
  | missingEntryBlock (block : BlockId)
  | invalidEntryOffset (offset textSize : Nat)
  | invalidRelocation (offset textSize : Nat)
  | invalidRelocationAddend (offset : Nat) (addend : Int)
  | duplicateSymbol (name : String)
  | missingString (name : String)
  | missingSymbol (name : String)
  | rodataSymbolWithoutSection (name : String)
  | invalidRodataSymbol (name : String) (offset size rodataSize : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def validName (name : String) : Bool :=
  !name.isEmpty && !(name.toUTF8.data.contains 0)

structure StringTable where
  bytes : ByteArray
  offsets : List (String × Nat)

def buildStringTable (names : List String) : StringTable := Id.run do
  let mut output := byte 0
  let mut offsets := []
  for name in names do
    offsets := offsets ++ [(name, output.size)]
    output := output ++ name.toUTF8 ++ byte 0
  return { bytes := output, offsets }

def StringTable.offset? (table : StringTable) (name : String) : Option Nat :=
  (table.offsets.find? fun entry => entry.1 == name).map (fun entry => entry.2)

def symbol (name info sectionIndex : Nat) (value size : UInt64) : ByteArray :=
  u32 name ++ byte (UInt8.ofNat info) ++ byte 0 ++ u16 sectionIndex ++
    word64 value ++ word64 size

def nullSymbol : ByteArray := zeros 24

def textSectionSymbol : ByteArray :=
  symbol 0 0x03 1 0 0

def functionSymbol (name : Nat) (value size : UInt64) : ByteArray :=
  symbol name 0x12 1 value size

/-- Global `STT_OBJECT` symbol (`STB_GLOBAL = 1`, `STT_OBJECT = 1` → `0x11`)
defined in `.rodata` (section index 7). -/
def rodataObjectSymbol (name : Nat) (value size : UInt64) : ByteArray :=
  symbol name 0x11 7 value size

def undefinedFunctionSymbol (name : Nat) : ByteArray :=
  symbol name 0x12 0 0 0

def runtimeSymbols (encoded : Encode.Output) : List String :=
  (encoded.relocations.toList.map (fun relocation => relocation.symbol)).eraseDups

def listIndex? [BEq α] (target : α) : List α → Option Nat
  | [] => none
  | value :: values =>
      if value == target then some 0
      else (listIndex? target values).map (fun index => index + 1)

def relocationInfo (symbolIndex relocationType : Nat) : UInt64 :=
  (UInt64.ofNat symbolIndex <<< 32) ||| UInt64.ofNat relocationType

def relocationEntry (offset symbolIndex : Nat) (addend : Int) : ByteArray :=
  u64 offset ++ word64 (relocationInfo symbolIndex 2) ++
    word64 (Int64.ofInt addend).toUInt64

def relocationBytes (encoded : Encode.Output) (first : Nat)
    (symbols : List String) : Except Error ByteArray := do
  let mut output := ByteArray.empty
  for relocation in encoded.relocations do
    if encoded.text.size < relocation.offset + 4 then
      throw (.invalidRelocation relocation.offset encoded.text.size)
    if relocation.addend != -4 then
      throw (.invalidRelocationAddend relocation.offset relocation.addend)
    let some index := listIndex? relocation.symbol symbols
      | throw (.missingSymbol relocation.symbol)
    -- null, .text section, exported entry, further exports, then
    -- undefined runtime symbols from index `first`
    output := output ++ relocationEntry relocation.offset (first + index)
      relocation.addend
  return output

def symbolBytes (encoded : Encode.Output) (entryOffset : Nat)
    (exportName : String) (exports : List (String × Nat))
    (rodataExports : List RodataSymbol) (symbols : List String)
    (strings : StringTable) : Except Error ByteArray := do
  let some exportOffset := strings.offset? exportName
    | throw (.missingString exportName)
  let mut output := nullSymbol ++ textSectionSymbol ++
    functionSymbol exportOffset (UInt64.ofNat entryOffset)
      (UInt64.ofNat (encoded.text.size - entryOffset))
  for (name, offset) in exports do
    let some nameOffset := strings.offset? name
      | throw (.missingString name)
    output := output ++ functionSymbol nameOffset (UInt64.ofNat offset)
      (UInt64.ofNat (encoded.text.size - offset))
  for rs in rodataExports do
    let some nameOffset := strings.offset? rs.name
      | throw (.missingString rs.name)
    output := output ++ rodataObjectSymbol nameOffset (UInt64.ofNat rs.offset)
      (UInt64.ofNat rs.size)
  for name in symbols do
    let some nameOffset := strings.offset? name
      | throw (.missingString name)
    output := output ++ undefinedFunctionSymbol nameOffset
  return output

structure SectionHeader where
  name : Nat := 0
  sectionType : Nat := 0
  flags : UInt64 := 0
  offset : Nat := 0
  size : Nat := 0
  link : Nat := 0
  info : Nat := 0
  alignment : Nat := 0
  entrySize : Nat := 0

def SectionHeader.bytes (header : SectionHeader) : ByteArray :=
  u32 header.name ++ u32 header.sectionType ++ word64 header.flags ++ word64 0 ++
    u64 header.offset ++ u64 header.size ++ u32 header.link ++
    u32 header.info ++ u64 header.alignment ++ u64 header.entrySize

def nullSectionHeader : ByteArray := zeros 64

def elfHeader (sectionHeadersOffset sectionCount sectionNamesIndex : Nat) :
    ByteArray :=
  -- ELF magic, 64-bit class, little endian, current version, System V ABI.
  bytes [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
    u16 1 ++              -- ET_REL
    u16 62 ++             -- EM_X86_64
    u32 1 ++              -- EV_CURRENT
    u64 0 ++              -- no entry address in a relocatable object
    u64 0 ++              -- no program-header table
    u64 sectionHeadersOffset ++
    u32 0 ++              -- architecture flags
    u16 64 ++             -- ELF header size
    u16 0 ++ u16 0 ++     -- no program headers
    u16 64 ++ u16 sectionCount ++ u16 sectionNamesIndex

def sectionNames : List String :=
  [".text", ".rela.text", ".note.ixcc", ".symtab", ".strtab",
    ".note.GNU-stack", ".shstrtab"]

def sectionNamesWithRodata : List String :=
  [".text", ".rela.text", ".note.ixcc", ".symtab", ".strtab",
    ".note.GNU-stack", ".rodata", ".shstrtab"]

def requireOffset (table : StringTable) (name : String) :
    Except Error Nat :=
  match table.offset? name with
  | some offset => .ok offset
  | none => .error (.missingString name)

/-- Emit one ELF64 little-endian x86-64 relocatable object, optionally carrying
a read-only 8-byte-aligned `.rodata` section (flags `SHF_ALLOC = 0x2`) for
immortal static cells. When `input.rodata = none`, the emitted bytes are
bit-for-bit identical to the 8-section format. -/
def write (input : Input) : Except Error ByteArray := do
  if !validName input.exportName then
    throw .invalidExportName
  let some entryOffset := input.encoded.blockOffsets[input.entryBlock.toNat]?
    | throw (.missingEntryBlock input.entryBlock)
  if input.encoded.text.size ≤ entryOffset then
    throw (.invalidEntryOffset entryOffset input.encoded.text.size)
  let symbols := runtimeSymbols input.encoded
  if !(symbols.all validName) then
    throw .invalidExportName
  if symbols.contains input.exportName then
    throw (.duplicateSymbol input.exportName)
  let names := input.exportName :: (input.exports.map (·.1) ++ input.rodataExports.map (·.name))
  let mut exports : List (String × Nat) := []
  for (name, block) in input.exports do
    if !validName name then
      throw .invalidExportName
    if symbols.contains name || names.count name != 1 then
      throw (.duplicateSymbol name)
    let some offset := input.encoded.blockOffsets[block.toNat]?
      | throw (.missingEntryBlock block)
    if input.encoded.text.size ≤ offset then
      throw (.invalidEntryOffset offset input.encoded.text.size)
    exports := exports ++ [(name, offset)]
  match input.rodata with
  | none =>
      for rs in input.rodataExports do
        throw (.rodataSymbolWithoutSection rs.name)
      let strings := buildStringTable (names ++ symbols)
      let symbolTable ← symbolBytes input.encoded entryOffset input.exportName
        exports [] symbols strings
      let relocations ← relocationBytes input.encoded (3 + exports.length) symbols
      let note := provenanceNote input.provenance
      let sectionStrings := buildStringTable sectionNames

      let textOffset := alignUp16 64
      let relocationOffset := alignUp8 (textOffset + input.encoded.text.size)
      let noteOffset := alignUp4 (relocationOffset + relocations.size)
      let symbolOffset := alignUp8 (noteOffset + note.size)
      let stringOffset := symbolOffset + symbolTable.size
      let sectionStringOffset := stringOffset + strings.bytes.size
      let sectionHeadersOffset := alignUp8
        (sectionStringOffset + sectionStrings.bytes.size)

      let textName ← requireOffset sectionStrings ".text"
      let relocationName ← requireOffset sectionStrings ".rela.text"
      let noteSectionName ← requireOffset sectionStrings ".note.ixcc"
      let symbolName ← requireOffset sectionStrings ".symtab"
      let stringName ← requireOffset sectionStrings ".strtab"
      let stackNoteName ← requireOffset sectionStrings ".note.GNU-stack"
      let sectionStringName ← requireOffset sectionStrings ".shstrtab"

      let headers := nullSectionHeader ++
        (SectionHeader.bytes
          { name := textName, sectionType := 1, flags := 0x6
            offset := textOffset, size := input.encoded.text.size
            alignment := 16 }) ++
        (SectionHeader.bytes
          { name := relocationName, sectionType := 4
            offset := relocationOffset, size := relocations.size
            link := 4, info := 1, alignment := 8, entrySize := 24 }) ++
        (SectionHeader.bytes
          { name := noteSectionName, sectionType := 7
            offset := noteOffset, size := note.size, alignment := 4 }) ++
        (SectionHeader.bytes
          { name := symbolName, sectionType := 2
            offset := symbolOffset, size := symbolTable.size
            link := 5, info := 2, alignment := 8, entrySize := 24 }) ++
        (SectionHeader.bytes
          { name := stringName, sectionType := 3
            offset := stringOffset, size := strings.bytes.size, alignment := 1 }) ++
        -- Empty and flag-free: tell ELF linkers that this object does not require
        -- an executable process stack.
        (SectionHeader.bytes
          { name := stackNoteName, sectionType := 1
            offset := sectionStringOffset, size := 0, alignment := 1 }) ++
        (SectionHeader.bytes
          { name := sectionStringName, sectionType := 3
            offset := sectionStringOffset, size := sectionStrings.bytes.size,
            alignment := 1 })

      let output := elfHeader sectionHeadersOffset 8 7
      let output := (padTo output textOffset) ++ input.encoded.text
      let output := (padTo output relocationOffset) ++ relocations
      let output := (padTo output noteOffset) ++ note
      let output := (padTo output symbolOffset) ++ symbolTable
      let output := (padTo output stringOffset) ++ strings.bytes
      let output := (padTo output sectionStringOffset) ++ sectionStrings.bytes
      return (padTo output sectionHeadersOffset) ++ headers
  | some rodata =>
      for rs in input.rodataExports do
        if !validName rs.name then
          throw .invalidExportName
        if symbols.contains rs.name || names.count rs.name != 1 then
          throw (.duplicateSymbol rs.name)
        if rodata.size < rs.offset + rs.size then
          throw (.invalidRodataSymbol rs.name rs.offset rs.size rodata.size)
      let strings := buildStringTable (names ++ symbols)
      let symbolTable ← symbolBytes input.encoded entryOffset input.exportName
        exports input.rodataExports symbols strings
      let relocations ← relocationBytes input.encoded
        (3 + exports.length + input.rodataExports.length) symbols
      let note := provenanceNote input.provenance
      let sectionStrings := buildStringTable sectionNamesWithRodata

      let textOffset := alignUp16 64
      let relocationOffset := alignUp8 (textOffset + input.encoded.text.size)
      let noteOffset := alignUp4 (relocationOffset + relocations.size)
      let symbolOffset := alignUp8 (noteOffset + note.size)
      let stringOffset := symbolOffset + symbolTable.size
      let stackNoteOffset := stringOffset + strings.bytes.size
      let rodataOffset := alignUp8 stackNoteOffset
      let sectionStringOffset := rodataOffset + rodata.size
      let sectionHeadersOffset := alignUp8
        (sectionStringOffset + sectionStrings.bytes.size)

      let textName ← requireOffset sectionStrings ".text"
      let relocationName ← requireOffset sectionStrings ".rela.text"
      let noteSectionName ← requireOffset sectionStrings ".note.ixcc"
      let symbolName ← requireOffset sectionStrings ".symtab"
      let stringName ← requireOffset sectionStrings ".strtab"
      let stackNoteName ← requireOffset sectionStrings ".note.GNU-stack"
      let rodataName ← requireOffset sectionStrings ".rodata"
      let sectionStringName ← requireOffset sectionStrings ".shstrtab"

      let headers := nullSectionHeader ++
        (SectionHeader.bytes
          { name := textName, sectionType := 1, flags := 0x6
            offset := textOffset, size := input.encoded.text.size
            alignment := 16 }) ++
        (SectionHeader.bytes
          { name := relocationName, sectionType := 4
            offset := relocationOffset, size := relocations.size
            link := 4, info := 1, alignment := 8, entrySize := 24 }) ++
        (SectionHeader.bytes
          { name := noteSectionName, sectionType := 7
            offset := noteOffset, size := note.size, alignment := 4 }) ++
        (SectionHeader.bytes
          { name := symbolName, sectionType := 2
            offset := symbolOffset, size := symbolTable.size
            link := 5, info := 2, alignment := 8, entrySize := 24 }) ++
        (SectionHeader.bytes
          { name := stringName, sectionType := 3
            offset := stringOffset, size := strings.bytes.size, alignment := 1 }) ++
        (SectionHeader.bytes
          { name := stackNoteName, sectionType := 1
            offset := stackNoteOffset, size := 0, alignment := 1 }) ++
        -- Read-only allocatable static data (`SHF_ALLOC = 0x2`, not writable, not executable).
        (SectionHeader.bytes
          { name := rodataName, sectionType := 1, flags := 0x2
            offset := rodataOffset, size := rodata.size, alignment := 8 }) ++
        (SectionHeader.bytes
          { name := sectionStringName, sectionType := 3
            offset := sectionStringOffset, size := sectionStrings.bytes.size,
            alignment := 1 })

      let output := elfHeader sectionHeadersOffset 9 8
      let output := (padTo output textOffset) ++ input.encoded.text
      let output := (padTo output relocationOffset) ++ relocations
      let output := (padTo output noteOffset) ++ note
      let output := (padTo output symbolOffset) ++ symbolTable
      let output := (padTo output stringOffset) ++ strings.bytes
      let output := (padTo output rodataOffset) ++ rodata
      let output := (padTo output sectionStringOffset) ++ sectionStrings.bytes
      return (padTo output sectionHeadersOffset) ++ headers

end IxCC.X86.ELF
