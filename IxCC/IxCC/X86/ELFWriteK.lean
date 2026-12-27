import IxCC.X86.ELFCheckK

/-!
# The ELF writer in kernel-evaluable style

`ELF.writeK` is `ELF.write` over lists: every field, section and table is a
`List UInt8` and the object is their concatenation, where `write` appends
`ByteArray`s (whose reference definitions copy the whole object through
`Array.extract` at every append in the kernel). Its `for` loops are
`concatMapK`. `writeK_eq` proves it writes `write`'s bytes, and
`writeCheckedK` (the list writer accepted by `ELF.checkK`) is
`writeChecked` (`writeCheckedK_eq`), so the recheck path's object carries
the same `ELF.Valid` certificate.

The provenance note's root is the `Ixon.Address` the configuration names;
the writer reads its 32 bytes as `hash.data.toList`, two projections of the
address's byte literal in a kernel term, and runs no `ByteArray` operation
on it. -/

namespace IxCC.X86.ELF

open IxCC.X86.Encode

/-! ## The writer -/

/-- A string's UTF-8 bytes. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

def provenanceDomainK : List UInt8 := utf8 "ixcc/x86-object-provenance/1" ++ [0]

def Provenance.bytesK : Provenance → List UInt8
  | .ixir1Policy root loweringVersion passPolicyVersion =>
      provenanceDomainK ++ [RootKind.ixir1Policy.tag] ++ root.hash.data.toList ++
        le 4 loweringVersion.toUInt64 ++ le 4 passPolicyVersion.toUInt64
  | .ixir2 root =>
      provenanceDomainK ++ [RootKind.ixir2.tag] ++ root.hash.data.toList

def noteNameK : List UInt8 := utf8 "IXCC" ++ [0]

def provenanceNoteK (provenance : Provenance) : List UInt8 :=
  let description := provenance.bytesK
  u32K noteNameK.length ++ u32K description.length ++ u32K 0x43495801 ++
    padAlignment4K noteNameK ++ padAlignment4K description

structure StringTableK where
  bytes : List UInt8
  offsets : List (String × Nat)

def buildStringTableKAux : List String → List UInt8 → List (String × Nat) → StringTableK
  | [], output, offsets => ⟨output, offsets⟩
  | name :: names, output, offsets =>
    buildStringTableKAux names (output ++ utf8 name ++ [0]) (offsets ++ [(name, output.length)])

def buildStringTableK (names : List String) : StringTableK := buildStringTableKAux names [0] []

def StringTableK.offset? (table : StringTableK) (name : String) : Option Nat :=
  (table.offsets.find? fun entry => entry.1 == name).map (fun entry => entry.2)

def symbolK (name info sectionIndex : Nat) (value size : UInt64) : List UInt8 :=
  u32K name ++ [UInt8.ofNat info] ++ [0] ++ u16K sectionIndex ++ word64K value ++ word64K size

def functionSymbolK (name : Nat) (value size : UInt64) : List UInt8 := symbolK name 0x12 1 value size
def rodataObjectSymbolK (name : Nat) (value size : UInt64) : List UInt8 := symbolK name 0x11 7 value size
def undefinedFunctionSymbolK (name : Nat) : List UInt8 := symbolK name 0x12 0 0 0

def listIndexK? [BEq α] (target : α) : List α → Option Nat
  | [] => none
  | value :: values =>
      if value == target then some 0
      else (listIndexK? target values).map (fun index => index + 1)

def relocationEntryK (offset symbolIndex : Nat) (addend : Int) : List UInt8 :=
  u64K offset ++ word64K (relocationInfo symbolIndex 2) ++ word64K (Int64.ofInt addend).toUInt64

def relocationBytesK (textSize first : Nat) (symbols : List String) :
    List Encode.Relocation → Except Error (List UInt8)
  | [] => .ok []
  | relocation :: relocations =>
    if textSize < relocation.offset + 4 then .error (.invalidRelocation relocation.offset textSize)
    else if relocation.addend != -4 then .error (.invalidRelocationAddend relocation.offset relocation.addend)
    else match listIndexK? relocation.symbol symbols with
      | none => .error (.missingSymbol relocation.symbol)
      | some index =>
        match relocationBytesK textSize first symbols relocations with
        | .ok rest => .ok (relocationEntryK relocation.offset (first + index) relocation.addend ++ rest)
        | .error e => .error e

/-- `step`'s outputs over a list, concatenated, or its first error: the
list form of `write`'s `for` loops that append to an accumulator. -/
def concatMapK {α β ε : Type} (step : α → Except ε (List β)) : List α → Except ε (List β)
  | [] => .ok []
  | a :: l =>
    match step a with
    | .error e => .error e
    | .ok x =>
      match concatMapK step l with
      | .ok rest => .ok (x ++ rest)
      | .error e => .error e

/-- The further exports' function symbols. -/
def exportSymbolsK (textSize : Nat) (strings : StringTableK) :
    List (String × Nat) → Except Error (List UInt8) :=
  concatMapK fun (name, offset) =>
    match strings.offset? name with
    | none => .error (.missingString name)
    | some nameOffset => .ok (functionSymbolK nameOffset (UInt64.ofNat offset) (UInt64.ofNat (textSize - offset)))

/-- The `.rodata` object symbols. -/
def rodataSymbolsK (strings : StringTableK) : List RodataSymbol → Except Error (List UInt8) :=
  concatMapK fun rs =>
    match strings.offset? rs.name with
    | none => .error (.missingString rs.name)
    | some nameOffset => .ok (rodataObjectSymbolK nameOffset (UInt64.ofNat rs.offset) (UInt64.ofNat rs.size))

/-- The undefined runtime symbols. -/
def undefinedSymbolsK (strings : StringTableK) : List String → Except Error (List UInt8) :=
  concatMapK fun name =>
    match strings.offset? name with
    | none => .error (.missingString name)
    | some nameOffset => .ok (undefinedFunctionSymbolK nameOffset)

def symbolBytesK (textSize entryOffset : Nat) (exportName : String) (exports : List (String × Nat))
    (rodataExports : List RodataSymbol) (symbols : List String) (strings : StringTableK) :
    Except Error (List UInt8) := do
  let some exportOffset := strings.offset? exportName
    | throw (.missingString exportName)
  let first := zerosK 24 ++ symbolK 0 0x03 1 0 0 ++
    functionSymbolK exportOffset (UInt64.ofNat entryOffset) (UInt64.ofNat (textSize - entryOffset))
  let exported ← exportSymbolsK textSize strings exports
  let rodataSyms ← rodataSymbolsK strings rodataExports
  let undefined ← undefinedSymbolsK strings symbols
  pure (first ++ exported ++ rodataSyms ++ undefined)

/-- Check that `rodataExports` is empty when no `.rodata` section is present. -/
def checkNoRodataExportsK : List RodataSymbol → Except Error Unit
  | [] => .ok ()
  | rs :: _ => .error (.rodataSymbolWithoutSection rs.name)

/-- Validate `.rodata` exports against `rodataSize`, matching `write`'s `for` loop. -/
def checkRodataExportsK (rodataSize : Nat) (symbols names : List String) :
    List RodataSymbol → Except Error Unit
  | [] => .ok ()
  | rs :: rest =>
    if !validNameK rs.name then .error .invalidExportName
    else if symbols.contains rs.name || names.count rs.name != 1 then .error (.duplicateSymbol rs.name)
    else if rodataSize < rs.offset + rs.size then .error (.invalidRodataSymbol rs.name rs.offset rs.size rodataSize)
    else checkRodataExportsK rodataSize symbols names rest

/-- The further exports with their offsets, checked as `write` checks them. -/
def exportOffsetsK (encoded : Encode.Output) (symbols names : List String) :
    List (String × BlockId) → Except Error (List (String × Nat)) :=
  concatMapK fun (name, block) =>
    if !validNameK name then .error .invalidExportName
    else if symbols.contains name || names.count name != 1 then .error (.duplicateSymbol name)
    else match encoded.blockOffsets.toList[block.toNat]? with
      | none => .error (.missingEntryBlock block)
      | some offset =>
        if encoded.text.data.toList.length ≤ offset then
          .error (.invalidEntryOffset offset encoded.text.data.toList.length)
        else .ok [(name, offset)]

def sectionHeaderK (header : SectionHeader) : List UInt8 :=
  u32K header.name ++ u32K header.sectionType ++ word64K header.flags ++ word64K 0 ++
    u64K header.offset ++ u64K header.size ++ u32K header.link ++
    u32K header.info ++ u64K header.alignment ++ u64K header.entrySize

def elfHeaderK (sectionHeadersOffset sectionCount sectionNamesIndex : Nat) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
    u16K 1 ++ u16K 62 ++ u32K 1 ++ u64K 0 ++ u64K 0 ++ u64K sectionHeadersOffset ++ u32K 0 ++
    u16K 64 ++ u16K 0 ++ u16K 0 ++ u16K 64 ++ u16K sectionCount ++ u16K sectionNamesIndex

def sectionNamesK : List String :=
  [".text", ".rela.text", ".note.ixcc", ".symtab", ".strtab",
    ".note.GNU-stack", ".shstrtab"]

def sectionNamesWithRodataK : List String :=
  [".text", ".rela.text", ".note.ixcc", ".symtab", ".strtab",
    ".note.GNU-stack", ".rodata", ".shstrtab"]

def requireOffsetK (table : StringTableK) (name : String) : Except Error Nat :=
  match table.offset? name with
  | some offset => .ok offset
  | none => .error (.missingString name)

/-- `write` in kernel-evaluable style (`writeK_eq`). -/
def writeK (input : Input) : Except Error (List UInt8) := do
  let text := input.encoded.text.data.toList
  let offsets := input.encoded.blockOffsets.toList
  if !validNameK input.exportName then
    throw .invalidExportName
  let some entryOffset := offsets[input.entryBlock.toNat]?
    | throw (.missingEntryBlock input.entryBlock)
  if text.length ≤ entryOffset then
    throw (.invalidEntryOffset entryOffset text.length)
  let symbols := (input.encoded.relocations.toList.map (fun relocation => relocation.symbol)).eraseDups
  if !(symbols.all validNameK) then
    throw .invalidExportName
  if symbols.contains input.exportName then
    throw (.duplicateSymbol input.exportName)
  let names := input.exportName :: (input.exports.map (·.1) ++ input.rodataExports.map (·.name))
  let exports ← exportOffsetsK input.encoded symbols names input.exports
  match input.rodata with
  | none =>
      checkNoRodataExportsK input.rodataExports
      let strings := buildStringTableK (names ++ symbols)
      let symbolTable ← symbolBytesK text.length entryOffset input.exportName exports [] symbols strings
      let relocations ← relocationBytesK text.length (3 + exports.length) symbols input.encoded.relocations.toList
      let note := provenanceNoteK input.provenance
      let sectionStrings := buildStringTableK sectionNamesK

      let textOffset := alignUp16 64
      let relocationOffset := alignUp8 (textOffset + text.length)
      let noteOffset := alignUp4 (relocationOffset + relocations.length)
      let symbolOffset := alignUp8 (noteOffset + note.length)
      let stringOffset := symbolOffset + symbolTable.length
      let sectionStringOffset := stringOffset + strings.bytes.length
      let sectionHeadersOffset := alignUp8 (sectionStringOffset + sectionStrings.bytes.length)

      let textName ← requireOffsetK sectionStrings ".text"
      let relocationName ← requireOffsetK sectionStrings ".rela.text"
      let noteSectionName ← requireOffsetK sectionStrings ".note.ixcc"
      let symbolName ← requireOffsetK sectionStrings ".symtab"
      let stringName ← requireOffsetK sectionStrings ".strtab"
      let stackNoteName ← requireOffsetK sectionStrings ".note.GNU-stack"
      let sectionStringName ← requireOffsetK sectionStrings ".shstrtab"

      let headers := zerosK 64 ++
        sectionHeaderK
          { name := textName, sectionType := 1, flags := 0x6,
            offset := textOffset, size := text.length, alignment := 16 } ++
        sectionHeaderK
          { name := relocationName, sectionType := 4,
            offset := relocationOffset, size := relocations.length,
            link := 4, info := 1, alignment := 8, entrySize := 24 } ++
        sectionHeaderK
          { name := noteSectionName, sectionType := 7,
            offset := noteOffset, size := note.length, alignment := 4 } ++
        sectionHeaderK
          { name := symbolName, sectionType := 2,
            offset := symbolOffset, size := symbolTable.length,
            link := 5, info := 2, alignment := 8, entrySize := 24 } ++
        sectionHeaderK
          { name := stringName, sectionType := 3,
            offset := stringOffset, size := strings.bytes.length, alignment := 1 } ++
        sectionHeaderK
          { name := stackNoteName, sectionType := 1,
            offset := sectionStringOffset, size := 0, alignment := 1 } ++
        sectionHeaderK
          { name := sectionStringName, sectionType := 3,
            offset := sectionStringOffset, size := sectionStrings.bytes.length, alignment := 1 }

      let output := elfHeaderK sectionHeadersOffset 8 7
      let output := (padToK output textOffset) ++ text
      let output := (padToK output relocationOffset) ++ relocations
      let output := (padToK output noteOffset) ++ note
      let output := (padToK output symbolOffset) ++ symbolTable
      let output := (padToK output stringOffset) ++ strings.bytes
      let output := (padToK output sectionStringOffset) ++ sectionStrings.bytes
      return (padToK output sectionHeadersOffset) ++ headers
  | some rodataBytes =>
      let rodata := rodataBytes.data.toList
      checkRodataExportsK rodata.length symbols names input.rodataExports
      let strings := buildStringTableK (names ++ symbols)
      let symbolTable ← symbolBytesK text.length entryOffset input.exportName exports input.rodataExports symbols strings
      let relocations ← relocationBytesK text.length (3 + exports.length + input.rodataExports.length) symbols
        input.encoded.relocations.toList
      let note := provenanceNoteK input.provenance
      let sectionStrings := buildStringTableK sectionNamesWithRodataK

      let textOffset := alignUp16 64
      let relocationOffset := alignUp8 (textOffset + text.length)
      let noteOffset := alignUp4 (relocationOffset + relocations.length)
      let symbolOffset := alignUp8 (noteOffset + note.length)
      let stringOffset := symbolOffset + symbolTable.length
      let stackNoteOffset := stringOffset + strings.bytes.length
      let rodataOffset := alignUp8 stackNoteOffset
      let sectionStringOffset := rodataOffset + rodata.length
      let sectionHeadersOffset := alignUp8 (sectionStringOffset + sectionStrings.bytes.length)

      let textName ← requireOffsetK sectionStrings ".text"
      let relocationName ← requireOffsetK sectionStrings ".rela.text"
      let noteSectionName ← requireOffsetK sectionStrings ".note.ixcc"
      let symbolName ← requireOffsetK sectionStrings ".symtab"
      let stringName ← requireOffsetK sectionStrings ".strtab"
      let stackNoteName ← requireOffsetK sectionStrings ".note.GNU-stack"
      let rodataName ← requireOffsetK sectionStrings ".rodata"
      let sectionStringName ← requireOffsetK sectionStrings ".shstrtab"

      let headers := zerosK 64 ++
        sectionHeaderK
          { name := textName, sectionType := 1, flags := 0x6,
            offset := textOffset, size := text.length, alignment := 16 } ++
        sectionHeaderK
          { name := relocationName, sectionType := 4,
            offset := relocationOffset, size := relocations.length,
            link := 4, info := 1, alignment := 8, entrySize := 24 } ++
        sectionHeaderK
          { name := noteSectionName, sectionType := 7,
            offset := noteOffset, size := note.length, alignment := 4 } ++
        sectionHeaderK
          { name := symbolName, sectionType := 2,
            offset := symbolOffset, size := symbolTable.length,
            link := 5, info := 2, alignment := 8, entrySize := 24 } ++
        sectionHeaderK
          { name := stringName, sectionType := 3,
            offset := stringOffset, size := strings.bytes.length, alignment := 1 } ++
        sectionHeaderK
          { name := stackNoteName, sectionType := 1,
            offset := stackNoteOffset, size := 0, alignment := 1 } ++
        sectionHeaderK
          { name := rodataName, sectionType := 1, flags := 0x2,
            offset := rodataOffset, size := rodata.length, alignment := 8 } ++
        sectionHeaderK
          { name := sectionStringName, sectionType := 3,
            offset := sectionStringOffset, size := sectionStrings.bytes.length, alignment := 1 }

      let output := elfHeaderK sectionHeadersOffset 9 8
      let output := (padToK output textOffset) ++ text
      let output := (padToK output relocationOffset) ++ relocations
      let output := (padToK output noteOffset) ++ note
      let output := (padToK output symbolOffset) ++ symbolTable
      let output := (padToK output stringOffset) ++ strings.bytes
      let output := (padToK output rodataOffset) ++ rodata
      let output := (padToK output sectionStringOffset) ++ sectionStrings.bytes
      return (padToK output sectionHeadersOffset) ++ headers


/-! ## `writeK = write` -/


theorem zeros_toList (count : Nat) : (zeros count).data.toList = zerosK count := by
  simp [zeros, zerosK]

theorem padTo_toList (input : ByteArray) (size : Nat) :
    (padTo input size).data.toList = padToK input.data.toList size := by
  simp only [padTo, padToK, ByteArray.toList_data_append, zeros_toList, size_eq_length]

theorem padAlignment_toList (input : ByteArray) (alignment : Nat) :
    (padAlignment input alignment).data.toList = padAlignmentK input.data.toList alignment := by
  simp only [padAlignment, padAlignmentK, padTo_toList, size_eq_length]

theorem padAlignment4_toList (input : ByteArray) :
    (padAlignment4 input).data.toList = padAlignment4K input.data.toList := by
  simp only [padAlignment4, padAlignment4K, padTo_toList, size_eq_length]

theorem provenance_bytes_toList (provenance : Provenance) :
    provenance.bytes.data.toList = provenance.bytesK := by
  cases provenance <;> simp only [Provenance.bytes, Provenance.bytesK, provenanceDomain, provenanceDomainK,
    ByteArray.toList_data_append, utf8, byte, bytes, imm32Bytes, littleEndian] <;> rfl

theorem provenanceNote_toList (provenance : Provenance) :
    (provenanceNote provenance).data.toList = provenanceNoteK provenance := by
  simp only [provenanceNote, provenanceNoteK, ByteArray.toList_data_append, padAlignment4_toList,
    provenance_bytes_toList, size_eq_length]
  rfl

/-- The string table of `buildStringTable` from a given state. -/
theorem buildStringTable_loop (names : List String) (output : ByteArray) (offsets : List (String × Nat)) :
    let r := names.foldl (fun b a => (b.fst ++ a.toUTF8 ++ byte 0, b.snd ++ [(a, b.fst.size)])) (output, offsets)
    r.1.data.toList = (buildStringTableKAux names output.data.toList offsets).bytes ∧
      r.2 = (buildStringTableKAux names output.data.toList offsets).offsets := by
  induction names generalizing output offsets with
  | nil => exact ⟨rfl, rfl⟩
  | cons name names ih =>
    simp only [List.foldl_cons, buildStringTableKAux]
    have := ih (output ++ name.toUTF8 ++ byte 0) (offsets ++ [(name, output.size)])
    simp only [ByteArray.toList_data_append] at this
    exact this

theorem buildStringTable_eq (names : List String) :
    (buildStringTable names).bytes.data.toList = (buildStringTableK names).bytes ∧
      (buildStringTable names).offsets = (buildStringTableK names).offsets := by
  unfold buildStringTable
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, pure_bind]
  exact buildStringTable_loop names (byte 0) []

theorem offset?_eq (names : List String) (name : String) :
    (buildStringTable names).offset? name = (buildStringTableK names).offset? name := by
  simp only [StringTable.offset?, StringTableK.offset?, (buildStringTable_eq names).2]

theorem symbol_toList (name info sectionIndex : Nat) (value size : UInt64) :
    (symbol name info sectionIndex value size).data.toList = symbolK name info sectionIndex value size := by
  simp only [symbol, symbolK, ByteArray.toList_data_append]
  rfl

theorem relocationEntry_toList (offset symbolIndex : Nat) (addend : Int) :
    (relocationEntry offset symbolIndex addend).data.toList = relocationEntryK offset symbolIndex addend := by
  simp only [relocationEntry, relocationEntryK, ByteArray.toList_data_append]
  rfl

theorem listIndex_eq {α : Type} [BEq α] (target : α) (values : List α) :
    listIndex? target values = listIndexK? target values := by
  induction values with
  | nil => rfl
  | cons value values ih => simp only [listIndex?, listIndexK?, ih]

theorem relocationBytes_eq (encoded : Encode.Output) (first : Nat) (symbols : List String) :
    (relocationBytes encoded first symbols).map (·.data.toList) =
      relocationBytesK encoded.text.data.toList.length first symbols encoded.relocations.toList := by
  unfold relocationBytes
  dsimp only
  rw [← Array.forIn_toList]
  have start : relocationBytesK encoded.text.data.toList.length first symbols encoded.relocations.toList =
      (relocationBytesK encoded.text.data.toList.length first symbols encoded.relocations.toList).map
        (ByteArray.empty.data.toList ++ ·) := by
    cases relocationBytesK encoded.text.data.toList.length first symbols encoded.relocations.toList <;> rfl
  rw [start]
  generalize ByteArray.empty = output
  induction encoded.relocations.toList generalizing output with
  | nil => simp [relocationBytesK, Except.map]; rfl
  | cons relocation relocations ih =>
    simp only [List.forIn_cons, relocationBytesK, ← size_eq_length]
    by_cases bound : encoded.text.size < relocation.offset + 4
    · simp only [bound, ite_true]
      rfl
    · simp only [bound, ite_false]
      by_cases addend : (relocation.addend != -4) = true
      · simp only [addend, ite_true]
        rfl
      · simp only [addend, ite_false, Bool.false_eq_true]
        rw [← listIndex_eq]
        cases listIndex? relocation.symbol symbols with
        | none => rfl
        | some index =>
          simp only [pure_bind]
          rw [ih, ← size_eq_length]
          cases relocationBytesK encoded.text.size first symbols relocations with
          | error e => rfl
          | ok rest =>
            simp only [Except.map, ByteArray.toList_data_append, relocationEntry_toList, List.append_assoc]

theorem bytes_append_mk (b : ByteArray) (x y : List UInt8) :
    b ++ (⟨⟨x⟩⟩ : ByteArray) ++ ⟨⟨y⟩⟩ = b ++ ⟨⟨x ++ y⟩⟩ := by
  apply ByteArray.ext
  rw [← Array.toList_inj]
  simp only [ByteArray.toList_data_append, List.append_assoc]

theorem bytes_append_nil (b : ByteArray) : b ++ (⟨⟨[]⟩⟩ : ByteArray) = b := by
  apply ByteArray.ext
  rw [← Array.toList_inj]
  simp only [ByteArray.toList_data_append, List.append_nil]

/-- A `for` loop appending each element's bytes to a byte-array accumulator. -/
theorem forIn_bytes {α ε : Type} (step : α → Except ε (List UInt8))
    (f : α → ByteArray → Except ε (ForInStep ByteArray))
    (hf : ∀ a b, f a b = match step a with
      | .error e => .error e
      | .ok x => .ok (.yield (b ++ ⟨⟨x⟩⟩))) :
    ∀ (l : List α) (b : ByteArray), forIn l b f = (concatMapK step l).map (fun x => b ++ ⟨⟨x⟩⟩)
  | [], b => by simp [concatMapK, Except.map, bytes_append_nil]; rfl
  | a :: l, b => by
    rw [List.forIn_cons, hf]
    simp only [concatMapK]
    cases step a with
    | error e => rfl
    | ok x =>
      show forIn l (b ++ ⟨⟨x⟩⟩) f = _
      rw [forIn_bytes step f hf l]
      cases concatMapK step l with
      | error e => rfl
      | ok rest => simp only [Except.map, bytes_append_mk]

/-- A `for` loop appending each element's list to a list accumulator. -/
theorem forIn_list {α β ε : Type} (step : α → Except ε (List β)) (f : α → List β → Except ε (ForInStep (List β)))
    (hf : ∀ a acc, f a acc = match step a with
      | .error e => .error e
      | .ok x => .ok (.yield (acc ++ x))) :
    ∀ (l : List α) (acc : List β), forIn l acc f = (concatMapK step l).map (acc ++ ·)
  | [], acc => by simp [concatMapK, Except.map]; rfl
  | a :: l, acc => by
    rw [List.forIn_cons, hf]
    simp only [concatMapK]
    cases step a with
    | error e => rfl
    | ok x =>
      show forIn l (acc ++ x) f = _
      rw [forIn_list step f hf l]
      cases concatMapK step l with
      | error e => rfl
      | ok rest => simp only [Except.map, List.append_assoc]

theorem mk_toList (b : ByteArray) : (⟨⟨b.data.toList⟩⟩ : ByteArray) = b := rfl

theorem functionSymbol_mk (name : Nat) (value size : UInt64) :
    functionSymbol name value size = ⟨⟨functionSymbolK name value size⟩⟩ := by
  rw [← mk_toList (functionSymbol name value size)]
  exact congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) (symbol_toList _ _ _ _ _)

theorem rodataObjectSymbol_mk (name : Nat) (value size : UInt64) :
    rodataObjectSymbol name value size = ⟨⟨rodataObjectSymbolK name value size⟩⟩ := by
  rw [← mk_toList (rodataObjectSymbol name value size)]
  exact congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) (symbol_toList _ _ _ _ _)

theorem undefinedFunctionSymbol_mk (name : Nat) :
    undefinedFunctionSymbol name = ⟨⟨undefinedFunctionSymbolK name⟩⟩ := by
  rw [← mk_toList (undefinedFunctionSymbol name)]
  exact congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) (symbol_toList _ _ _ _ _)

theorem symbolBytes_eq (encoded : Encode.Output) (entryOffset : Nat) (exportName : String)
    (exports : List (String × Nat)) (rodataExports : List RodataSymbol) (symbols names : List String) :
    (symbolBytes encoded entryOffset exportName exports rodataExports symbols (buildStringTable names)).map (·.data.toList) =
      symbolBytesK encoded.text.data.toList.length entryOffset exportName exports rodataExports symbols
        (buildStringTableK names) := by
  unfold symbolBytes symbolBytesK exportSymbolsK rodataSymbolsK undefinedSymbolsK
  simp only [offset?_eq, ← size_eq_length]
  cases (buildStringTableK names).offset? exportName with
  | none => rfl
  | some exportOffset =>
    dsimp only
    rw [forIn_bytes (fun (p : String × Nat) => match (buildStringTableK names).offset? p.1 with
      | none => .error (.missingString p.1)
      | some nameOffset => .ok (functionSymbolK nameOffset (UInt64.ofNat p.2)
          (UInt64.ofNat (encoded.text.size - p.2))))]
    · cases concatMapK (fun (p : String × Nat) => match (buildStringTableK names).offset? p.1 with
          | none => (.error (Error.missingString p.1) : Except Error (List UInt8))
          | some nameOffset => .ok (functionSymbolK nameOffset (UInt64.ofNat p.2)
              (UInt64.ofNat (encoded.text.size - p.2)))) exports with
      | error e => rfl
      | ok exported =>
        simp only [bind, Except.bind, Except.map]
        rw [forIn_bytes (fun (rs : RodataSymbol) => match (buildStringTableK names).offset? rs.name with
          | none => .error (.missingString rs.name)
          | some nameOffset => .ok (rodataObjectSymbolK nameOffset (UInt64.ofNat rs.offset)
              (UInt64.ofNat rs.size)))]
        · cases concatMapK (fun (rs : RodataSymbol) => match (buildStringTableK names).offset? rs.name with
              | none => (.error (Error.missingString rs.name) : Except Error (List UInt8))
              | some nameOffset => .ok (rodataObjectSymbolK nameOffset (UInt64.ofNat rs.offset)
                  (UInt64.ofNat rs.size))) rodataExports with
          | error e => rfl
          | ok rodataSyms =>
            simp only [Except.map]
            rw [forIn_bytes (fun name => match (buildStringTableK names).offset? name with
              | none => .error (.missingString name)
              | some nameOffset => .ok (undefinedFunctionSymbolK nameOffset))]
            · cases concatMapK (fun name => match (buildStringTableK names).offset? name with
                  | none => (.error (Error.missingString name) : Except Error (List UInt8))
                  | some nameOffset => .ok (undefinedFunctionSymbolK nameOffset)) symbols with
              | error e => rfl
              | ok undefined =>
                simp only [pure, Except.pure, Except.map, nullSymbol, textSectionSymbol,
                  functionSymbol_mk, ByteArray.toList_data_append, zeros_toList, symbol_toList,
                  List.append_assoc]
            · intro name b
              cases (buildStringTableK names).offset? name <;> simp only [undefinedFunctionSymbol_mk] <;> rfl
        · intro rs b
          cases (buildStringTableK names).offset? rs.name <;> simp only [rodataObjectSymbol_mk] <;> rfl
    · intro p b
      cases (buildStringTableK names).offset? p.1 <;> simp only [functionSymbol_mk] <;> rfl


theorem sectionHeader_toList (header : SectionHeader) : header.bytes.data.toList = sectionHeaderK header := by
  simp only [SectionHeader.bytes, sectionHeaderK, ByteArray.toList_data_append]
  rfl

theorem elfHeader_toList (sectionHeadersOffset sectionCount sectionNamesIndex : Nat) :
    (elfHeader sectionHeadersOffset sectionCount sectionNamesIndex).data.toList =
      elfHeaderK sectionHeadersOffset sectionCount sectionNamesIndex := by
  simp only [elfHeader, elfHeaderK, ByteArray.toList_data_append]
  rfl

theorem requireOffset_eq (names : List String) (name : String) :
    requireOffset (buildStringTable names) name = requireOffsetK (buildStringTableK names) name := by
  simp only [requireOffset, requireOffsetK, offset?_eq]
  rfl

theorem symbolBytes_eq' (encoded : Encode.Output) (entryOffset : Nat) (exportName : String)
    (exports : List (String × Nat)) (rodataExports : List RodataSymbol) (symbols names : List String) :
    (symbolBytes encoded entryOffset exportName exports rodataExports symbols (buildStringTable names)).map (·.data.toList) =
      symbolBytesK encoded.text.size entryOffset exportName exports rodataExports symbols (buildStringTableK names) :=
  symbolBytes_eq encoded entryOffset exportName exports rodataExports symbols names

theorem relocationBytes_eq' (encoded : Encode.Output) (first : Nat) (symbols : List String) :
    (relocationBytes encoded first symbols).map (·.data.toList) =
      relocationBytesK encoded.text.size first symbols encoded.relocations.toList :=
  relocationBytes_eq encoded first symbols

theorem sectionNames_eq : sectionNames = sectionNamesK := rfl

theorem sectionNamesWithRodata_eq : sectionNamesWithRodata = sectionNamesWithRodataK := rfl

theorem forIn_noRodata {f : RodataSymbol → Unit → Except Error (ForInStep Unit)}
    (hf : ∀ rs, f rs () = .error (.rodataSymbolWithoutSection rs.name)) :
    ∀ (l : List RodataSymbol), forIn l () f = checkNoRodataExportsK l
  | [] => rfl
  | rs :: _ => by
      rw [List.forIn_cons, hf rs]
      rfl

theorem forIn_checkRodata (rodataSize : Nat) (symbols names : List String)
    {f : RodataSymbol → Unit → Except Error (ForInStep Unit)}
    (hf : ∀ rs, f rs () =
      if !validName rs.name then .error .invalidExportName
      else if symbols.contains rs.name || names.count rs.name != 1 then .error (.duplicateSymbol rs.name)
      else if rodataSize < rs.offset + rs.size then .error (.invalidRodataSymbol rs.name rs.offset rs.size rodataSize)
      else .ok (.yield ())) :
    ∀ (l : List RodataSymbol), forIn l () f = checkRodataExportsK rodataSize symbols names l
  | [] => rfl
  | rs :: rest => by
      have hvn : validNameK = validName := funext validNameK_eq
      rw [List.forIn_cons, hf rs]
      simp only [checkRodataExportsK, hvn]
      by_cases h1 : (!validName rs.name) = true
      · simp only [h1, ite_true]; rfl
      simp only [h1, ite_false, Bool.false_eq_true]
      by_cases h2 : (symbols.contains rs.name || names.count rs.name != 1) = true
      · simp only [h2, ite_true]; rfl
      simp only [h2, ite_false, Bool.false_eq_true]
      by_cases h3 : rodataSize < rs.offset + rs.size
      · simp only [h3, ite_true]; rfl
      · simp only [h3, ite_false]
        exact forIn_checkRodata rodataSize symbols names hf rest

/-- The list writer writes `write`'s bytes. -/
theorem writeK_eq (input : Input) : (write input).map (·.data.toList) = writeK input := by
  have names : validNameK = validName := funext validNameK_eq
  unfold write writeK runtimeSymbols
  simp only [names, Array.getElem?_toList, ← size_eq_length]
  by_cases h1 : (!validName input.exportName) = true
  · simp only [h1, ite_true]
    rfl
  simp only [h1, ite_false, Bool.false_eq_true]
  cases h2 : input.encoded.blockOffsets[input.entryBlock.toNat]? with
  | none => rfl
  | some entryOffset =>
  simp only []
  by_cases h3 : input.encoded.text.size ≤ entryOffset
  · simp only [h3, ite_true]
    rfl
  simp only [h3, ite_false]
  let symbols := (input.encoded.relocations.toList.map (fun relocation => relocation.symbol)).eraseDups
  by_cases h4 : (!(input.encoded.relocations.toList.map (fun relocation => relocation.symbol)).eraseDups.all validName) = true
  · simp only [h4, ite_true]
    rfl
  simp only [h4, ite_false, Bool.false_eq_true]
  by_cases h5 : (input.encoded.relocations.toList.map (fun relocation => relocation.symbol)).eraseDups.contains input.exportName = true
  · simp only [h5, ite_true]
    rfl
  simp only [h5, ite_false, Bool.false_eq_true]
  unfold exportOffsetsK
  simp only [names, ← size_eq_length, Array.getElem?_toList]
  let allNames := input.exportName :: (List.map (fun x => x.fst) input.exports ++ List.map (fun x => x.name) input.rodataExports)
  rw [forIn_list (fun (p : String × BlockId) =>
    if !validName p.1 then (.error .invalidExportName : Except Error (List (String × Nat)))
    else if symbols.contains p.1 || allNames.count p.1 != 1 then
      .error (.duplicateSymbol p.1)
    else match input.encoded.blockOffsets[p.2.toNat]? with
      | none => .error (.missingEntryBlock p.2)
      | some offset =>
        if input.encoded.text.size ≤ offset then .error (.invalidEntryOffset offset input.encoded.text.size)
        else .ok [(p.1, offset)])]
  · cases concatMapK (fun (p : String × BlockId) =>
        if !validName p.1 then (.error .invalidExportName : Except Error (List (String × Nat)))
        else if symbols.contains p.1 || allNames.count p.1 != 1 then
          .error (.duplicateSymbol p.1)
        else match input.encoded.blockOffsets[p.2.toNat]? with
          | none => .error (.missingEntryBlock p.2)
          | some offset =>
            if input.encoded.text.size ≤ offset then .error (.invalidEntryOffset offset input.encoded.text.size)
            else .ok [(p.1, offset)]) input.exports with
    | error e => rfl
    | ok exports =>
      simp only [Except.map, bind, Except.bind, List.nil_append]
      cases hro : input.rodata with
      | none =>
        simp only []
        rw [forIn_noRodata (fun _ => rfl)]
        cases checkNoRodataExportsK input.rodataExports with
        | error e => rfl
        | ok _ =>
          simp only []
          rw [← symbolBytes_eq']
          cases symbolBytes input.encoded entryOffset input.exportName exports [] symbols
              (buildStringTable (allNames ++ symbols)) with
          | error e => rfl
          | ok symbolTable =>
            simp only []
            rw [← relocationBytes_eq']
            cases relocationBytes input.encoded (3 + exports.length) symbols with
            | error e => rfl
            | ok relocations =>
              simp only [requireOffset_eq, sectionNames_eq]
              cases requireOffsetK (buildStringTableK sectionNamesK) ".text" with
              | error e => rfl
              | ok textName =>
              cases requireOffsetK (buildStringTableK sectionNamesK) ".rela.text" with
              | error e => rfl
              | ok relocationName =>
              cases requireOffsetK (buildStringTableK sectionNamesK) ".note.ixcc" with
              | error e => rfl
              | ok noteSectionName =>
              cases requireOffsetK (buildStringTableK sectionNamesK) ".symtab" with
              | error e => rfl
              | ok symbolName =>
              cases requireOffsetK (buildStringTableK sectionNamesK) ".strtab" with
              | error e => rfl
              | ok stringName =>
              cases requireOffsetK (buildStringTableK sectionNamesK) ".note.GNU-stack" with
              | error e => rfl
              | ok stackNoteName =>
              cases requireOffsetK (buildStringTableK sectionNamesK) ".shstrtab" with
              | error e => rfl
              | ok sectionStringName =>
              simp only [Except.map, pure, Except.pure, padTo_toList, ByteArray.toList_data_append, elfHeader_toList,
                sectionHeader_toList, nullSectionHeader, zeros_toList, provenanceNote_toList,
                (buildStringTable_eq _).1, size_eq_length]
      | some rodataBytes =>
        simp only []
        rw [forIn_checkRodata rodataBytes.size symbols allNames (fun rs => by
          by_cases c1 : (!validName rs.name) = true
          · simp only [c1, ite_true]; rfl
          simp only [c1, ite_false, Bool.false_eq_true]
          by_cases c2 : (symbols.contains rs.name || allNames.count rs.name != 1) = true
          · dsimp only [symbols, allNames] at c2 ⊢; simp only [c2, ite_true]; rfl
          dsimp only [symbols, allNames] at c2 ⊢; simp only [c2, ite_false, Bool.false_eq_true]
          by_cases c3 : rodataBytes.size < rs.offset + rs.size
          · simp only [c3, ite_true]; rfl
          · simp only [c3, ite_false]; rfl)]
        cases checkRodataExportsK rodataBytes.size symbols allNames input.rodataExports with
        | error e => rfl
        | ok _ =>
          simp only []
          rw [← symbolBytes_eq']
          cases symbolBytes input.encoded entryOffset input.exportName exports input.rodataExports symbols
              (buildStringTable (allNames ++ symbols)) with
          | error e => rfl
          | ok symbolTable =>
            simp only []
            rw [← relocationBytes_eq']
            cases relocationBytes input.encoded (3 + exports.length + input.rodataExports.length) symbols with
            | error e => rfl
            | ok relocations =>
              simp only [requireOffset_eq, sectionNamesWithRodata_eq]
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".text" with
              | error e => rfl
              | ok textName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".rela.text" with
              | error e => rfl
              | ok relocationName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".note.ixcc" with
              | error e => rfl
              | ok noteSectionName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".symtab" with
              | error e => rfl
              | ok symbolName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".strtab" with
              | error e => rfl
              | ok stringName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".note.GNU-stack" with
              | error e => rfl
              | ok stackNoteName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".rodata" with
              | error e => rfl
              | ok rodataName =>
              cases requireOffsetK (buildStringTableK sectionNamesWithRodataK) ".shstrtab" with
              | error e => rfl
              | ok sectionStringName =>
              simp only [Except.map, pure, Except.pure, padTo_toList, ByteArray.toList_data_append, elfHeader_toList,
                sectionHeader_toList, nullSectionHeader, zeros_toList, provenanceNote_toList,
                (buildStringTable_eq _).1, size_eq_length]
  · intro p acc
    by_cases a : (!validName p.fst) = true
    · simp only [a, ite_true]
      rfl
    simp only [a, ite_false, Bool.false_eq_true]
    by_cases b : (symbols.contains p.fst || List.count p.fst allNames != 1) = true
    · dsimp only [symbols, allNames] at b ⊢
      simp only [b, ite_true]
      rfl
    · dsimp only [symbols, allNames] at b ⊢
      simp only [b, ite_false, Bool.false_eq_true]
      cases input.encoded.blockOffsets[p.snd.toNat]? with
      | none => rfl
      | some offset =>
        by_cases c : input.encoded.text.size ≤ offset
        · simp only [c, ite_true]
          rfl
        · simp only [c, ite_false]
          rfl


/-- `writeChecked` in kernel-evaluable style: the list writer, accepted by
`checkK` (`writeCheckedK_eq`). -/
def writeCheckedK (input : Input) : Except CheckedError (Certified input) := do
  let list ← (writeK input).mapError CheckedError.writer
  let bytes : ByteArray := ⟨⟨list⟩⟩
  if accepted : checkK input bytes = true then
    return ⟨bytes, check_sound ((checkK_eq input bytes).symm.trans accepted)⟩
  else throw .invalidObject

/-- The kernel-style certified object is `writeChecked`'s. -/
theorem writeCheckedK_eq (input : Input) : writeCheckedK input = writeChecked input := by
  unfold writeCheckedK writeChecked
  rw [← writeK_eq]
  cases write input with
  | error e => rfl
  | ok bytes =>
    simp only [Except.map, Except.mapError, bind, Except.bind]
    by_cases accepted : check input bytes = true
    · rw [dite_eq_left (by rw [checkK_eq]; exact accepted), dite_eq_left accepted]
    · rw [dite_eq_right (by rw [checkK_eq]; exact accepted), dite_eq_right accepted]

/-- Compiled code runs the `ByteArray`-backed `writeChecked` in place of `writeCheckedK`. -/
@[csimp] theorem writeCheckedK_csimp : @writeCheckedK = @writeChecked :=
  funext writeCheckedK_eq

/-! ## Parametric `ixir2` provenance note lemmas (avoid kernel-reducing `root.hash`) -/

private theorem provenanceDomainK_len : provenanceDomainK.length = 29 := rfl
private theorem noteNameK_len : noteNameK.length = 5 := rfl

private theorem byteArray_getElem?_append_left (a b : List UInt8) (i : Nat) (hi : i < a.length) :
    (⟨⟨a ++ b⟩⟩ : ByteArray)[i]? = (⟨⟨a⟩⟩ : ByteArray)[i]? := by
  simp only [ELFRead.getElem?_mk, List.getElem?_append_left hi]

private theorem natural_append_left (a b : List UInt8) (off : Nat) :
    ∀ n, off + n ≤ a.length →
      ELFRead.natural ⟨⟨a ++ b⟩⟩ off n = ELFRead.natural ⟨⟨a⟩⟩ off n
  | 0, _ => rfl
  | n + 1, h => by
    unfold ELFRead.natural
    rw [natural_append_left a b off n (by omega),
      byteArray_getElem?_append_left a b (off + n) (by omega)]

theorem provenanceBytesK_ixir2_length (root : Ixon.Address) :
    (Provenance.bytesK (.ixir2 root)).length = 94 := by
  have hL : root.hash.data.toList.length = 64 := root.hash_size
  simp only [Provenance.bytesK, List.length_append, List.length_cons, List.length_nil,
    provenanceDomainK_len, hL]

theorem provenanceNoteK_ixir2_eq (root : Ixon.Address) :
    provenanceNoteK (.ixir2 root) =
      (u32K 5 ++ u32K 94 ++ u32K 0x43495801 ++ padAlignment4K noteNameK) ++
        Provenance.bytesK (.ixir2 root) ++ [0, 0] := by
  unfold provenanceNoteK
  dsimp only
  have hLen := provenanceBytesK_ixir2_length root
  rw [noteNameK_len, hLen]
  unfold padAlignment4K padToK
  rw [hLen]
  simp only [List.append_assoc]
  rfl

theorem provenanceNoteK_ixir2_length (root : Ixon.Address) :
    (provenanceNoteK (.ixir2 root)).length = 116 := by
  rw [provenanceNoteK_ixir2_eq root]
  have hHdr : (u32K 5 ++ u32K 94 ++ u32K 0x43495801 ++ padAlignment4K noteNameK).length = 20 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil, hHdr,
    provenanceBytesK_ixir2_length root]

private def ixir2NoteHdr : List UInt8 :=
  u32K 5 ++ u32K 94 ++ u32K 0x43495801 ++ padAlignment4K noteNameK

private theorem ixir2NoteHdr_checks :
    ixir2NoteHdr.length = 20 ∧
    ELFRead.natural ⟨⟨ixir2NoteHdr⟩⟩ 0 4 = some 5 ∧
    ELFRead.natural ⟨⟨ixir2NoteHdr⟩⟩ 4 4 = some 94 ∧
    ELFRead.natural ⟨⟨ixir2NoteHdr⟩⟩ 8 4 = some 0x43495801 ∧
    (ixir2NoteHdr.drop 12).take 5 = ("IXCC".toUTF8.push 0).data.toList ∧
    (ixir2NoteHdr.drop 17).take 3 = [0, 0, 0] := by
  decide

private theorem byteArray_mk_size (l : List UInt8) : (⟨⟨l⟩⟩ : ByteArray).size = l.length := rfl

theorem noteK_provenanceNoteK_ixir2 (root : Ixon.Address) :
    ELFRead.noteK ⟨⟨provenanceNoteK (.ixir2 root)⟩⟩ =
      some ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨Provenance.bytesK (.ixir2 root)⟩⟩⟩ := by
  have ⟨hHdrLen, hH0, hH4, hH8, hHName, hHPad⟩ := ixir2NoteHdr_checks
  let desc := Provenance.bytesK (.ixir2 root)
  have hNoteEq : provenanceNoteK (.ixir2 root) = ixir2NoteHdr ++ (desc ++ [0, 0]) := by
    rw [provenanceNoteK_ixir2_eq root, List.append_assoc]; rfl
  have hDescLen : desc.length = 94 := provenanceBytesK_ixir2_length root
  have hTotLen : (ixir2NoteHdr ++ (desc ++ [0, 0])).length = 116 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hHdrLen, hDescLen]
  have hN0 : ELFRead.natural ⟨⟨ixir2NoteHdr ++ (desc ++ [0, 0])⟩⟩ 0 4 = some 5 := by
    rw [natural_append_left ixir2NoteHdr _ 0 4 (by omega)]; exact hH0
  have hN4 : ELFRead.natural ⟨⟨ixir2NoteHdr ++ (desc ++ [0, 0])⟩⟩ 4 4 = some 94 := by
    rw [natural_append_left ixir2NoteHdr _ 4 4 (by omega)]; exact hH4
  have hN8 : ELFRead.natural ⟨⟨ixir2NoteHdr ++ (desc ++ [0, 0])⟩⟩ 8 4 = some 0x43495801 := by
    rw [natural_append_left ixir2NoteHdr _ 8 4 (by omega)]; exact hH8
  have hSName : ((ixir2NoteHdr ++ (desc ++ [0, 0])).drop 12).take 5 = ("IXCC".toUTF8.push 0).data.toList := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [hHdrLen])]
    exact hHName
  have hSDesc : ((ixir2NoteHdr ++ (desc ++ [0, 0])).drop 20).take 94 = desc := by
    rw [← hHdrLen, List.drop_left, ← hDescLen, List.take_left]
  have hSNamePad : ((ixir2NoteHdr ++ (desc ++ [0, 0])).drop 17).take 3 = [0, 0, 0] := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [hHdrLen])]
    exact hHPad
  have hSDescPad : ((ixir2NoteHdr ++ (desc ++ [0, 0])).drop 114).take 2 = [0, 0] := by
    have h114 : (ixir2NoteHdr ++ desc).length = 114 := by simp [hHdrLen, hDescLen]
    rw [← List.append_assoc, ← h114, List.drop_left]; rfl
  rw [hNoteEq]
  unfold ELFRead.noteK
  rw [hN0, hN4, hN8]
  simp only [ELFRead.sliceK, ELFRead.sliceL, byteArray_mk_size, hTotLen, ELFRead.aligned4,
    show 12 + 5 ≤ 116 by decide, show 12 + (5 + 3) / 4 * 4 + 94 ≤ 116 by decide,
    show 12 + 5 + ((5 + 3) / 4 * 4 - 5) ≤ 116 by decide,
    show 12 + (5 + 3) / 4 * 4 + 94 + ((94 + 3) / 4 * 4 - 94) ≤ 116 by decide,
    ↓reduceIte,
    show (5 + 3) / 4 * 4 = 8 by decide, show (94 + 3) / 4 * 4 = 96 by decide,
    show 12 + 8 = 20 by decide, show 12 + 5 = 17 by decide, show 8 - 5 = 3 by decide,
    show 20 + 94 = 114 by decide, show 96 - 94 = 2 by decide,
    hSName, hSDesc, hSNamePad, hSDescPad,
    ELFRead.require, Bind.bind, Option.bind, Pure.pure]
  rfl

private def ixir2ProvPfx : List UInt8 := provenanceDomainK ++ [RootKind.ixir2.tag]

private theorem ixir2ProvPfx_checks :
    ixir2ProvPfx.length = 30 ∧
    ixir2ProvPfx.take 28 = "ixcc/x86-object-provenance/1".toUTF8.data.toList ∧
    ELFRead.natural ⟨⟨ixir2ProvPfx⟩⟩ 28 1 = some 0 ∧
    ELFRead.natural ⟨⟨ixir2ProvPfx⟩⟩ 29 1 = some 1 := by
  decide

theorem provenanceK_bytesK_ixir2 (root : Ixon.Address) :
    ELFRead.provenanceK ⟨⟨Provenance.bytesK (.ixir2 root)⟩⟩ = some (.ixir2 root.hash) := by
  have ⟨hPfxLen, hDomPfx, hZeroPfx, hKindPfx⟩ := ixir2ProvPfx_checks
  let bs := root.hash.data.toList
  have hEq : Provenance.bytesK (.ixir2 root) = ixir2ProvPfx ++ bs := rfl
  have hBsLen : bs.length = 64 := root.hash_size
  have hTotLen : (ixir2ProvPfx ++ bs).length = 94 := by simp [hPfxLen, hBsLen]
  have hDom : ((ixir2ProvPfx ++ bs).drop 0).take 28 = "ixcc/x86-object-provenance/1".toUTF8.data.toList := by
    rw [List.drop_zero, List.take_append_of_le_length (by omega)]; exact hDomPfx
  have hZero : ELFRead.natural ⟨⟨ixir2ProvPfx ++ bs⟩⟩ 28 1 = some 0 := by
    rw [natural_append_left ixir2ProvPfx bs 28 1 (by omega)]; exact hZeroPfx
  have hKind : ELFRead.natural ⟨⟨ixir2ProvPfx ++ bs⟩⟩ 29 1 = some 1 := by
    rw [natural_append_left ixir2ProvPfx bs 29 1 (by omega)]; exact hKindPfx
  have hRoot : ((ixir2ProvPfx ++ bs).drop 30).take 64 = bs := by
    rw [← hPfxLen, List.drop_left, ← hBsLen, List.take_length]
  rw [hEq]
  unfold ELFRead.provenanceK
  dsimp only
  have hDomSz : "ixcc/x86-object-provenance/1".toUTF8.size = 28 := rfl
  have hDomEq : (⟨⟨"ixcc/x86-object-provenance/1".toUTF8.data.toList⟩⟩ ==
      "ixcc/x86-object-provenance/1".toUTF8) = true := rfl
  simp only [hDomSz, ELFRead.sliceK, ELFRead.sliceL, byteArray_mk_size, hTotLen,
    show 0 + 28 ≤ 94 by decide, show 28 + 2 + 64 ≤ 94 by decide, ↓reduceIte,
    show 28 + 1 = 29 by decide, show 28 + 2 = 30 by decide,
    hDom, hDomEq, hZero, hKind, hRoot, ELFRead.require, Bind.bind, Option.bind, Pure.pure]
  rfl

/-! ## Linear-time `writeK` evaluators (avoid exponential `padToK` / `alignUp` expansion) -/

/-- Unwrap `ELF.writeK` output (total fallback to `[]` on error), avoiding inline `match`
kernel-reduction blowups in proofs that rewrite `ELF.writeK`. -/
def unwrapWriteK : Except Error (List UInt8) → List UInt8
  | .ok bs => bs
  | .error _ => []

private theorem padToK_step (xs : List UInt8) (n target : Nat)
    (hn : xs.length = n) (hle : n ≤ target) :
    padToK xs target = xs ++ zerosK (target - n) ∧ (padToK xs target).length = target := by
  refine ⟨by simp [padToK, hn], ?_⟩
  simp only [padToK, zerosK, List.length_append, List.length_replicate, hn]
  omega

private theorem leNat_len_eq (count n : Nat) : (Encode.leNat count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ k ih => simp only [Encode.leNat, List.length_cons, ih]

private theorem le_len_eq (count : Nat) (v : UInt64) : (Encode.le count v).length = count :=
  leNat_len_eq count v.toNat

theorem elfHeaderK_length (shOff sc sn : Nat) : (elfHeaderK shOff sc sn).length = 64 := by
  simp only [elfHeaderK, u16K, u32K, u64K, naturalBytesK,
    List.length_append, List.length_cons, List.length_nil, le_len_eq]

private theorem padChain_noRodata
    (hdr text rel note sym str shstr shdrs : List UInt8)
    (tLen rLen nLen symLen strLen shstrLen : Nat)
    (tOff relOff nOff symOff strOff shstrOff shOff : Nat)
    (hHdr : hdr.length = 64)
    (hT : text.length = tLen) (hR : rel.length = rLen) (hN : note.length = nLen)
    (hSym : sym.length = symLen) (hStr : str.length = strLen) (hShstr : shstr.length = shstrLen)
    (h1 : 64 ≤ tOff) (h2 : tOff + tLen ≤ relOff) (h3 : relOff + rLen ≤ nOff)
    (h4 : nOff + nLen ≤ symOff) (h5 : symOff + symLen ≤ strOff)
    (h6 : strOff + strLen ≤ shstrOff) (h7 : shstrOff + shstrLen ≤ shOff) :
    padToK (padToK (padToK (padToK (padToK (padToK (padToK hdr tOff ++ text) relOff ++ rel)
      nOff ++ note) symOff ++ sym) strOff ++ str) shstrOff ++ shstr) shOff ++ shdrs =
    hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str ++ zerosK (shstrOff - (strOff + strLen)) ++ shstr ++
      zerosK (shOff - (shstrOff + shstrLen)) ++ shdrs := by
  have ⟨p1, l1⟩ := padToK_step hdr 64 tOff hHdr h1
  rw [p1]
  have l1' : (hdr ++ zerosK (tOff - 64) ++ text).length = tOff + tLen := by
    rw [List.length_append, ← p1, l1, hT]
  have ⟨p2, l2⟩ := padToK_step _ (tOff + tLen) relOff l1' h2
  rw [p2]
  have l2' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel).length = relOff + rLen := by
    rw [List.length_append, ← p2, l2, hR]
  have ⟨p3, l3⟩ := padToK_step _ (relOff + rLen) nOff l2' h3
  rw [p3]
  have l3' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note).length = nOff + nLen := by
    rw [List.length_append, ← p3, l3, hN]
  have ⟨p4, l4⟩ := padToK_step _ (nOff + nLen) symOff l3' h4
  rw [p4]
  have l4' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym).length = symOff + symLen := by
    rw [List.length_append, ← p4, l4, hSym]
  have ⟨p5, l5⟩ := padToK_step _ (symOff + symLen) strOff l4' h5
  rw [p5]
  have l5' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str).length = strOff + strLen := by
    rw [List.length_append, ← p5, l5, hStr]
  have ⟨p6, l6⟩ := padToK_step _ (strOff + strLen) shstrOff l5' h6
  rw [p6]
  have l6' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str ++ zerosK (shstrOff - (strOff + strLen)) ++ shstr).length = shstrOff + shstrLen := by
    rw [List.length_append, ← p6, l6, hShstr]
  have ⟨p7, _⟩ := padToK_step _ (shstrOff + shstrLen) shOff l6' h7
  rw [p7]

private theorem padChain_rodata
    (hdr text rel note sym str ro shstr shdrs : List UInt8)
    (tLen rLen nLen symLen strLen roLen shstrLen : Nat)
    (tOff relOff nOff symOff strOff roOff shstrOff shOff : Nat)
    (hHdr : hdr.length = 64)
    (hT : text.length = tLen) (hR : rel.length = rLen) (hN : note.length = nLen)
    (hSym : sym.length = symLen) (hStr : str.length = strLen)
    (hRo : ro.length = roLen) (hShstr : shstr.length = shstrLen)
    (h1 : 64 ≤ tOff) (h2 : tOff + tLen ≤ relOff) (h3 : relOff + rLen ≤ nOff)
    (h4 : nOff + nLen ≤ symOff) (h5 : symOff + symLen ≤ strOff)
    (h6 : strOff + strLen ≤ roOff) (h7 : roOff + roLen ≤ shstrOff)
    (h8 : shstrOff + shstrLen ≤ shOff) :
    padToK (padToK (padToK (padToK (padToK (padToK (padToK (padToK hdr tOff ++ text) relOff ++ rel)
      nOff ++ note) symOff ++ sym) strOff ++ str) roOff ++ ro) shstrOff ++ shstr) shOff ++ shdrs =
    hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str ++ zerosK (roOff - (strOff + strLen)) ++ ro ++
      zerosK (shstrOff - (roOff + roLen)) ++ shstr ++
      zerosK (shOff - (shstrOff + shstrLen)) ++ shdrs := by
  have ⟨p1, l1⟩ := padToK_step hdr 64 tOff hHdr h1
  rw [p1]
  have l1' : (hdr ++ zerosK (tOff - 64) ++ text).length = tOff + tLen := by
    rw [List.length_append, ← p1, l1, hT]
  have ⟨p2, l2⟩ := padToK_step _ (tOff + tLen) relOff l1' h2
  rw [p2]
  have l2' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel).length = relOff + rLen := by
    rw [List.length_append, ← p2, l2, hR]
  have ⟨p3, l3⟩ := padToK_step _ (relOff + rLen) nOff l2' h3
  rw [p3]
  have l3' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note).length = nOff + nLen := by
    rw [List.length_append, ← p3, l3, hN]
  have ⟨p4, l4⟩ := padToK_step _ (nOff + nLen) symOff l3' h4
  rw [p4]
  have l4' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym).length = symOff + symLen := by
    rw [List.length_append, ← p4, l4, hSym]
  have ⟨p5, l5⟩ := padToK_step _ (symOff + symLen) strOff l4' h5
  rw [p5]
  have l5' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str).length = strOff + strLen := by
    rw [List.length_append, ← p5, l5, hStr]
  have ⟨p6, l6⟩ := padToK_step _ (strOff + strLen) roOff l5' h6
  rw [p6]
  have l6' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str ++ zerosK (roOff - (strOff + strLen)) ++ ro).length = roOff + roLen := by
    rw [List.length_append, ← p6, l6, hRo]
  have ⟨p7, l7⟩ := padToK_step _ (roOff + roLen) shstrOff l6' h7
  rw [p7]
  have l7' : (hdr ++ zerosK (tOff - 64) ++ text ++ zerosK (relOff - (tOff + tLen)) ++ rel ++
      zerosK (nOff - (relOff + rLen)) ++ note ++ zerosK (symOff - (nOff + nLen)) ++ sym ++
      zerosK (strOff - (symOff + symLen)) ++ str ++ zerosK (roOff - (strOff + strLen)) ++ ro ++
      zerosK (shstrOff - (roOff + roLen)) ++ shstr).length = shstrOff + shstrLen := by
    rw [List.length_append, ← p7, l7, hShstr]
  have ⟨p8, _⟩ := padToK_step _ (shstrOff + shstrLen) shOff l7' h8
  rw [p8]

/-- Linear-time specialization of `writeK` for zero-relocation objects without `.rodata`. -/
theorem writeK_noRodata_noReloc_eq (input : Input)
    (tLen entryOff nLen symLen strLen shstrLen : Nat)
    (tOff relOff nOff symOff strOff shstrOff shOff : Nat)
    (exports : List (String × Nat))
    (strings sectionStrings : StringTableK)
    (symtab : List UInt8)
    (nText nRel nNote nSym nStr nStack nShstr : Nat)
    (hRelocs : input.encoded.relocations = #[])
    (hRo : input.rodata = none)
    (hRoExps : input.rodataExports = [])
    (hValidName : validNameK input.exportName = true)
    (hEntry : input.encoded.blockOffsets.toList[input.entryBlock.toNat]? = some entryOff)
    (hTxLen : input.encoded.text.data.toList.length = tLen)
    (hEntryLt : entryOff < tLen)
    (hExpOff : exportOffsetsK input.encoded []
      (input.exportName :: input.exports.map (·.1)) input.exports = .ok exports)
    (hStrings : buildStringTableK (input.exportName :: input.exports.map (·.1)) = strings)
    (hSymtab : symbolBytesK tLen entryOff input.exportName exports [] [] strings = .ok symtab)
    (hShstrings : buildStringTableK sectionNamesK = sectionStrings)
    (hNoteLen : (provenanceNoteK input.provenance).length = nLen)
    (hSymLen : symtab.length = symLen)
    (hStrLen : strings.bytes.length = strLen)
    (hShstrLen : sectionStrings.bytes.length = shstrLen)
    (htOff : alignUp16 64 = tOff)
    (hrelOff : alignUp8 (tOff + tLen) = relOff)
    (hnOff : alignUp4 (relOff + 0) = nOff)
    (hsymOff : alignUp8 (nOff + nLen) = symOff)
    (hstrOff : symOff + symLen = strOff)
    (hshstrOff : strOff + strLen = shstrOff)
    (hshOff : alignUp8 (shstrOff + shstrLen) = shOff)
    (hLe1 : 64 ≤ tOff) (hLe2 : tOff + tLen ≤ relOff) (hLe3 : relOff ≤ nOff)
    (hLe4 : nOff + nLen ≤ symOff) (hLe5 : symOff + symLen ≤ strOff)
    (hLe6 : strOff + strLen ≤ shstrOff) (hLe7 : shstrOff + shstrLen ≤ shOff)
    (ho1 : requireOffsetK sectionStrings ".text" = .ok nText)
    (ho2 : requireOffsetK sectionStrings ".rela.text" = .ok nRel)
    (ho3 : requireOffsetK sectionStrings ".note.ixcc" = .ok nNote)
    (ho4 : requireOffsetK sectionStrings ".symtab" = .ok nSym)
    (ho5 : requireOffsetK sectionStrings ".strtab" = .ok nStr)
    (ho6 : requireOffsetK sectionStrings ".note.GNU-stack" = .ok nStack)
    (ho7 : requireOffsetK sectionStrings ".shstrtab" = .ok nShstr) :
    writeK input = .ok (
      elfHeaderK shOff 8 7 ++
      zerosK (tOff - 64) ++ input.encoded.text.data.toList ++
      zerosK (relOff - (tOff + tLen)) ++
      zerosK (nOff - relOff) ++ provenanceNoteK input.provenance ++
      zerosK (symOff - (nOff + nLen)) ++ symtab ++
      zerosK (strOff - (symOff + symLen)) ++ strings.bytes ++
      zerosK (shstrOff - (strOff + strLen)) ++ sectionStrings.bytes ++
      zerosK (shOff - (shstrOff + shstrLen)) ++
      (zerosK 64 ++
        sectionHeaderK { name := nText, sectionType := 1, flags := 0x6, offset := tOff, size := tLen, alignment := 16 } ++
        sectionHeaderK { name := nRel, sectionType := 4, offset := relOff, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
        sectionHeaderK { name := nNote, sectionType := 7, offset := nOff, size := nLen, alignment := 4 } ++
        sectionHeaderK { name := nSym, sectionType := 2, offset := symOff, size := symLen, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
        sectionHeaderK { name := nStr, sectionType := 3, offset := strOff, size := strLen, alignment := 1 } ++
        sectionHeaderK { name := nStack, sectionType := 1, offset := shstrOff, size := 0, alignment := 1 } ++
        sectionHeaderK { name := nShstr, sectionType := 3, offset := shstrOff, size := shstrLen, alignment := 1 })) := by
  have hNotLe : ¬ (tLen ≤ entryOff) := by omega
  have hRel0 : relocationBytesK tLen (3 + exports.length) [] [] = .ok [] := rfl
  have hCheckNoRo : checkNoRodataExportsK [] = .ok () := rfl
  have hEmpArr : (#[] : Array Encode.Relocation).toList = [] := rfl
  unfold writeK
  simp only [hValidName, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hEntry, hTxLen, hNotLe, hRelocs, hEmpArr, List.map_nil, List.eraseDups_nil,
    List.all_nil, List.contains_nil, hRoExps, List.append_nil, hRo,
    hExpOff, hCheckNoRo, hStrings, hSymtab, hRel0, hShstrings,
    hNoteLen, hSymLen, hStrLen, hShstrLen, List.length_nil,
    htOff, hrelOff, hnOff, hsymOff, hstrOff, hshstrOff, hshOff,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hChain := padChain_noRodata
    (elfHeaderK shOff 8 7) input.encoded.text.data.toList [] (provenanceNoteK input.provenance)
    symtab strings.bytes sectionStrings.bytes
    (zerosK 64 ++
      sectionHeaderK { name := nText, sectionType := 1, flags := 0x6, offset := tOff, size := tLen, alignment := 16 } ++
      sectionHeaderK { name := nRel, sectionType := 4, offset := relOff, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
      sectionHeaderK { name := nNote, sectionType := 7, offset := nOff, size := nLen, alignment := 4 } ++
      sectionHeaderK { name := nSym, sectionType := 2, offset := symOff, size := symLen, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
      sectionHeaderK { name := nStr, sectionType := 3, offset := strOff, size := strLen, alignment := 1 } ++
      sectionHeaderK { name := nStack, sectionType := 1, offset := shstrOff, size := 0, alignment := 1 } ++
      sectionHeaderK { name := nShstr, sectionType := 3, offset := shstrOff, size := shstrLen, alignment := 1 })
    tLen 0 nLen symLen strLen shstrLen tOff relOff nOff symOff strOff shstrOff shOff
    (elfHeaderK_length shOff 8 7) hTxLen rfl hNoteLen hSymLen hStrLen hShstrLen
    hLe1 hLe2 (by omega) hLe4 hLe5 hLe6 hLe7
  simpa only [Nat.add_zero, List.append_nil, hstrOff, hshstrOff] using congrArg Except.ok hChain

/-- Linear-time specialization of `writeK` for zero-relocation objects with `.rodata`. -/
theorem writeK_rodata_noReloc_eq (input : Input) (roBytes : ByteArray)
    (tLen roLen entryOff nLen symLen strLen shstrLen : Nat)
    (tOff relOff nOff symOff strOff stackOff roOff shstrOff shOff : Nat)
    (exports : List (String × Nat))
    (strings sectionStrings : StringTableK)
    (symtab : List UInt8)
    (nText nRel nNote nSym nStr nStack nRo nShstr : Nat)
    (hRelocs : input.encoded.relocations = #[])
    (hRo : input.rodata = some roBytes)
    (hValidName : validNameK input.exportName = true)
    (hEntry : input.encoded.blockOffsets.toList[input.entryBlock.toNat]? = some entryOff)
    (hTxLen : input.encoded.text.data.toList.length = tLen)
    (hRoLen : roBytes.data.toList.length = roLen)
    (hEntryLt : entryOff < tLen)
    (hExpOff : exportOffsetsK input.encoded []
      (input.exportName :: (input.exports.map (·.1) ++ input.rodataExports.map (·.name)))
      input.exports = .ok exports)
    (hCheckRo : checkRodataExportsK roLen []
      (input.exportName :: (input.exports.map (·.1) ++ input.rodataExports.map (·.name)))
      input.rodataExports = .ok ())
    (hStrings : buildStringTableK
      (input.exportName :: (input.exports.map (·.1) ++ input.rodataExports.map (·.name))) = strings)
    (hSymtab : symbolBytesK tLen entryOff input.exportName exports input.rodataExports [] strings = .ok symtab)
    (hShstrings : buildStringTableK sectionNamesWithRodataK = sectionStrings)
    (hNoteLen : (provenanceNoteK input.provenance).length = nLen)
    (hSymLen : symtab.length = symLen)
    (hStrLen : strings.bytes.length = strLen)
    (hShstrLen : sectionStrings.bytes.length = shstrLen)
    (htOff : alignUp16 64 = tOff)
    (hrelOff : alignUp8 (tOff + tLen) = relOff)
    (hnOff : alignUp4 (relOff + 0) = nOff)
    (hsymOff : alignUp8 (nOff + nLen) = symOff)
    (hstrOff : symOff + symLen = strOff)
    (hstackOff : strOff + strLen = stackOff)
    (hroOff : alignUp8 stackOff = roOff)
    (hshstrOff : roOff + roLen = shstrOff)
    (hshOff : alignUp8 (shstrOff + shstrLen) = shOff)
    (hLe1 : 64 ≤ tOff) (hLe2 : tOff + tLen ≤ relOff) (hLe3 : relOff ≤ nOff)
    (hLe4 : nOff + nLen ≤ symOff) (hLe5 : symOff + symLen ≤ strOff)
    (hLe6 : strOff + strLen ≤ roOff) (hLe7 : roOff + roLen ≤ shstrOff)
    (hLe8 : shstrOff + shstrLen ≤ shOff)
    (ho1 : requireOffsetK sectionStrings ".text" = .ok nText)
    (ho2 : requireOffsetK sectionStrings ".rela.text" = .ok nRel)
    (ho3 : requireOffsetK sectionStrings ".note.ixcc" = .ok nNote)
    (ho4 : requireOffsetK sectionStrings ".symtab" = .ok nSym)
    (ho5 : requireOffsetK sectionStrings ".strtab" = .ok nStr)
    (ho6 : requireOffsetK sectionStrings ".note.GNU-stack" = .ok nStack)
    (ho7 : requireOffsetK sectionStrings ".rodata" = .ok nRo)
    (ho8 : requireOffsetK sectionStrings ".shstrtab" = .ok nShstr) :
    writeK input = .ok (
      elfHeaderK shOff 9 8 ++
      zerosK (tOff - 64) ++ input.encoded.text.data.toList ++
      zerosK (relOff - (tOff + tLen)) ++
      zerosK (nOff - relOff) ++ provenanceNoteK input.provenance ++
      zerosK (symOff - (nOff + nLen)) ++ symtab ++
      zerosK (strOff - (symOff + symLen)) ++ strings.bytes ++
      zerosK (roOff - (strOff + strLen)) ++ roBytes.data.toList ++
      zerosK (shstrOff - (roOff + roLen)) ++ sectionStrings.bytes ++
      zerosK (shOff - (shstrOff + shstrLen)) ++
      (zerosK 64 ++
        sectionHeaderK { name := nText, sectionType := 1, flags := 0x6, offset := tOff, size := tLen, alignment := 16 } ++
        sectionHeaderK { name := nRel, sectionType := 4, offset := relOff, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
        sectionHeaderK { name := nNote, sectionType := 7, offset := nOff, size := nLen, alignment := 4 } ++
        sectionHeaderK { name := nSym, sectionType := 2, offset := symOff, size := symLen, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
        sectionHeaderK { name := nStr, sectionType := 3, offset := strOff, size := strLen, alignment := 1 } ++
        sectionHeaderK { name := nStack, sectionType := 1, offset := stackOff, size := 0, alignment := 1 } ++
        sectionHeaderK { name := nRo, sectionType := 1, flags := 0x2, offset := roOff, size := roLen, alignment := 8 } ++
        sectionHeaderK { name := nShstr, sectionType := 3, offset := shstrOff, size := shstrLen, alignment := 1 })) := by
  have hNotLe : ¬ (tLen ≤ entryOff) := by omega
  have hRel0 : relocationBytesK tLen (3 + exports.length + input.rodataExports.length) [] [] = .ok [] := rfl
  have hEmpArr : (#[] : Array Encode.Relocation).toList = [] := rfl
  unfold writeK
  simp only [hValidName, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hEntry, hTxLen, hNotLe, hRelocs, hEmpArr, List.map_nil, List.eraseDups_nil,
    List.all_nil, List.contains_nil, List.append_nil, hRo, hRoLen,
    hExpOff, hCheckRo, hStrings, hSymtab, hRel0, hShstrings,
    hNoteLen, hSymLen, hStrLen, hShstrLen, List.length_nil,
    htOff, hrelOff, hnOff, hsymOff, hstrOff, hstackOff, hroOff, hshstrOff, hshOff,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hChain := padChain_rodata
    (elfHeaderK shOff 9 8) input.encoded.text.data.toList [] (provenanceNoteK input.provenance)
    symtab strings.bytes roBytes.data.toList sectionStrings.bytes
    (zerosK 64 ++
      sectionHeaderK { name := nText, sectionType := 1, flags := 0x6, offset := tOff, size := tLen, alignment := 16 } ++
      sectionHeaderK { name := nRel, sectionType := 4, offset := relOff, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
      sectionHeaderK { name := nNote, sectionType := 7, offset := nOff, size := nLen, alignment := 4 } ++
      sectionHeaderK { name := nSym, sectionType := 2, offset := symOff, size := symLen, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
      sectionHeaderK { name := nStr, sectionType := 3, offset := strOff, size := strLen, alignment := 1 } ++
      sectionHeaderK { name := nStack, sectionType := 1, offset := stackOff, size := 0, alignment := 1 } ++
      sectionHeaderK { name := nRo, sectionType := 1, flags := 0x2, offset := roOff, size := roLen, alignment := 8 } ++
      sectionHeaderK { name := nShstr, sectionType := 3, offset := shstrOff, size := shstrLen, alignment := 1 })
    tLen 0 nLen symLen strLen roLen shstrLen tOff relOff nOff symOff strOff roOff shstrOff shOff
    (elfHeaderK_length shOff 9 8) hTxLen rfl hNoteLen hSymLen hStrLen hRoLen hShstrLen
    hLe1 hLe2 (by omega) hLe4 hLe5 hLe6 hLe7 hLe8
  simpa only [Nat.add_zero, List.append_nil, hstrOff, hstackOff, hshstrOff] using congrArg Except.ok hChain

end IxCC.X86.ELF
