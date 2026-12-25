import IxCC.X86.ELFValidate
import IxCC.Ixon.PureHash

/-! PC32 relocation application, complete-text revalidation, and certified
multi-object modular ELF64 linking (`linkObjects`). Symbols are mathematical
positions relative to the text base, so negative positions are allowed. -/

namespace IxCC.X86.ELFLink

attribute [local simp] pure Except.pure Functor.map Except.map bind Except.bind

abbrev Symbols := String → Option Int

def pc32 (symbol addend : Int) (position : Nat) : Int := symbol + addend - position

theorem pc32_absolute (base symbol addend : Int) (position : Nat) :
    (base + symbol) + addend - (base + position) = pc32 symbol addend position := by
  unfold pc32
  omega

theorem pc32_call (symbol : Int) (instructionOffset : Nat) :
    pc32 symbol (-4) (instructionOffset + 1) = symbol - (instructionOffset + 5 : Nat) := by
  unfold pc32
  omega

/-- A concrete trace of the actual four-byte patcher, using ELF's S+A-P
rule and rejecting signed overflow. Surrounding-byte preservation follows
from the existing `Encode.patchSigned32_splice` law at each application. -/
inductive Applied (symbols : Symbols) : List ELFRead.Relocation → ByteArray → ByteArray → Prop where
  | nil (text : ByteArray) : Applied symbols [] text text
  | cons {relocation : ELFRead.Relocation} {rest : List ELFRead.Relocation} {before middle after : ByteArray}
      (name : String) (nameBytes : name.toUTF8 = relocation.symbolName) (target : Int)
      (resolved : symbols name = some target) (kind : relocation.relocationType = 2)
      (fits : Encode.fitsSigned32 (pc32 target relocation.addend relocation.offset) = true)
      (patched : Encode.patchSigned32 before relocation.offset (pc32 target relocation.addend relocation.offset) = .ok middle)
      (remaining : Applied symbols rest middle after) : Applied symbols (relocation :: rest) before after

structure Application (symbols : Symbols) (relocations : List ELFRead.Relocation) (before : ByteArray) where
  text : ByteArray
  applied : Applied symbols relocations before text

inductive Error where
  | invalidSymbolEncoding
  | missingSymbol (name : String)
  | unsupportedRelocation (kind : Nat)
  | overflow (offset : Nat) (value : Int)
  | patch (error : Encode.Error)
  | invalidObject
  | invalidLinkedStream
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def symbolName (bytes : ByteArray) : Option String := String.fromUTF8? bytes

/-- UTF-8 decoding is checked by round trip before its name is used for
resolution. Thus no malformed byte string can alias a replacement character. -/
def apply (symbols : Symbols) (relocations : List ELFRead.Relocation) (before : ByteArray) :
    Except Error (Application symbols relocations before) :=
  match relocations with
  | [] => .ok ⟨before, .nil before⟩
  | relocation :: rest => do
      let some name := symbolName relocation.symbolName | throw .invalidSymbolEncoding
      if nameBytes : name.toUTF8 = relocation.symbolName then
        if kind : relocation.relocationType = 2 then
          match resolved : symbols name with
          | none => throw (.missingSymbol name)
          | some target =>
              let value := pc32 target relocation.addend relocation.offset
              if fits : Encode.fitsSigned32 value = true then
                match patched : Encode.patchSigned32 before relocation.offset value with
                | .error error => throw (.patch error)
                | .ok middle =>
                    let after ← apply symbols rest middle
                    return ⟨after.text, .cons name nameBytes target resolved kind fits patched after.applied⟩
              else throw (.overflow relocation.offset value)
        else throw (.unsupportedRelocation relocation.relocationType)
      else throw .invalidSymbolEncoding

def targets (symbols : Symbols) : Stream.ExternalTargets := fun intrinsic => symbols (Encode.intrinsicSymbol intrinsic)

theorem _root_.IxCC.X86.ELF.Valid.fields_of_parse {input : ELF.Input} {bytes : ByteArray}
    (valid : ELF.Valid input bytes) {view : ELFRead.View} (parsed : ELFRead.parse bytes = some view) :
    ELF.Fields input bytes view := by
  obtain ⟨original, originalParse, fields⟩ := valid
  rw [parsed] at originalParse
  cases Option.some.inj originalParse
  exact fields

structure Linked (checked : Checked) (input : ELF.Input) (bytes : ByteArray) (symbols : Symbols) where
  view : ELFRead.View
  parsed : ELFRead.parse bytes = some view
  fields : ELF.Fields input bytes view
  output : Encode.Output
  valid : Stream.Valid checked.program output (targets symbols)
  applied : Applied symbols view.relocations.toList input.encoded.text output.text

def resolve (checked : Checked) (input : ELF.Input) (object : ELF.Certified input) (symbols : Symbols) :
    Except Error (Linked checked input object.bytes symbols) := do
  match parsed : ELFRead.parse object.bytes with
  | none => throw .invalidObject
  | some view =>
      let linked ← apply symbols view.relocations.toList input.encoded.text
      let output := { input.encoded with text := linked.text }
      if accepted : Stream.checkIndexed checked.program output (targets symbols) = true then
        return ⟨view, parsed, object.valid.fields_of_parse parsed, output, Stream.checkIndexed_sound accepted, linked.applied⟩
      else throw .invalidLinkedStream

theorem Applied.resolves {symbols : Symbols} {relocations : List ELFRead.Relocation} {before after : ByteArray}
    (applied : Applied symbols relocations before after) :
    ∀ relocation ∈ relocations, ∃ name target, name.toUTF8 = relocation.symbolName ∧ symbols name = some target := by
  induction applied with
  | nil => simp
  | cons name nameBytes target resolved kind fits patched remaining ih =>
      intro relocation member
      rcases List.mem_cons.mp member with equal | member
      · subst relocation
        exact ⟨name, target, nameBytes, resolved⟩
      · exact ih relocation member

def address (base : Word) (relative : Int) : Word := base + ⟨BitVec.ofInt 64 relative⟩

theorem external_resolves (base : Word) (next : Nat) (target : Int)
    (fits : Encode.fitsSigned32 (target - next) = true) :
    ByteEval.relative (base + UInt64.ofNat next) (Stream.externalDisplacement next target) = address base target := by
  apply UInt64.toBitVec_inj.mp
  simp only [ByteEval.relative, Stream.externalDisplacement, UInt64.toBitVec_add,
    UInt64.toBitVec_ofNat', Encode.signExtend32_ofInt _ fits]
  change (base.toBitVec + BitVec.ofInt 64 (next : Int)) + BitVec.ofInt 64 (target - next) =
    base.toBitVec + BitVec.ofInt 64 target
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  congr 2
  omega

/-- A resolved runtime CALL transfers to the named external address and
stores the actual continuation RIP. Execution of that external procedure
still requires the separately ledgered runtime-body/ABI contract. -/
theorem runtime_call_transfer {checked : Checked} {output : Encode.Output} {symbols : Symbols}
    (valid : Stream.Valid checked.program output (targets symbols)) (base : Word) (state : ByteEval.State) (pc : PC)
    (atPC : Stream.AtPC checked.program base pc state.rip) {block : Block} {intrinsic : Intrinsic} {target : Int}
    (found : checked.program.blocks[pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[pc.offset.toNat]? = some (.callRuntime intrinsic))
    (resolved : symbols (Encode.intrinsicSymbol intrinsic) = some target) :
    ByteEval.step output.text base state =
      match state.core.memory.write64? (state.core.readReg .rsp - 8) (state.rip + 5) with
      | .error fault => .error (.memory fault)
      | .ok memory => .ok {
          core := { state.core.setReg .rsp (state.core.readReg .rsp - 8) with memory }
          rip := address base target, flags := state.flags } := by
  have accepted := valid.instruction _ _ found _ _ foundInstruction
  simp only [Stream.instructionMatches, targets, resolved, Bool.and_eq_true, Stream.decodes, beq_iff_eq] at accepted
  have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
  have rip := atPC.offset found (by omega)
  have mapped : Stream.pcOffset? checked.program pc =
      some (Stream.blockOffset checked.program pc.block.toNat + Stream.instructionOffset block pc.offset.toNat) := by
    simp [Stream.pcOffset?, found, show pc.offset.toNat ≤ block.instructions.size by omega]
  rw [Stream.step_decoded rip (Stream.AtPC.small valid.textBound mapped) accepted.2]
  have nextAddress : state.rip + 5 = base + UInt64.ofNat
      (Stream.blockOffset checked.program pc.block.toNat + Stream.instructionOffset block pc.offset.toNat + 5) := by
    simp [rip, UInt64.ofNat_add, UInt64.add_assoc]
  have resolves := external_resolves base _ target accepted.1
  have effect : ByteEval.relative (state.rip + 5)
      (Stream.externalDisplacement (Stream.blockOffset checked.program pc.block.toNat + Stream.instructionOffset block pc.offset.toNat + 5) target) =
      address base target := by rw [nextAddress]; exact resolves
  rw [Encode.execute_call]
  cases state.core.memory.write64? (state.core.readReg .rsp - 8) (state.rip + UInt64.ofNat 5) <;>
    simp [effect]

/-! ## Multi-object modular ELF64 linking (`linkObjects`) -/

/-- Errors reported by multi-object modular ELF64 linking (`linkObjects`). -/
inductive LinkError where
  | emptyObjects
  | unreadableObject (unitIndex : Nat)
  | invalidSymbolEncoding (unitIndex : Nat)
  | invalidSymbolBounds (unitIndex : Nat) (name : String) (offset textSize : Nat)
  | duplicateSymbol (name : String)
  | invalidRodataSymbol (unitIndex : Nat) (name : String) (offset size rodataSize : Nat)
  | conflictingRodataSymbol (name : String)
  | invalidRelocationBounds (unitIndex : Nat) (offset textSize : Nat)
  | overlappingRelocation (offset1 offset2 : Nat)
  | apply (error : Error)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def LinkError.render : LinkError → String
  | .emptyObjects => "cannot link an empty object list"
  | .unreadableObject i => s!"object unit {i} is not a valid IxCC ELF64 relocatable object"
  | .invalidSymbolEncoding i => s!"object unit {i} contains a symbol with invalid UTF-8 encoding"
  | .invalidSymbolBounds i n off sz =>
      s!"object unit {i} symbol {n} offset {off} exceeds .text size {sz}"
  | .duplicateSymbol n => s!"duplicate global .text symbol {n} across linked objects"
  | .invalidRodataSymbol i n off sz roSz =>
      s!"object unit {i} .rodata symbol {n} [{off}, {off + sz}) exceeds .rodata size {roSz}"
  | .conflictingRodataSymbol n => s!"conflicting .rodata symbol {n} across linked objects"
  | .invalidRelocationBounds i off sz =>
      s!"object unit {i} relocation at offset {off} exceeds .text size {sz}"
  | .overlappingRelocation o1 o2 =>
      s!"overlapping 4-byte R_X86_64_PC32 relocation windows at offsets {o1} and {o2}"
  | .apply .invalidSymbolEncoding => "relocation symbol has invalid UTF-8 encoding"
  | .apply (.missingSymbol n) => s!"unresolved external symbol {n}"
  | .apply (.unsupportedRelocation k) => s!"unsupported ELF relocation type {k} (expected R_X86_64_PC32 = 2)"
  | .apply (.overflow off val) => s!"R_X86_64_PC32 displacement {val} at offset {off} overflows int32"
  | .apply (.patch e) => s!"relocation patch failed: {reprStr e}"
  | .apply .invalidObject => "invalid object during relocation application"
  | .apply .invalidLinkedStream => "linked instruction stream failed validation"

/-- Pad `.text` up to `alignment` bytes with x86-64 `int3` (`0xCC`) trap bytes so
inter-unit alignment gaps fail closed if jumped into and disassemble cleanly with
zero `(bad)` instructions. -/
def padTextAlign (bytes : ByteArray) (alignment : Nat := 16) : ByteArray :=
  let target := ELF.alignUp bytes.size alignment
  bytes ++ ByteArray.mk (Array.replicate (target - bytes.size) 0xCC)

/-- Shift a unit-local relocation offset by the unit's merged `.text` base. -/
def shiftRelocation (base : Nat) (r : ELFRead.Relocation) : ELFRead.Relocation :=
  { r with offset := base + r.offset }

/-- Whether two 4-byte relocation patch windows `[a, a+4)` and `[b, b+4)` are disjoint. -/
def windowDisjoint (a b : Nat) : Bool :=
  decide (a + 4 ≤ b) || decide (b + 4 ≤ a)

/-- Pairwise disjointness of all 4-byte relocation windows in a relocation list. -/
def RelocsDisjoint : List ELFRead.Relocation → Prop
  | [] => True
  | r :: rs =>
      (∀ r' ∈ rs, r.offset + 4 ≤ r'.offset ∨ r'.offset + 4 ≤ r.offset) ∧
      RelocsDisjoint rs

/-- Decidable fail-closed checker for `RelocsDisjoint`. -/
def checkRelocsDisjoint : List ELFRead.Relocation → Except (Nat × Nat) Unit
  | [] => .ok ()
  | r :: rs =>
      match rs.find? fun r' => !windowDisjoint r.offset r'.offset with
      | some r' => .error (r.offset, r'.offset)
      | none => checkRelocsDisjoint rs

theorem checkRelocsDisjoint_sound :
    ∀ {rs : List ELFRead.Relocation}, checkRelocsDisjoint rs = .ok () → RelocsDisjoint rs
  | [], _ => trivial
  | r :: rs, h => by
      unfold checkRelocsDisjoint at h
      cases hfind : rs.find? (fun r' => !windowDisjoint r.offset r'.offset) with
      | some r' => simp [hfind] at h
      | none =>
          simp only [hfind] at h
          refine ⟨?_, checkRelocsDisjoint_sound h⟩
          intro r' hr'
          have hfalse := List.find?_eq_none.mp hfind r' hr'
          simp only [windowDisjoint, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true,
            decide_eq_true_eq] at hfalse
          exact hfalse

/-- Extract the raw 64-byte `B2M16` root hash from a parsed provenance record. -/
def provenanceRootBytes : ELFRead.Provenance → ByteArray
  | .ixir1Policy root _ _ => root
  | .ixir2 root => root

/-- Domain separator for multi-object linked provenance digests. -/
def linkedProvenanceDomain : ByteArray :=
  "ixcc/x86-linked-provenance/1".toUTF8 ++ Encode.byte 0

/-- Deterministic 64-byte `B2M16` provenance root cryptographically committing to
every linked `.o` unit's provenance root, raw `.text`, and optional `.rodata`
in exact unit order. -/
def linkedProvenanceRoot (views : List ELFRead.View) : Ixon.Address :=
  let payload := views.foldl (init := linkedProvenanceDomain ++ ELF.u32 views.length) fun acc v =>
    let ro := v.rodata.getD ByteArray.empty
    acc ++ provenanceRootBytes v.provenance ++
      (Ixon.Address.b2m16Pure v.text).hash ++
      (Ixon.Address.b2m16Pure ro).hash
  Ixon.Address.b2m16Pure payload

/-- Serialized `.note.ixcc` section for a linked multi-object unit (`PT_NOTE`). -/
def linkedProvenanceNote (views : List ELFRead.View) : ByteArray :=
  ELF.provenanceNote (.ixir2 (linkedProvenanceRoot views))

/-- Convert a global `.text` symbol table `(name, mergedOffset)` into `ELFLink.Symbols`. -/
def lookupSymbol (table : List (String × Nat)) : Symbols :=
  fun name => (table.lookup name).map Int.ofNat

/-- Certified output of linking one or more relocatable `.o` objects via `linkObjects`:
merged 16-byte-aligned `.text` with all cross-unit `R_X86_64_PC32` relocations resolved,
deduplicated 8-byte-aligned `.rodata`, global symbol tables, `B2M16` provenance note,
and formal `RelocsDisjoint` + `Applied` witnesses. -/
structure LinkedUnit where
  unitCount : Nat
  rawText : ByteArray
  mergedText : ByteArray
  unitTextBases : List Nat
  relocations : List ELFRead.Relocation
  symbols : List (String × Nat)
  rodata : Option ByteArray
  rodataSymbols : List ELF.RodataSymbol
  unitRodataBases : List (Option Nat)
  rodataDedupSaved : Nat
  provenanceRoot : Ixon.Address
  note : ByteArray
  relocsDisjoint : RelocsDisjoint relocations
  applied : Applied (lookupSymbol symbols) relocations rawText mergedText

/-- Parse all input objects in order, returning parsed views or the first failing unit index. -/
private def parseObjectsAux (idx : Nat) : List ByteArray → Except LinkError (List ELFRead.View)
  | [] => .ok []
  | obj :: rest => do
      let some view := ELFRead.parse obj | throw (.unreadableObject idx)
      let views ← parseObjectsAux (idx + 1) rest
      return view :: views

/-- Link a non-empty list of relocatable ELF64 `.o` objects into one `LinkedUnit`:
1. Independently parses every `.o` unit via `ELFRead.parse`;
2. Concatenates `.text` sections with 16-byte `0xCC` alignment and builds the global
   `.text` symbol table (rejecting malformed UTF-8, out-of-bounds offsets, and duplicate definitions);
3. Deduplicates identical non-empty `.rodata` chunks at 8-byte alignment and merges `.rodata`
   object symbols (rejecting out-of-bounds or conflicting byte definitions);
4. Shifts all `R_X86_64_PC32` relocations by their unit's `.text` base, verifies bounds and
   pairwise-disjoint 4-byte patch windows, and resolves every relocation via `ELFLink.apply`;
5. Computes a deterministic `B2M16` provenance note over all linked units. -/
def linkObjects (objects : List ByteArray) : Except LinkError LinkedUnit := do
  if objects.isEmpty then throw .emptyObjects
  let views ← parseObjectsAux 0 objects
  let mut rawText := ByteArray.empty
  let mut unitTextBases : List Nat := []
  let mut symbols : List (String × Nat) := []
  let mut relocations : List ELFRead.Relocation := []
  let mut mergedRodata := ByteArray.empty
  let mut placedRodata : List (ByteArray × Nat) := []
  let mut unitRodataBases : List (Option Nat) := []
  let mut rodataSymbols : List ELF.RodataSymbol := []
  let mut rodataDedupSaved : Nat := 0
  let mut unitIdx : Nat := 0
  for view in views do
    -- Place unit `.text` at 16-byte alignment (padded with `0xCC` `int3` traps).
    let textBase := if unitIdx == 0 then 0 else ELF.alignUp rawText.size 16
    if unitIdx != 0 then
      rawText := padTextAlign rawText 16
    unitTextBases := unitTextBases ++ [textBase]
    rawText := rawText ++ view.text
    -- Collect global defined `.text` function symbols (`STT_FUNC`, section 1).
    for sym in view.symbols do
      if sym.info == 0x12 && sym.other == 0 && sym.sectionIndex == 1 then
        let some name := symbolName sym.name | throw (.invalidSymbolEncoding unitIdx)
        if name.isEmpty || name.toUTF8 != sym.name then
          throw (.invalidSymbolEncoding unitIdx)
        if view.text.size ≤ sym.value then
          throw (.invalidSymbolBounds unitIdx name sym.value view.text.size)
        if (symbols.lookup name).isSome then
          throw (.duplicateSymbol name)
        symbols := symbols ++ [(name, textBase + sym.value)]
    -- Collect unit relocations shifted into merged `.text`, checking unit-local bounds.
    for rel in view.relocations do
      if view.text.size < rel.offset + 4 then
        throw (.invalidRelocationBounds unitIdx rel.offset view.text.size)
      relocations := relocations ++ [shiftRelocation textBase rel]
    -- Deduplicate and merge optional `.rodata` section (8-byte aligned).
    match view.rodata with
    | none =>
        unitRodataBases := unitRodataBases ++ [none]
        for sym in view.symbols do
          if sym.info == 0x11 && sym.other == 0 && sym.sectionIndex == 7 then
            let some name := symbolName sym.name | throw (.invalidSymbolEncoding unitIdx)
            throw (.invalidRodataSymbol unitIdx name sym.value sym.size 0)
    | some ro =>
        if ro.size == 0 then
          unitRodataBases := unitRodataBases ++ [none]
          for sym in view.symbols do
            if sym.info == 0x11 && sym.other == 0 && sym.sectionIndex == 7 then
              let some name := symbolName sym.name | throw (.invalidSymbolEncoding unitIdx)
              throw (.invalidRodataSymbol unitIdx name sym.value sym.size 0)
        else
          let roBase ← match placedRodata.find? (fun (chunk, _) => chunk == ro) with
            | some (_, existingOff) =>
                rodataDedupSaved := rodataDedupSaved + ro.size
                pure existingOff
            | none =>
                let off := ELF.alignUp mergedRodata.size 8
                mergedRodata := ELF.padTo mergedRodata off ++ ro
                placedRodata := placedRodata ++ [(ro, off)]
                pure off
          unitRodataBases := unitRodataBases ++ [some roBase]
          for sym in view.symbols do
            if sym.info == 0x11 && sym.other == 0 && sym.sectionIndex == 7 then
              let some name := symbolName sym.name | throw (.invalidSymbolEncoding unitIdx)
              if name.isEmpty || name.toUTF8 != sym.name then
                throw (.invalidSymbolEncoding unitIdx)
              if ro.size < sym.value + sym.size then
                throw (.invalidRodataSymbol unitIdx name sym.value sym.size ro.size)
              let slice := ro.extract sym.value (sym.value + sym.size)
              let shifted : ELF.RodataSymbol := { name, offset := roBase + sym.value, size := sym.size }
              match rodataSymbols.find? (fun rs => rs.name == name) with
              | some existing =>
                  let existingSlice := mergedRodata.extract existing.offset (existing.offset + existing.size)
                  if existing.size != shifted.size || existingSlice != slice then
                    throw (.conflictingRodataSymbol name)
              | none =>
                  rodataSymbols := rodataSymbols ++ [shifted]
    unitIdx := unitIdx + 1
  -- Enforce pairwise disjointness of all 4-byte relocation windows.
  match hdisj : checkRelocsDisjoint relocations with
  | .error (o1, o2) => throw (.overlappingRelocation o1 o2)
  | .ok () =>
      -- Resolve every `R_X86_64_PC32` relocation against the global symbol table.
      match apply (lookupSymbol symbols) relocations rawText with
      | .error e => throw (.apply e)
      | .ok app =>
          let provRoot := linkedProvenanceRoot views
          let provNote := ELF.provenanceNote (.ixir2 provRoot)
          let roOpt := if mergedRodata.size == 0 then none else some mergedRodata
          return {
            unitCount := views.length
            rawText
            mergedText := app.text
            unitTextBases
            relocations
            symbols
            rodata := roOpt
            rodataSymbols
            unitRodataBases
            rodataDedupSaved
            provenanceRoot := provRoot
            note := provNote
            relocsDisjoint := checkRelocsDisjoint_sound hdisj
            applied := app.applied
          }

end IxCC.X86.ELFLink
