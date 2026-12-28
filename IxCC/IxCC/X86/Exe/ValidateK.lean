import IxCC.X86.Exe.Validate
import IxCC.X86.ELFCheckK
import IxCC.X86.StreamK
import IxCC.X86.Exe.ShellK

/-!
# The executable writer in kernel-evaluable style (`X86.Exe.writeCheckedK`)

`X86.Exe.writeChecked` reads the object and the written file positionally, compares byte strings
as `ByteArray`s and encodes the shell by appending `ByteArray`s. In a kernel a `ByteArray` is a
list: `b[i]?` walks it and recomputes its length, `extract` and `append` copy it element by
element, and `==` goes through `Array`'s comparison, so the check of fib's 3,122-byte executable
gives no verdict in Lean's kernel in 25 minutes (`IxCCTests.EvalCert.VerifierProbe`, `ExeProbe`).
The twins here read the object through `ELFRead.parseK` (one walk per part, `parseK_eq`), slice
through `ELFRead.sliceK` (`drop`/`take`, `sliceK_eq`), compare as lists (`ELF.optBytesEq`,
`optBytesEq_eq`), check the shell from prefix sums of the list encoder's sizes and list decodes
(`Shell.checkK_eq`) and plan with the list encoder (`Shell.encodeK`, `planK_eq`). Each is proved
equal to its original, and so is the whole writer (`writeCheckedK_eq`): `Exe.build` runs
`writeCheckedK` (compiled code too: the runtime audit admits no new `@[csimp]`).
-/

namespace IxCC.X86.ELF

/-- `symbol?` over `ELFRead.parseK`. -/
def symbolK? (bytes : ByteArray) (name : String) : Option Nat := do
  let view ← ELFRead.parseK bytes
  let symbol ← view.symbols.find? fun s => definesName name (symbolMeaning s)
  return symbol.value

theorem symbolK?_eq (bytes : ByteArray) (name : String) : symbolK? bytes name = symbol? bytes name := by
  unfold symbolK? symbol?
  rw [ELFRead.parseK_eq]

end IxCC.X86.ELF

namespace IxCC.X86.Exe

/-- `objectPartsFor` over `ELFRead.parseK` and `ELF.symbolK?`. -/
def objectPartsForK (object : ByteArray) (exports : List String) : Except Error ObjectParts := do
  let some view := ELFRead.parseK object | throw .unreadableObject
  unless view.relocations.isEmpty do throw .relocations
  let some noteSection := view.sections[3]? | throw .unreadableObject
  let offsets ← exports.mapM fun symbol =>
    match ELF.symbolK? object symbol with
    | some offset => pure (symbol, offset)
    | none => throw (.missingExport symbol)
  return { text := view.text, note := noteSection.data, offsets, rodata := normalizeRodata view.rodata }

theorem objectPartsForK_eq (object : ByteArray) (exports : List String) :
    objectPartsForK object exports = objectPartsFor object exports := by
  unfold objectPartsForK objectPartsFor
  simp only [ELFRead.parseK_eq, ELF.symbolK?_eq]
  rfl

/-- `objectParts` in kernel-evaluable style. -/
def objectPartsK (object : ByteArray) (root : String) : Except Error ObjectParts :=
  objectPartsForK object [initSymbol, root]

theorem objectPartsK_eq (object : ByteArray) (root : String) :
    objectPartsK object root = objectParts object root :=
  objectPartsForK_eq object [initSymbol, root]

/-- `callLands` over `ELF.symbolK?`. -/
def callLandsK (object : ByteArray) (bytes : ByteArray) (p : Placement) (c : Call) : Bool :=
  match ELF.symbolK? object c.symbol with
  | some offset => Read.callTarget bytes fileBase c.field == some ((fileBase + p.textOffset + offset : Nat) : Int)
  | none => false

theorem callLandsK_eq (object bytes : ByteArray) (p : Placement) (c : Call) :
    callLandsK object bytes p c = callLands object bytes p c := by
  unfold callLandsK callLands
  rw [ELF.symbolK?_eq]
  rfl

/-- `rodataMatches` over `ELFRead.sliceK` and `ELF.optBytesEq`. -/
def rodataMatchesK (segments : List (Nat × Nat)) (parsed : ELFRead.View) (p : Placement) (bytes : ByteArray) : Bool :=
  match parsed.rodata with
  | none => !p.hasRodata
  | some ro =>
    if ro.size == 0 then !p.hasRodata
    else
      p.hasRodata && p.rodataOffset % 0x1000 == 0 && p.dataOffset % 0x1000 == 0 &&
        decide (fileBase + p.fileSize ≤ rodataBase) &&
        decide (rodataBase + alignUp ro.size 0x1000 ≤ dataBase) &&
        segments.all (rodataApart ro.size) &&
        ELF.optBytesEq (ELFRead.sliceK bytes p.rodataOffset p.rodataSize) (some ro)

theorem rodataMatchesK_eq (segments : List (Nat × Nat)) (parsed : ELFRead.View) (p : Placement) (bytes : ByteArray) :
    rodataMatchesK segments parsed p bytes = rodataMatches segments parsed p bytes := by
  unfold rodataMatchesK rodataMatches
  cases parsed.rodata with
  | none => rfl
  | some ro =>
    simp only [ELF.optBytesEq_eq, ELFRead.sliceK_eq]

/-- `checkFor` with the object read by `parseK`, the parts sliced by `sliceK` and compared as
lists. -/
def checkForK (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match Read.parse bytes, ELFRead.parseK object with
  | some view, some parsed =>
    view.header == expectedHeaderFor (programCountWith f.segments.length p.hasRodata) p &&
      view.programs == expectedProgramsFor f.segments p &&
      bytes.size == p.fileSize &&
      gapsZero bytes p &&
      ((parsed.sections[3]?).map (·.data)).any (fun note =>
        ELF.optBytesEq (ELFRead.sliceK bytes p.noteOffset p.noteSize) (some note)) &&
      ELF.optBytesEq (ELFRead.sliceK bytes p.textOffset p.textSize) (some parsed.text) &&
      rodataMatchesK f.segments parsed p bytes &&
      ELF.optBytesEq (ELFRead.sliceK bytes p.dataOffset p.dataSize) (some (f.data (fileBase + p.dataOffset))) &&
      ELF.optBytesEq (ELFRead.sliceK bytes p.shellOffset p.shellSize) (some pl.shell) &&
      pl.calls.map (·.symbol) == f.exports &&
      pl.calls.all (callLandsK object bytes p)
  | _, _ => false

theorem checkForK_eq (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) :
    checkForK f object pl bytes = checkFor f object pl bytes := by
  unfold checkForK checkFor
  have hl : callLandsK object bytes pl.placement = callLands object bytes pl.placement :=
    funext (callLandsK_eq object bytes pl.placement)
  simp only [ELFRead.parseK_eq, ELF.optBytesEq_eq, ELFRead.sliceK_eq, rodataMatchesK_eq, hl]
  rfl

/-- `checkWith` in kernel-evaluable style. -/
def checkWithK (input : Input) (pl : Plan) (bytes : ByteArray) : Bool :=
  checkForK input.frame input.object pl bytes

theorem checkWithK_eq (input : Input) (pl : Plan) (bytes : ByteArray) :
    checkWithK input pl bytes = checkWith input pl bytes :=
  checkForK_eq input.frame input.object pl bytes

end IxCC.X86.Exe

/-! ## The shell's check (`Shell.check`) in kernel-evaluable style -/

namespace IxCC.X86.Exe.Shell



/-- An instruction's encoded size, from the list encoder. -/
def Instr.sizeK : Instr → Nat
  | .instr i => (Encode.encodeInstrK i).bytes.length
  | .syscall => 2
  | .ud2 => 2
  | .callExport _ => 5

theorem Instr.sizeK_eq (i : Instr) : i.sizeK = i.size := by
  cases i with
  | instr i =>
    show (Encode.encodeInstrK i).bytes.length = (Encode.encodeInstr i).bytes.size
    rw [← Encode.encodeInstr_toK, Encode.size_eq_length]
    rfl
  | syscall => rfl
  | ud2 => rfl
  | callExport _ => rfl

/-- A block's encoded size, from the list encoder. -/
def Block.sizeK (b : Block) : Nat :=
  (b.instructions.toList.map Instr.sizeK).sum + (Encode.encodeTerminatorK b.terminator).bytes.length

theorem Block.sizeK_eq (b : Block) : b.sizeK = b.size := by
  unfold Block.sizeK Block.size
  rw [show Instr.sizeK = Instr.size from funext Instr.sizeK_eq, ← Encode.encodeTerminator_toK,
    Encode.size_eq_length]
  rfl

/-- Every block's start (and, last, the total): prefix sums, computed once. -/
def blockStarts (p : Program) : List Nat := (p.blocks.toList.map Block.sizeK).scanl (· + ·) 0

theorem blockStarts_getD (p : Program) {i : Nat} (h : i ≤ p.blocks.size) :
    (blockStarts p).getD i 0 = blockOffset p i := by
  unfold blockStarts blockOffset
  rw [List.getD_eq_getElem?_getD, Stream.scanl_getElem? _ (by simpa using h)]
  simp [Stream.prefixSize, show Block.sizeK = Block.size from funext Block.sizeK_eq, List.map_take]

/-- A block's instruction starts (and, last, its terminator's). -/
def instrStarts (b : Block) : List Nat := (b.instructions.toList.map Instr.sizeK).scanl (· + ·) 0

theorem instrStarts_getD (b : Block) {j : Nat} (h : j ≤ b.instructions.size) :
    (instrStarts b).getD j 0 = instrOffset b j := by
  unfold instrStarts instrOffset
  rw [List.getD_eq_getElem?_getD, Stream.scanl_getElem? _ (by simpa using h)]
  simp [Stream.prefixSize, show Instr.sizeK = Instr.size from funext Instr.sizeK_eq, List.map_take]

/-- `targets`, with the block starts given and the file's bytes read from `pos` on. -/
def targetsK (p : Program) (starts : List Nat) (image : ByteArray) (origin pos : Nat)
    (op : Imm32 → Decode.Operation) (len : Nat) (t : BlockId) : Bool :=
  decide (t.toNat < p.blocks.size) &&
    Encode.fitsSigned32 ((origin + starts.getD t.toNat 0 : Int) - (pos + len)) &&
    Stream.decodesK (image.data.toList.drop pos)
      (op (Stream.displacement (pos + len) (origin + starts.getD t.toNat 0))) len

theorem targetsK_eq (p : Program) (image : ByteArray) (origin pos : Nat)
    (op : Imm32 → Decode.Operation) (len : Nat) (t : BlockId) :
    targetsK p (blockStarts p) image origin pos op len t = targets p image origin pos op len t := by
  unfold targetsK targets
  by_cases ht : t.toNat < p.blocks.size
  · rw [blockStarts_getD p (Nat.le_of_lt ht), Stream.decodesK_eq]
  · simp [ht]

/-- `instrMatches` over `targetsK` and `decodesK`. -/
def instrMatchesK (p : Program) (starts : List Nat) (image : ByteArray) (origin : Nat)
    (exportAt : String → Option Nat) (pos : Nat) : Instr → Bool
  | .instr (.call t) => targetsK p starts image origin pos .call 5 t
  | .instr i => Encode.linearInstruction i &&
      Stream.decodesK (image.data.toList.drop pos) (Encode.instructionOperation i) (Instr.sizeK (.instr i))
  | .syscall => Stream.decodeRestK (image.data.toList.drop pos) == none && image[pos]? == some 0x0f &&
      image[pos + 1]? == some 0x05
  | .ud2 => Stream.decodeRestK (image.data.toList.drop pos) == none && image[pos]? == some 0x0f &&
      image[pos + 1]? == some 0x0b
  | .callExport s =>
    match exportAt s with
    | some t => Encode.fitsSigned32 ((t : Int) - (pos + 5)) &&
        Stream.decodesK (image.data.toList.drop pos) (.call (Stream.displacement (pos + 5) t)) 5
    | none => false

theorem instrMatchesK_eq (p : Program) (image : ByteArray) (origin : Nat)
    (exportAt : String → Option Nat) (pos : Nat) (i : Instr) :
    instrMatchesK p (blockStarts p) image origin exportAt pos i = instrMatches p image origin exportAt pos i := by
  cases i with
  | instr i =>
    cases i <;>
      simp only [instrMatchesK, instrMatches, targetsK_eq, Stream.decodesK_eq, Instr.sizeK_eq] <;> try rfl
  | syscall => simp only [instrMatchesK, instrMatches, Stream.decodeRestK_eq] <;> try rfl
  | ud2 => simp only [instrMatchesK, instrMatches, Stream.decodeRestK_eq] <;> try rfl
  | callExport s =>
    simp only [instrMatchesK, instrMatches, Stream.decodesK_eq]
    rfl

/-- `terminatorMatches` over `targetsK` and `decodesK`. -/
def terminatorMatchesK (p : Program) (starts : List Nat) (image : ByteArray) (origin pos : Nat) :
    Terminator → Bool
  | .jump t | .tailCall t => targetsK p starts image origin pos .jump 5 t
  | .ret => Stream.decodesK (image.data.toList.drop pos) .ret 1
  | .branch producer args condition yes no .rel32 =>
    let size := (Encode.encodeList producer args).length
    Stream.decodesK (image.data.toList.drop pos) (.op producer args) size &&
      targetsK p starts image origin (pos + size) (.branch condition) 6 yes &&
      targetsK p starts image origin (pos + size + 6) .jump 5 no
  | .branch _ _ _ _ _ .fall => false
  | .externBlob _ => false

theorem terminatorMatchesK_eq (p : Program) (image : ByteArray) (origin pos : Nat) (t : Terminator) :
    terminatorMatchesK p (blockStarts p) image origin pos t = terminatorMatches p image origin pos t := by
  cases t with
  | branch producer args condition yes no reach =>
    cases reach <;> simp only [terminatorMatchesK, terminatorMatches, targetsK_eq, Stream.decodesK_eq,
      Stream.encodeList_length]
  | _ => simp only [terminatorMatchesK, terminatorMatches, targetsK_eq, Stream.decodesK_eq]

theorem all_range_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) :
    (List.range n).all f = (List.range n).all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro H i hi
    rw [← h i (List.mem_range.1 hi)]
    exact H i hi
  · intro H i hi
    rw [h i (List.mem_range.1 hi)]
    exact H i hi

/-- **`check` in kernel-evaluable style**: the block and instruction starts are prefix sums of
the list encoder's sizes, computed once, and each operation is decoded from the file's bytes as a
list from its position on (`Stream.decodesK`, a fifteen-byte window). -/
def checkK (p : Program) (image : ByteArray) (origin : Nat) (exportAt : String → Option Nat) : Bool :=
  let starts := blockStarts p
  (List.range p.blocks.size).all fun b =>
    match p.blocks[b]? with
    | none => false
    | some blk =>
      let is := instrStarts blk
      (List.range blk.instructions.size).all (fun j =>
        match blk.instructions[j]? with
        | none => false
        | some i => instrMatchesK p starts image origin exportAt (origin + starts.getD b 0 + is.getD j 0) i) &&
      terminatorMatchesK p starts image origin (origin + starts.getD b 0 + is.getD blk.instructions.size 0)
        blk.terminator

theorem checkK_eq (p : Program) (image : ByteArray) (origin : Nat) (exportAt : String → Option Nat) :
    checkK p image origin exportAt = check p image origin exportAt := by
  simp only [checkK, check]
  apply all_range_congr
  intro b hb
  cases hblk : p.blocks[b]? with
  | none => rfl
  | some blk =>
    simp only []
    rw [blockStarts_getD p (Nat.le_of_lt hb), instrStarts_getD blk (Nat.le_refl _), terminatorMatchesK_eq]
    congr 1
    apply all_range_congr
    intro j hj
    cases hi : blk.instructions[j]? with
    | none => rfl
    | some i =>
      simp only []
      rw [instrStarts_getD blk (Nat.le_of_lt hj), instrMatchesK_eq]

end IxCC.X86.Exe.Shell

namespace IxCC.X86.Exe

/-- `exportAt` over `ELF.symbolK?`. -/
def exportAtK (object : ByteArray) (p : Placement) (symbol : String) : Option Nat :=
  (ELF.symbolK? object symbol).map (p.textOffset + ·)

/-- `shellOk` over `Shell.checkK` and `exportAtK`. -/
def shellOkK (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  Shell.checkK (f.code (fileBase + pl.placement.dataOffset)) bytes pl.placement.shellOffset
    (exportAtK object pl.placement)

theorem shellOkK_eq (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) :
    shellOkK f object pl bytes = shellOk f object pl bytes := by
  unfold shellOkK shellOk
  rw [Shell.checkK_eq]
  congr 1
  funext s
  simp only [exportAtK, exportAt, ELF.symbolK?_eq]

end IxCC.X86.Exe

namespace IxCC.X86.Exe

/-- `planFor` over the list encoder `Shell.encodeK`. -/
def planForK (f : Frame) (parts : ObjectParts) : Except Error Plan := do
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
  let encoded ← (Shell.encodeK program).mapError Error.shell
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

theorem planForK_eq (f : Frame) (parts : ObjectParts) : planForK f parts = planFor f parts := by
  unfold planForK planFor
  simp only [Shell.encodeK_eq]
  rfl

/-- `plan` over `planForK`. -/
def planK (input : Input) (parts : ObjectParts) : Except Error Plan := do
  unless input.arity ≤ 5 do throw (.arity input.arity)
  match input.result with
  | .enum n => if n == 0 || n ≥ 2 ^ 31 then throw .enumeration
  | .nat => pure ()
  unless input.layout.check do throw .layout
  planForK input.frame parts

theorem planK_eq (input : Input) (parts : ObjectParts) : planK input parts = plan input parts := by
  unfold planK plan
  simp only [planForK_eq]
  rfl

/-- **`writeChecked` over the twins**: the same plan, the same assembled bytes, the same checks
(each twin proved equal to its original), so the same certified executable. -/
def writeCheckedK (input : Input) : Except Error (Certified input) :=
  match hp : objectPartsK input.object input.root with
  | .error e => .error e
  | .ok parts =>
    match hq : planK input parts with
    | .error e => .error e
    | .ok pl =>
      let bytes := assemble input parts pl
      if hv : checkWithK input pl bytes = true then
        if hL : input.layout.check = true then
          if hc : ∀ c ∈ pl.calls, fileBase + pl.placement.textOffset + pl.placement.textSize ≤ c.ret ∧
              c.ret < dataBase then
            if hs : shellOkK input.frame input.object pl bytes = true then
              .ok { bytes, plan := pl
                    valid := ⟨parts, (objectPartsK_eq _ _) ▸ hp, (planK_eq _ _) ▸ hq,
                      checkWith_sound ((checkWithK_eq _ _ _) ▸ hv)⟩
                    contract := fun c hm => input.layout.driver_canonicalOk hL (hc c hm).1 (hc c hm).2
                    shell := Shell.check_sound
                      (show shellOk input.frame input.object pl bytes = true from
                        (shellOkK_eq _ _ _ _) ▸ hs) }
            else .error .invalidExecutable
          else .error .contract
        else .error .layout
      else .error .invalidExecutable

/-- **The kernel-style certified executable is `writeChecked`'s**: the same bytes, the same plan
(the proofs are irrelevant), or the same refusal. -/
theorem writeCheckedK_eq (input : Input) : writeCheckedK input = writeChecked input := by
  have he := objectPartsK_eq input.object input.root
  have hpl := planK_eq input
  symm
  unfold writeChecked writeCheckedK
  split
  · rename_i e hp
    split
    · rename_i e' hp'
      rw [he, hp] at hp'
      cases hp'
      rfl
    · rename_i parts hp'
      rw [he, hp] at hp'
      cases hp'
  · rename_i parts hp
    split
    · rename_i e hq
      split
      · rename_i e' hp'
        rw [he, hp] at hp'
        cases hp'
      · rename_i parts' hp'
        rw [he, hp] at hp'
        cases hp'
        split
        · rename_i e' hq'
          rw [hpl, hq] at hq'
          cases hq'
          rfl
        · rename_i pl hq'
          rw [hpl, hq] at hq'
          cases hq'
    · rename_i pl hq
      symm
      split
      · rename_i e' hp'
        rw [he, hp] at hp'
        cases hp'
      · rename_i parts' hp'
        rw [he, hp] at hp'
        cases hp'
        split
        · rename_i e' hq'
          rw [hpl, hq] at hq'
          cases hq'
        · rename_i pl' hq'
          rw [hpl, hq] at hq'
          cases hq'
          simp only [checkWithK_eq, shellOkK_eq]

end IxCC.X86.Exe
