import IxCC.X86.Exe.Write
import IxCC.X86.Exe.Read
import IxCC.X86.Exe.ShellCheck

/-!
# The standalone executable's structural check

`Exe.check` reads a written executable back with the independent reader
(`Exe.Read`) and accepts it only if

* the ELF header is the expected one (an x86-64 `ET_EXEC` entered at the
  shell's first byte, four program headers, no section headers);
* the program headers are exactly the four the layout gives (the file read
  and execute at `fileBase`; the stack and region read and write at
  `dataBase`, zero-filled; the note; no executable stack);
* the file has exactly the planned size, every byte outside the parts is
  zero, and each part is what it should be: the note and the text are the
  object's (as the object reader `ELFRead` reads it), the data is
  `dataBytes`, the shell is the encoded shell;
* the shell makes exactly two calls into the object, `cx_init` and then the
  root, and each `call rel32`, decoded from the file's bytes, lands on that
  export's offset in the embedded text, the offset the object's own symbol
  table gives (`ELF.symbol?`).

`writeChecked` writes and checks, and returns the bytes with `Valid` and the
driver contract for each call (`Layout.driver_canonicalOk`).

The check is written for any frame (`checkFor`, `FieldsFor`, `writeFor`):
the header counts the frame's program headers, the program headers are the
file's, one per zero-filled segment of the frame, the note's and
`PT_GNU_STACK`, the data is the frame's, and the calls are the frame's
exports in order. The production check `checkWith` is `checkFor` on the
production frame, and `Fields` states its facts in the production frame's
terms.
-/

namespace IxCC.X86.Exe

open IxCC.X86

/-- The ELF header of a file with `count` program headers. -/
def expectedHeaderFor (count : Nat) (p : Placement) : ELFRead.Header :=
  ⟨⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    2, 62, 1, fileBase + p.shellOffset, 64, 0, 0, 64, 56, count, 64, 0, 0⟩

/-- The production frame's ELF header (five program headers without `.rodata`, six with `.rodata`). -/
def expectedHeader (p : Placement) : ELFRead.Header :=
  expectedHeaderFor (programCountWith 2 p.hasRodata) p

/-- The program headers of a frame with zero-filled `segments`, as the reader
reads them. -/
def expectedProgramsFor (segments : List (Nat × Nat)) (p : Placement) : List Read.ProgramHeader :=
  (programHeadersFor segments p).map fun (kind, flags, offset, address, fileSize, memorySize, alignment) =>
    ⟨kind, flags, offset, address, address, fileSize, memorySize, alignment⟩

/-- The production frame's program headers, as the reader reads them. -/
def expectedPrograms (L : Layout) (p : Placement) : List Read.ProgramHeader :=
  expectedProgramsFor L.segments p

/-- Membership characterization for `programHeadersFor`, encapsulating its internal
`++` layout (including the optional read-only `.rodata` `PT_LOAD` header). -/
theorem programHeadersFor_mem_iff {segments : List (Nat × Nat)} {p : Placement}
    {h : Nat × Nat × Nat × Nat × Nat × Nat × Nat} :
    h ∈ programHeadersFor segments p ↔
      h = (1, 5, 0, fileBase, p.fileSize, p.fileSize, 0x1000) ∨
      (p.hasRodata = true ∧ h = (1, 4, p.rodataOffset, rodataBase, p.rodataSize, p.rodataSize, 0x1000)) ∨
      (∃ seg ∈ segments, h = (1, 6, 0, seg.1, 0, seg.2, 0x1000)) ∨
      h = (4, 4, p.noteOffset, fileBase + p.noteOffset, p.noteSize, p.noteSize, 4) ∨
      h = (0x6474e551, 6, 0, 0, 0, 0, 16) := by
  unfold programHeadersFor
  have hseg : (∃ a b, (a, b) ∈ segments ∧ (1, 6, 0, a, 0, b, 0x1000) = h) ↔
      (∃ a b, (a, b) ∈ segments ∧ h = (1, 6, 0, a, 0, b, 0x1000)) := by
    constructor <;> rintro ⟨a, b, hab, rfl⟩ <;> exact ⟨a, b, hab, rfl⟩
  cases hro : p.hasRodata <;>
    simp [List.mem_append, List.mem_cons, List.mem_map, hseg]

/-- The file `PT_LOAD` (`PF_R | PF_X`) program header is always in `expectedProgramsFor`. -/
theorem expectedProgramsFor_file_mem {segments : List (Nat × Nat)} {p : Placement} :
    (⟨1, 5, 0, fileBase, fileBase, p.fileSize, p.fileSize, 0x1000⟩ : Read.ProgramHeader) ∈
      expectedProgramsFor segments p :=
  List.mem_map.mpr ⟨(1, 5, 0, fileBase, p.fileSize, p.fileSize, 0x1000),
    programHeadersFor_mem_iff.mpr (.inl rfl), rfl⟩

/-- Every zero-filled RW segment `(address, size) ∈ segments` appears as a `PT_LOAD`
(`PF_R | PF_W`, `fileSize = 0`) header in `expectedProgramsFor`. -/
theorem expectedProgramsFor_segment_mem {segments : List (Nat × Nat)} {p : Placement}
    {address size : Nat} (hseg : (address, size) ∈ segments) :
    (⟨1, 6, 0, address, address, 0, size, 0x1000⟩ : Read.ProgramHeader) ∈
      expectedProgramsFor segments p :=
  List.mem_map.mpr ⟨(1, 6, 0, address, 0, size, 0x1000),
    programHeadersFor_mem_iff.mpr (.inr (.inr (.inl ⟨(address, size), hseg, rfl⟩))), rfl⟩

/-- Filtering `expectedProgramsFor segments p` to zero-filled `PT_LOAD` headers (`kind = 1`
and `fileSize = 0`) recovers `segments` verbatim, regardless of whether `.rodata` is present. -/
theorem programHeadersFor_zeroFilled_filter {segments : List (Nat × Nat)} {p : Placement}
    (hpos : 0 < p.fileSize) :
    ((expectedProgramsFor segments p).filter fun ph => ph.kind == 1 && ph.fileSize == 0).map
      (fun ph => (ph.address, ph.memorySize)) = segments := by
  unfold expectedProgramsFor programHeadersFor
  have h0 : ((1 : Nat) == 1 && p.fileSize == 0) = false := by
    simp [Nat.ne_of_gt hpos]
  have hnote : ((4 : Nat) == 1 && p.noteSize == 0) = false := by simp
  have hstack : ((0x6474e551 : Nat) == 1 && (0 : Nat) == 0) = false := by decide
  have hro :
      (((if p.hasRodata then [(1, 4, p.rodataOffset, rodataBase, p.rodataSize, p.rodataSize, 0x1000)] else []).map
        fun (kind, flags, offset, address, fileSize, memorySize, alignment) =>
          (⟨kind, flags, offset, address, address, fileSize, memorySize, alignment⟩ : Read.ProgramHeader)).filter
        fun ph => ph.kind == 1 && ph.fileSize == 0) = [] := by
    cases h : p.hasRodata with
    | false => rfl
    | true =>
      have hroPos : 0 < p.rodataSize := of_decide_eq_true h
      simp [Nat.ne_of_gt hroPos]
  simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons,
    List.filter_nil, h0, hnote, hstack, hro, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.map_map]
  induction segments with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨a, sz⟩
    simp only [List.map_cons, List.filter_cons, Function.comp_apply, beq_self_eq_true,
      Bool.and_self, ↓reduceIte]
    exact congrArg ((a, sz) :: ·) ih

/-- Characterization of zero-filled `PT_LOAD` headers (`kind = 1`, `fileSize = 0`) in
`expectedProgramsFor segments p`. -/
theorem expectedProgramsFor_zeroFilled_mem {segments : List (Nat × Nat)} {p : Placement}
    (hpos : 0 < p.fileSize) {ph : Read.ProgramHeader} :
    (ph ∈ expectedProgramsFor segments p ∧ ph.kind = 1 ∧ ph.fileSize = 0) ↔
      ∃ seg ∈ segments, ph = ⟨1, 6, 0, seg.1, seg.1, 0, seg.2, 0x1000⟩ := by
  constructor
  · rintro ⟨hmem, hk, hfs⟩
    obtain ⟨h, hmem', rfl⟩ := List.mem_map.mp hmem
    rcases programHeadersFor_mem_iff.mp hmem' with rfl | ⟨hro, rfl⟩ | ⟨⟨a, s⟩, hseg, rfl⟩ | rfl | rfl
    · simp only at hfs; omega
    · have hroPos : 0 < p.rodataSize := of_decide_eq_true hro
      simp only at hfs; omega
    · exact ⟨(a, s), hseg, rfl⟩
    · simp only at hk; omega
    · simp only at hk; omega
  · rintro ⟨⟨a, s⟩, hseg, rfl⟩
    exact ⟨expectedProgramsFor_segment_mem hseg, rfl, rfl⟩

/-- The bytes `[lo, hi)` of the file are zero. -/
def zerosBetween (bytes : ByteArray) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun i => bytes[lo + i]? == some 0

/-- Every gap between the parts is zero. -/
def gapsZero (bytes : ByteArray) (p : Placement) : Bool :=
  zerosBetween bytes (p.noteOffset + p.noteSize) p.textOffset &&
    zerosBetween bytes (p.textOffset + p.textSize) p.rodataOffset &&
    zerosBetween bytes (p.rodataOffset + p.rodataSize) p.dataOffset &&
    zerosBetween bytes (p.dataOffset + p.dataSize) p.shellOffset

/-- Check that `.rodata` placement and file bytes match the parsed object's `.rodata`
section (and that `rodataBase` mapping is page-congruent and disjoint from `fileBase`,
`dataBase`, and every segment in `segments`). -/
def rodataMatches (segments : List (Nat × Nat)) (parsed : ELFRead.View) (p : Placement) (bytes : ByteArray) : Bool :=
  match parsed.rodata with
  | none => !p.hasRodata
  | some ro =>
    if ro.size == 0 then !p.hasRodata
    else
      p.hasRodata && p.rodataOffset % 0x1000 == 0 && p.dataOffset % 0x1000 == 0 &&
        decide (fileBase + p.fileSize ≤ rodataBase) &&
        decide (rodataBase + alignUp ro.size 0x1000 ≤ dataBase) &&
        segments.all (rodataApart ro.size) &&
        ELFRead.slice bytes p.rodataOffset p.rodataSize == some ro

/-- Each call lands on its export's offset in the embedded text. -/
def callLands (object : ByteArray) (bytes : ByteArray) (p : Placement) (c : Call) : Bool :=
  match ELF.symbol? object c.symbol with
  | some offset => Read.callTarget bytes fileBase c.field == some ((fileBase + p.textOffset + offset : Nat) : Int)
  | none => false

/-- The check of a file against its plan, for frame `f` and `object`. -/
def checkFor (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match Read.parse bytes, ELFRead.parse object with
  | some view, some parsed =>
    view.header == expectedHeaderFor (programCountWith f.segments.length p.hasRodata) p &&
      view.programs == expectedProgramsFor f.segments p &&
      bytes.size == p.fileSize &&
      gapsZero bytes p &&
      ((parsed.sections[3]?).map (·.data)).any (fun note => ELFRead.slice bytes p.noteOffset p.noteSize == some note) &&
      ELFRead.slice bytes p.textOffset p.textSize == some parsed.text &&
      rodataMatches f.segments parsed p bytes &&
      ELFRead.slice bytes p.dataOffset p.dataSize == some (f.data (fileBase + p.dataOffset)) &&
      ELFRead.slice bytes p.shellOffset p.shellSize == some pl.shell &&
      pl.calls.map (·.symbol) == f.exports &&
      pl.calls.all (callLands object bytes p)
  | _, _ => false

/-- What `rodataMatches` establishes for `segments`, `object`, `pl`, and `bytes`. -/
def RodataValid (segments : List (Nat × Nat)) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Prop :=
  ∀ parsed, ELFRead.parse object = some parsed →
    match parsed.rodata with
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

theorem rodataMatches_sound {segments : List (Nat × Nat)} {object : ByteArray} {parsed : ELFRead.View}
    {pl : Plan} {bytes : ByteArray}
    (ho : ELFRead.parse object = some parsed) (hr : rodataMatches segments parsed pl.placement bytes = true) :
    RodataValid segments object pl bytes := by
  intro parsed' ho'
  rw [ho] at ho'
  cases ho'
  unfold rodataMatches at hr
  cases hro : parsed.rodata with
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

/-- The facts `checkFor` establishes. -/
structure FieldsFor (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Prop where
  header : ∃ view, Read.parse bytes = some view ∧
    view.header = expectedHeaderFor (programCountWith f.segments.length pl.placement.hasRodata) pl.placement ∧
    view.programs = expectedProgramsFor f.segments pl.placement
  size : bytes.size = pl.placement.fileSize
  gaps : gapsZero bytes pl.placement = true
  text : ∃ parsed, ELFRead.parse object = some parsed ∧
    ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some parsed.text
  rodata : RodataValid f.segments object pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (f.data (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  calls : pl.calls.map (·.symbol) = f.exports
  lands : ∀ c ∈ pl.calls, ∃ offset, ELF.symbol? object c.symbol = some offset ∧
    Read.callTarget bytes fileBase c.field = some ((fileBase + pl.placement.textOffset + offset : Nat) : Int)

theorem checkFor_sound {f : Frame} {object : ByteArray} {pl : Plan} {bytes : ByteArray}
    (h : checkFor f object pl bytes = true) : FieldsFor f object pl bytes := by
  unfold checkFor at h
  split at h
  · rename_i view parsed hv ho
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hp⟩, hs⟩, hg⟩, _⟩, ht⟩, hro⟩, hd⟩, hsh⟩, hc⟩, hl⟩ := h
    refine ⟨⟨view, hv, hh, hp⟩, hs, hg, ⟨parsed, ho, ht⟩, rodataMatches_sound ho hro, hd, hsh, hc, ?_⟩
    intro c hm
    have := hl c hm
    unfold callLands at this
    split at this
    · rename_i offset hsym
      exact ⟨offset, hsym, by simpa using this⟩
    · simp at this
  · simp at h

/-- The production check of a file against its plan. -/
def checkWith (input : Input) (pl : Plan) (bytes : ByteArray) : Bool :=
  checkFor input.frame input.object pl bytes

/-- The facts `checkWith` establishes (retaining `gaps`, `rodata`, and `data`, including
the seccomp BPF filter and messages, `BE-2`). -/
structure Fields (input : Input) (pl : Plan) (bytes : ByteArray) : Prop where
  header : ∃ view, Read.parse bytes = some view ∧ view.header = expectedHeader pl.placement ∧
    view.programs = expectedPrograms input.layout pl.placement
  size : bytes.size = pl.placement.fileSize
  gaps : gapsZero bytes pl.placement = true
  text : ∃ object, ELFRead.parse input.object = some object ∧
    ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some object.text
  rodata : RodataValid input.layout.segments input.object pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (dataBytes input.arity (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  calls : pl.calls.map (·.symbol) = [initSymbol, input.root]
  lands : ∀ c ∈ pl.calls, ∃ offset, ELF.symbol? input.object c.symbol = some offset ∧
    Read.callTarget bytes fileBase c.field = some ((fileBase + pl.placement.textOffset + offset : Nat) : Int)

theorem checkWith_sound {input : Input} {pl : Plan} {bytes : ByteArray}
    (h : checkWith input pl bytes = true) : Fields input pl bytes :=
  have hf := checkFor_sound h
  ⟨hf.header, hf.size, hf.gaps, hf.text, hf.rodata, hf.data, hf.shell, hf.calls, hf.lands⟩

/-- Where the export `symbol` of `object` is in a file placed by `p`: its
offset in the object's text (`ELF.symbol?`) from the text's file offset. -/
def exportAt (object : ByteArray) (p : Placement) (symbol : String) : Option Nat :=
  (ELF.symbol? object symbol).map (p.textOffset + ·)

/-- The shell check (`Shell.check`) of a file of frame `f` written to plan
`pl`: the frame's shell for the file's data address, at the shell's file
offset, its export calls landing on the object's exports. -/
def shellOk (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  Shell.check (f.code (fileBase + pl.placement.dataOffset)) bytes pl.placement.shellOffset
    (exportAt object pl.placement)

/-- The executable check: plan `input` again and check `bytes` against the plan. -/
def check (input : Input) (bytes : ByteArray) : Bool :=
  match objectParts input.object input.root with
  | .error _ => false
  | .ok parts =>
    match plan input parts with
    | .error _ => false
    | .ok pl => checkWith input pl bytes

def Valid (input : Input) (bytes : ByteArray) : Prop :=
  ∃ parts pl, objectParts input.object input.root = .ok parts ∧ plan input parts = .ok pl ∧
    Fields input pl bytes

theorem check_sound {input : Input} {bytes : ByteArray} (h : check input bytes = true) :
    Valid input bytes := by
  unfold check at h
  split at h
  · simp at h
  · rename_i parts hparts
    split at h
    · simp at h
    · rename_i pl hpl
      exact ⟨parts, pl, hparts, hpl, checkWith_sound h⟩

/-- A checked executable: its bytes, the plan they follow, the check's facts,
the driver contract at each of the shell's calls into the object, and the
independent decoder's verification of the shell bytes (`Shell.Valid`, `BE-1`). -/
structure Certified (input : Input) where
  bytes : ByteArray
  plan : Plan
  valid : ∃ parts, objectParts input.object input.root = .ok parts ∧ X86.Exe.plan input parts = .ok plan ∧
    Fields input plan bytes
  contract : ∀ c ∈ plan.calls,
    (input.layout.driver plan.placement.textOffset c.ret).CanonicalOk plan.placement.textSize
  shell : Shell.Valid (input.frame.code (fileBase + plan.placement.dataOffset)) bytes
    plan.placement.shellOffset (exportAt input.object plan.placement)

theorem Certified.valid' {input : Input} (c : Certified input) : Valid input c.bytes := by
  obtain ⟨parts, hp, hq, hf⟩ := c.valid
  exact ⟨parts, c.plan, hp, hq, hf⟩

/-- Write the executable, check it (structural ELF check, driver contract, and
independent byte-decoder `Shell.check`, `BE-1`), and establish the contract at
its calls; refuse if any fails. -/
def writeChecked (input : Input) : Except Error (Certified input) :=
  match hp : objectParts input.object input.root with
  | .error e => .error e
  | .ok parts =>
    match hq : X86.Exe.plan input parts with
    | .error e => .error e
    | .ok pl =>
      let bytes := assemble input parts pl
      if hv : checkWith input pl bytes = true then
        if hL : input.layout.check = true then
          if hc : ∀ c ∈ pl.calls, fileBase + pl.placement.textOffset + pl.placement.textSize ≤ c.ret ∧
              c.ret < dataBase then
            if hs : shellOk input.frame input.object pl bytes = true then
              .ok { bytes, plan := pl, valid := ⟨parts, hp, hq, checkWith_sound hv⟩
                    contract := fun c hm => input.layout.driver_canonicalOk hL (hc c hm).1 (hc c hm).2
                    shell := Shell.check_sound hs }
            else .error .invalidExecutable
          else .error .contract
        else .error .layout
      else .error .invalidExecutable

/-! ## Any frame -/

/-- The executable check for frame `f`: plan again and check `bytes`. -/
def checkFrame (f : Frame) (object bytes : ByteArray) : Bool :=
  match objectPartsFor object f.exports with
  | .error _ => false
  | .ok parts =>
    match planFor f parts with
    | .error _ => false
    | .ok pl => checkFor f object pl bytes

/-- A file of frame `f` that its check accepts: the bytes, its plan, and the
check's facts. -/
structure Checked (f : Frame) (object : ByteArray) where
  bytes : ByteArray
  plan : Plan
  valid : ∃ parts, objectPartsFor object f.exports = .ok parts ∧ planFor f parts = .ok plan ∧
    FieldsFor f object plan bytes

/-- Write the executable of frame `f` for `object` and check it; refuse a file
the check refuses. -/
def writeFor (f : Frame) (object : ByteArray) : Except Error (Checked f object) :=
  match hp : objectPartsFor object f.exports with
  | .error e => .error e
  | .ok parts =>
    match hq : planFor f parts with
    | .error e => .error e
    | .ok pl =>
      let bytes := assembleFor f parts pl
      if hv : checkFor f object pl bytes = true then
        .ok { bytes, plan := pl, valid := ⟨parts, hp, hq, checkFor_sound hv⟩ }
      else .error .invalidExecutable

end IxCC.X86.Exe
