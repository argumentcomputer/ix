import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.X86.Exe.CellsCode
import IxCC.X86.Exe.Bytes

/-!
# Self-Hosted Compiler Stage 21: Standalone Static Linux x86-64 Executable Emission (`.o` → ELF64 `ET_EXEC`)

100% pure, first-order, ZERO-`NatLib`, ZERO-`instBEqMnemonic`, ZERO-`Decode`, ZERO-`Std.Format`
executable stage invoked when `--exe <out.elf>` (`cmd == 2`) or `--exe <out.elf> --stdin`
(`cmd == 3`) is passed.

Decodes `(exeTail, elfBytes)` from Stage 19 (`StageEmit`), selects the exact certified IxCC shell
and read-only data for:
- `exeKind == 0`: counted-cells arbitrary-precision `Nat` / enum argv (`IxCC.X86.Exe.Cells.{shell, dataBytes}`)
- `exeKind == 1`: `--stdin` `ByteArray` list-backed input (`IxCC.X86.Exe.Bytes.{shell, dataBytes}`)
- `exeKind == 2`: plain-RC argv (`IxCC.X86.Exe.{shell, dataBytes}`)
- `exeKind == 3`: `--stdin` `ByteArray` native-array input (`IxCC.X86.Exe.Bytes.{shell, dataBytes}`)

Validates shell control-flow integrity (non-empty, `< 2^32` blocks, all block targets in range,
zero `callRuntime`, non-empty `callExport` symbols), encodes via `IxCC.X86.Encode`, links directly
against the relocatable `.o`'s `.text`/`.note.ixcc`/optional `.rodata`/`cx_init`/root symbol,
assembles the static seccomp-confined W^X Linux x86-64 `ET_EXEC` ELF64 linearly into a packed
`WireBuf.wEmpty` buffer (`0x7F02`), and runs a fail-closed readback check on headers, PHDRs, zero
gaps, sections, and `call rel32` targets before returning.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageExe

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.X86.Exe (fileBase rodataBase dataBase initSymbol Layout ResultKind)

/-! ## Compact Binary Helpers (Zero Multi-Tuple `match` Explosion) -/

private def pushU16LE (w : ByteArray) (v : Nat) : ByteArray :=
  let u : UInt32 := UInt32.ofNat v
  (w.push (u &&& 0xFF).toUInt8).push ((u >>> 8) &&& 0xFF).toUInt8

private def pushU64LE (w : ByteArray) (v : Nat) : ByteArray :=
  let u : UInt64 := UInt64.ofNat v
  let w := w.push (u &&& 0xFF).toUInt8
  let w := w.push ((u >>> 8) &&& 0xFF).toUInt8
  let w := w.push ((u >>> 16) &&& 0xFF).toUInt8
  let w := w.push ((u >>> 24) &&& 0xFF).toUInt8
  let w := w.push ((u >>> 32) &&& 0xFF).toUInt8
  let w := w.push ((u >>> 40) &&& 0xFF).toUInt8
  let w := w.push ((u >>> 48) &&& 0xFF).toUInt8
  w.push ((u >>> 56) &&& 0xFF).toUInt8

private def u16AtEq (b : ByteArray) (off expected : Nat) : Bool :=
  match readU16LE b off with
  | some v => v == expected
  | none => false

private def u32AtEq (b : ByteArray) (off expected : Nat) : Bool :=
  match readU32LE b off with
  | some v => v == expected
  | none => false

private def u64AtEq (b : ByteArray) (off expected : Nat) : Bool :=
  match readU64LE b off with
  | some v => v.toNat == expected
  | none => false

private def pushZerosLoop : Nat → ByteArray → ByteArray
  | 0, w => w
  | fuel + 1, w => pushZerosLoop fuel (w.push 0)

private def padToClean (w : ByteArray) (target : Nat) : ByteArray :=
  if w.size < target then pushZerosLoop (target - w.size) w else w

private def alignUpClean (value alignment : Nat) : Nat :=
  (value + alignment - 1) / alignment * alignment

private def patchSigned32Clean (input : ByteArray) (offset : Nat) (value : Int) :
    Except String ByteArray :=
  if offset + 4 ≤ input.size then
    let u := (Int32.ofInt value).toUInt32
    let t0 := input.set! offset (u &&& 0xFF).toUInt8
    let t1 := t0.set! (offset + 1) ((u >>> 8) &&& 0xFF).toUInt8
    let t2 := t1.set! (offset + 2) ((u >>> 16) &&& 0xFF).toUInt8
    .ok (t2.set! (offset + 3) ((u >>> 24) &&& 0xFF).toUInt8)
  else
    .error "exe: displacement patch out of range"

private def bytesRangeEq (a : ByteArray) (aOff : Nat) (b : ByteArray) (bOff : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    match a[aOff + i]?, b[bOff + i]? with
    | some x, some y => if x == y then bytesRangeEq a aOff b bOff fuel (i + 1) else false
    | _, _ => false

private def bytesSliceEq (buf : ByteArray) (off : Nat) (expected : ByteArray) : Bool :=
  off + expected.size ≤ buf.size && bytesRangeEq buf off expected 0 expected.size 0

private def zerosBetweenLoop (buf : ByteArray) (off : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    match buf[off + i]? with
    | some 0 => zerosBetweenLoop buf off fuel (i + 1)
    | _ => false

private def zerosBetweenClean (buf : ByteArray) (lo hi : Nat) : Bool :=
  if hi < lo then false
  else hi ≤ buf.size && zerosBetweenLoop buf lo (hi - lo) 0

private def cstringEqLoop (strtab : ByteArray) (off : Nat) (target : ByteArray) :
    Nat → Nat → Bool
  | 0, i =>
    if i == target.size then strtab[off + i]? == some 0 else false
  | fuel + 1, i =>
    match target[i]?, strtab[off + i]? with
    | some t, some b => if b == t && b != 0 then cstringEqLoop strtab off target fuel (i + 1) else false
    | none, some 0 => true
    | _, _ => false

private def cstringEq (strtab : ByteArray) (off : Nat) (target : ByteArray) : Bool :=
  off + target.size < strtab.size && cstringEqLoop strtab off target target.size 0

/-! ## First-Order ELF64 Relocatable Object (`.o`) Parser -/

private structure ObjSecHdr where
  shOffset : Nat
  shSize   : Nat
  shLink   : Nat

private def readSecHdr (obj : ByteArray) (off : Nat) : Option ObjSecHdr :=
  if off + 64 ≤ obj.size then
    match readU64LE obj (off + 24) with
    | none => none
    | some shOff =>
      match readU64LE obj (off + 32) with
      | none => none
      | some shSz =>
        match readU32LE obj (off + 40) with
        | none => none
        | some shLink => some { shOffset := shOff.toNat, shSize := shSz.toNat, shLink }
  else none

private def elf64Ident : ByteArray :=
  ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def checkProvenanceDesc (noteBytes : ByteArray) (descOff descSz : Nat) : Bool :=
  let dom := "ixcc/x86-object-provenance/1".toUTF8
  if descSz < dom.size + 2 then false
  else if !bytesSliceEq noteBytes descOff dom then false
  else if noteBytes[descOff + dom.size]? != some 0 then false
  else
    let kind := (noteBytes[descOff + dom.size + 1]?.getD 255).toNat
    if kind == 0 then descSz == dom.size + 74
    else if kind == 1 then descSz == dom.size + 66
    else false

private def checkNoteAndProvenance (noteBytes : ByteArray) : Bool :=
  if noteBytes.size < 12 then false
  else match readU32LE noteBytes 0 with
    | none => false
    | some nameSz =>
      match readU32LE noteBytes 4 with
      | none => false
      | some descSz =>
        if !u32AtEq noteBytes 8 0x43495801 then false
        else
          let alignedName := ((nameSz + 3) / 4) * 4
          let alignedDesc := ((descSz + 3) / 4) * 4
          12 + alignedName + alignedDesc == noteBytes.size &&
          zerosBetweenClean noteBytes (12 + nameSz) (12 + alignedName) &&
          zerosBetweenClean noteBytes (12 + alignedName + descSz) (12 + alignedName + alignedDesc) &&
          checkProvenanceDesc noteBytes (12 + alignedName) descSz

private def findTextSymbolLoop (symtab strtab target : ByteArray) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, idx =>
    let off := idx * 24
    if off + 24 ≤ symtab.size then
      let okKind := (symtab.get! (off + 4)).toNat == 0x12 &&
                    (symtab.get! (off + 5)).toNat == 0 &&
                    u16AtEq symtab (off + 6) 1
      if okKind then
        match readU32LE symtab off with
        | some nameOff =>
          if cstringEq strtab nameOff target then
            match readU64LE symtab (off + 8) with
            | some val => some val.toNat
            | none => none
          else findTextSymbolLoop symtab strtab target fuel (idx + 1)
        | none => none
      else findTextSymbolLoop symtab strtab target fuel (idx + 1)
    else none

private def lookupExportsLoop (symtab strtab : ByteArray) :
    List String → List (String × Nat) → Except String (List (String × Nat))
  | [], acc => .ok acc.reverse
  | sym :: rest, acc =>
    match findTextSymbolLoop symtab strtab sym.toUTF8 (symtab.size / 24) 0 with
    | none => .error s!"the object does not export {sym}"
    | some off => lookupExportsLoop symtab strtab rest ((sym, off) :: acc)

private structure ObjPartsClean where
  text    : ByteArray
  note    : ByteArray
  offsets : List (String × Nat)
  rodata  : Option ByteArray

private def parseObjHeader (obj : ByteArray) : Option (Nat × Nat × Bool) :=
  if obj.size < 64 || !bytesSliceEq obj 0 elf64Ident then none
  else if !(u16AtEq obj 16 1 && u16AtEq obj 18 62 && u32AtEq obj 20 1 &&
            u16AtEq obj 52 64 && u16AtEq obj 58 64) then none
  else match readU64LE obj 40 with
    | none => none
    | some shOff64 =>
      match readU16LE obj 60 with
      | none => none
      | some shNum =>
        match readU16LE obj 62 with
        | none => none
        | some shStrNdx =>
          let hasRodata := shNum == 9 && shStrNdx == 8
          let shOff := shOff64.toNat
          if ((shNum == 8 && shStrNdx == 7) || hasRodata) && shOff + shNum * 64 ≤ obj.size then
            some (shOff, shNum, hasRodata)
          else none

private def extractRodataClean (obj : ByteArray) (shOff : Nat) (hasRodata : Bool) :
    Except String (Option ByteArray) :=
  if !hasRodata then .ok none
  else match readSecHdr obj (shOff + 7 * 64) with
    | none => .error "the object is not one ixcc wrote"
    | some sRo =>
      if sRo.shOffset + sRo.shSize > obj.size then .error "the object is not one ixcc wrote"
      else if sRo.shSize == 0 then .ok none
      else .ok (some (sliceBytes obj sRo.shOffset (sRo.shOffset + sRo.shSize)))

private def parseObjectClean (obj : ByteArray) (exports : List String) :
    Except String ObjPartsClean :=
  match parseObjHeader obj with
  | none => .error "the object is not one ixcc wrote"
  | some (shOff, shNum, hasRodata) =>
    match readSecHdr obj (shOff + 2 * 64) with
    | none => .error "the object is not one ixcc wrote"
    | some sRela =>
      if sRela.shSize != 0 then .error "the object has relocations"
      else match readSecHdr obj (shOff + 1 * 64) with
        | none => .error "the object is not one ixcc wrote"
        | some sText =>
          match readSecHdr obj (shOff + 3 * 64) with
          | none => .error "the object is not one ixcc wrote"
          | some sNote =>
            match readSecHdr obj (shOff + 4 * 64) with
            | none => .error "the object is not one ixcc wrote"
            | some sSym =>
              if sText.shOffset + sText.shSize > obj.size ||
                 sNote.shOffset + sNote.shSize > obj.size ||
                 sSym.shOffset + sSym.shSize > obj.size ||
                 sSym.shSize % 24 != 0 || sSym.shLink ≥ shNum then
                .error "the object is not one ixcc wrote"
              else match readSecHdr obj (shOff + sSym.shLink * 64) with
                | none => .error "the object is not one ixcc wrote"
                | some sStr =>
                  if sStr.shOffset + sStr.shSize > obj.size then
                    .error "the object is not one ixcc wrote"
                  else
                    let note := sliceBytes obj sNote.shOffset (sNote.shOffset + sNote.shSize)
                    if !checkNoteAndProvenance note then
                      .error "the object is not one ixcc wrote"
                    else match extractRodataClean obj shOff hasRodata with
                      | .error e => .error e
                      | .ok rodata =>
                        let text := sliceBytes obj sText.shOffset (sText.shOffset + sText.shSize)
                        let symtab := sliceBytes obj sSym.shOffset (sSym.shOffset + sSym.shSize)
                        let strtab := sliceBytes obj sStr.shOffset (sStr.shOffset + sStr.shSize)
                        match lookupExportsLoop symtab strtab exports [] with
                        | .error e => .error e
                        | .ok offsets => .ok { text, note, offsets, rodata }

/-! ## First-Order Shell Structural Validation & Encoding (Zero `instBEqMnemonic`) -/

private def shellInstrCfgOk (n : Nat) : IxCC.X86.Exe.Shell.Instr → Bool
  | .instr (.callRuntime _) => false
  | .instr (.call target) => decide (target.toNat < n)
  | .instr _ => true
  | .syscall => true
  | .ud2 => true
  | .callExport sym => !sym.isEmpty

private def shellTermCfgOk (n : Nat) : IxCC.X86.Terminator → Bool
  | .jump t | .tailCall t => decide (t.toNat < n)
  | .branch _ _ _ ifTrue ifFalse _ => decide (ifTrue.toNat < n) && decide (ifFalse.toNat < n)
  | .ret => true
  | .externBlob _ => false

private def shellInstrsCfgLoop (n : Nat) (ins : Array IxCC.X86.Exe.Shell.Instr) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < ins.size then
      if shellInstrCfgOk n ins[i] then shellInstrsCfgLoop n ins fuel (i + 1) else false
    else true

private def shellBlocksCfgLoop (blks : Array IxCC.X86.Exe.Shell.Block) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < blks.size then
      let b := blks[i]
      if shellInstrsCfgLoop blks.size b.instructions b.instructions.size 0 &&
         shellTermCfgOk blks.size b.terminator then
        shellBlocksCfgLoop blks fuel (i + 1)
      else false
    else true

private def shellProgCfgOk (prog : IxCC.X86.Exe.Shell.Program) : Bool :=
  !prog.blocks.isEmpty && decide (prog.blocks.size < UInt32.size) &&
    shellBlocksCfgLoop prog.blocks prog.blocks.size 0

private structure ShellFixupClean where
  offset   : Nat
  isExport : Bool
  block    : IxCC.X86.BlockId
  symbol   : String

private def pushEncodeFixups (base : Nat) (fs : Array IxCC.X86.Encode.Fixup) :
    Nat → Nat → Array ShellFixupClean → Array ShellFixupClean
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < fs.size then
      match fs[i].target with
      | .block b =>
        pushEncodeFixups base fs fuel (i + 1)
          (acc.push { offset := base + fs[i].offset, isExport := false, block := b, symbol := "" })
      | .intrinsic _ =>
        pushEncodeFixups base fs fuel (i + 1) acc
    else acc

private def encodeShellInstrsLoop (ins : Array IxCC.X86.Exe.Shell.Instr) :
    Nat → Nat → ByteArray → Array ShellFixupClean → ByteArray × Array ShellFixupClean
  | 0, _, w, fs => (w, fs)
  | fuel + 1, i, w, fs =>
    if h : i < ins.size then
      let base := w.size
      match ins[i] with
      | .instr inst =>
        let c := IxCC.X86.Encode.encodeInstr inst
        encodeShellInstrsLoop ins fuel (i + 1) (wAppend w c.bytes)
          (pushEncodeFixups base c.fixups c.fixups.size 0 fs)
      | .syscall =>
        encodeShellInstrsLoop ins fuel (i + 1) ((w.push 0x0f).push 0x05) fs
      | .ud2 =>
        encodeShellInstrsLoop ins fuel (i + 1) ((w.push 0x0f).push 0x0b) fs
      | .callExport sym =>
        let c := IxCC.X86.Encode.encodeOp IxCC.X86.Op.callRel32 [.imm 0]
        let f : ShellFixupClean :=
          { offset := base + c.size - 4, isExport := true, block := 0, symbol := sym }
        encodeShellInstrsLoop ins fuel (i + 1) (wAppend w c) (fs.push f)
    else (w, fs)

private def encodeShellBlocksLoop (blks : Array IxCC.X86.Exe.Shell.Block) :
    Nat → Nat → ByteArray → Array Nat → Array ShellFixupClean →
    ByteArray × Array Nat × Array ShellFixupClean
  | 0, _, w, offs, fs => (w, offs, fs)
  | fuel + 1, i, w, offs, fs =>
    if h : i < blks.size then
      let b := blks[i]
      let offs' := offs.push w.size
      let (w1, fs1) := encodeShellInstrsLoop b.instructions b.instructions.size 0 w fs
      let tBase := w1.size
      let tc := IxCC.X86.Encode.encodeTerminator b.terminator
      let w2 := wAppend w1 tc.bytes
      let fs2 := pushEncodeFixups tBase tc.fixups tc.fixups.size 0 fs1
      encodeShellBlocksLoop blks fuel (i + 1) w2 offs' fs2
    else (w, offs, fs)

private def patchShellFixupsLoop (fs : Array ShellFixupClean) (offs : Array Nat) :
    Nat → Nat → ByteArray → Array (Nat × String) →
    Except String (ByteArray × Array (Nat × String))
  | 0, _, text, calls => .ok (text, calls)
  | fuel + 1, i, text, calls =>
    if h : i < fs.size then
      let f := fs[i]
      if f.isExport then
        patchShellFixupsLoop fs offs fuel (i + 1) text (calls.push (f.offset, f.symbol))
      else
        match offs[f.block.toNat]? with
        | none => .error "the shell does not encode"
        | some target =>
          let disp := Int.ofNat target - Int.ofNat (f.offset + 4)
          if !IxCC.X86.Encode.fitsSigned32 disp then .error "the shell does not encode"
          else match patchSigned32Clean text f.offset disp with
            | .error e => .error e
            | .ok text' => patchShellFixupsLoop fs offs fuel (i + 1) text' calls
    else .ok (text, calls)

private def encodeShellClean (prog : IxCC.X86.Exe.Shell.Program) :
    Except String (ByteArray × Array (Nat × String)) :=
  if !shellProgCfgOk prog then .error "the shell does not encode"
  else
    let (rawText, offs, fixups) :=
      encodeShellBlocksLoop prog.blocks prog.blocks.size 0
        (wEmpty (prog.blocks.size * 32 + 256)) (Array.mkEmpty prog.blocks.size) #[]
    patchShellFixupsLoop fixups offs fixups.size 0 rawText #[]

/-! ## Layout, Patching, Packed `ET_EXEC` Assembly & Fail-Closed Readback Check -/

private def apartClean (size : Nat) (seg : Nat × Nat) : Bool :=
  decide (fileBase + size ≤ seg.1) || decide (seg.1 + seg.2 ≤ fileBase)

private def rodataApartClean (roSize : Nat) (seg : Nat × Nat) : Bool :=
  decide (rodataBase + alignUpClean roSize 0x1000 ≤ seg.1) ||
    decide (seg.1 + seg.2 ≤ rodataBase)

private def segmentsOkClean : List (Nat × Nat) → Bool
  | [] => true
  | [(a, n)] => a % 0x1000 == 0 && decide (0 < n) && decide (a + n ≤ 2 ^ 47)
  | (a, n) :: (b, m) :: rest =>
    a % 0x1000 == 0 && decide (0 < n) && decide (a + n ≤ b) && segmentsOkClean ((b, m) :: rest)

private def allApartClean (size : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | s :: rest => if apartClean size s then allApartClean size rest else false

private def allRodataApartClean (roSize : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | s :: rest => if rodataApartClean roSize s then allRodataApartClean roSize rest else false

private def lookupOffsetClean (sym : String) : List (String × Nat) → Option Nat
  | [] => none
  | (s, off) :: rest => if s == sym then some off else lookupOffsetClean sym rest

private structure ResolvedCallClean where
  symbol : String
  field  : Nat
  target : Nat
  ret    : Nat

private def patchExportCallsLoop (calls : Array (Nat × String)) (offsets : List (String × Nat))
    (textOff textSz shellOff : Nat) :
    Nat → Nat → ByteArray → List ResolvedCallClean →
    Except String (ByteArray × List ResolvedCallClean)
  | 0, _, text, acc => .ok (text, acc.reverse)
  | fuel + 1, i, text, acc =>
    if h : i < calls.size then
      let (field, sym) := calls[i]
      match lookupOffsetClean sym offsets with
      | none => .error s!"the object does not export {sym}"
      | some target =>
        let ret := fileBase + shellOff + field + 4
        if !(fileBase + textOff + textSz ≤ ret && ret < dataBase) then
          .error "the layout does not keep the driver contract"
        else
          let disp := Int.ofNat (textOff + target) - Int.ofNat (shellOff + field + 4)
          if !IxCC.X86.Encode.fitsSigned32 disp then
            .error "the layout does not keep the driver contract"
          else match patchSigned32Clean text field disp with
            | .error e => .error e
            | .ok text' =>
              let rc : ResolvedCallClean :=
                { symbol := sym, field := shellOff + field, target, ret }
              patchExportCallsLoop calls offsets textOff textSz shellOff fuel (i + 1) text' (rc :: acc)
    else .ok (text, acc.reverse)

private def callNamesMatchClean : List ResolvedCallClean → List String → Bool
  | [], [] => true
  | c :: cs, s :: ss => if c.symbol == s then callNamesMatchClean cs ss else false
  | _, _ => false

private structure PhdrSpecClean where
  kind  : Nat
  flags : Nat
  off   : Nat
  addr  : Nat
  fsize : Nat
  msize : Nat
  align : Nat

private def mapSegPhdrs : List (Nat × Nat) → List PhdrSpecClean
  | [] => []
  | (a, sz) :: rest =>
    { kind := 1, flags := 6, off := 0, addr := a, fsize := 0, msize := sz, align := 0x1000 } ::
      mapSegPhdrs rest

private def buildPhdrsClean (segments : List (Nat × Nat))
    (noteOff noteSz roOff roSz fileSize : Nat) : List PhdrSpecClean :=
  let pFile : PhdrSpecClean :=
    { kind := 1, flags := 5, off := 0, addr := fileBase, fsize := fileSize, msize := fileSize, align := 0x1000 }
  let pRo : List PhdrSpecClean :=
    if roSz > 0 then
      [{ kind := 1, flags := 4, off := roOff, addr := rodataBase, fsize := roSz, msize := roSz, align := 0x1000 }]
    else []
  let pTail : List PhdrSpecClean :=
    [{ kind := 4, flags := 4, off := noteOff, addr := fileBase + noteOff, fsize := noteSz, msize := noteSz, align := 4 },
     { kind := 0x6474e551, flags := 6, off := 0, addr := 0, fsize := 0, msize := 0, align := 16 }]
  pFile :: (pRo ++ mapSegPhdrs segments ++ pTail)

private def writePhdrsLoop (w : ByteArray) : List PhdrSpecClean → ByteArray
  | [] => w
  | p :: rest =>
    let w := pushU32LE w p.kind
    let w := pushU32LE w p.flags
    let w := pushU64LE w p.off
    let w := pushU64LE w p.addr
    let w := pushU64LE w p.addr
    let w := pushU64LE w p.fsize
    let w := pushU64LE w p.msize
    let w := pushU64LE w p.align
    writePhdrsLoop w rest

private def verifyOnePhdr (exe : ByteArray) (off : Nat) (p : PhdrSpecClean) : Bool :=
  u32AtEq exe off p.kind &&
  u32AtEq exe (off + 4) p.flags &&
  u64AtEq exe (off + 8) p.off &&
  u64AtEq exe (off + 16) p.addr &&
  u64AtEq exe (off + 24) p.addr &&
  u64AtEq exe (off + 32) p.fsize &&
  u64AtEq exe (off + 40) p.msize &&
  u64AtEq exe (off + 48) p.align

private def verifyPhdrsLoop (exe : ByteArray) (off : Nat) : List PhdrSpecClean → Bool
  | [] => true
  | p :: rest => if verifyOnePhdr exe off p then verifyPhdrsLoop exe (off + 56) rest else false

private def verifyCallsLoop (exe : ByteArray) (textOff : Nat) : List ResolvedCallClean → Bool
  | [] => true
  | c :: rest =>
    if c.field < 1 || exe[c.field - 1]? != some 0xe8 then false
    else match readU32LE exe c.field with
      | none => false
      | some raw =>
        let disp : Int := if raw < 2147483648 then (raw : Int) else (raw : Int) - 4294967296
        let landed : Int := ((fileBase + c.field + 4 : Nat) : Int) + disp
        let expected : Int := ((fileBase + textOff + c.target : Nat) : Int)
        if landed == expected then verifyCallsLoop exe textOff rest else false

private def verifyExeHeaderClean (exe : ByteArray) (entryAddr phCount : Nat) : Bool :=
  bytesSliceEq exe 0 elf64Ident &&
  u16AtEq exe 16 2 && u16AtEq exe 18 62 && u32AtEq exe 20 1 &&
  u64AtEq exe 24 entryAddr && u64AtEq exe 32 64 && u64AtEq exe 40 0 &&
  u32AtEq exe 48 0 && u16AtEq exe 52 64 && u16AtEq exe 54 56 &&
  u16AtEq exe 56 phCount && u16AtEq exe 58 64 && u16AtEq exe 60 0 && u16AtEq exe 62 0

private def verifyExeClean (exe : ByteArray) (phdrs : List PhdrSpecClean)
    (noteOff : Nat) (note : ByteArray)
    (textOff : Nat) (text : ByteArray)
    (roOff : Nat) (rodata : Option ByteArray)
    (dataOff : Nat) (data : ByteArray)
    (shellOff : Nat) (shell : ByteArray)
    (calls : List ResolvedCallClean) : Bool :=
  let fileSize := shellOff + shell.size
  let roSz := match rodata with | some r => r.size | none => 0
  exe.size == fileSize && exe.size ≥ 64 &&
  verifyExeHeaderClean exe (fileBase + shellOff) phdrs.length &&
  verifyPhdrsLoop exe 64 phdrs &&
  zerosBetweenClean exe (noteOff + note.size) textOff &&
  zerosBetweenClean exe (textOff + text.size) roOff &&
  zerosBetweenClean exe (roOff + roSz) dataOff &&
  zerosBetweenClean exe (dataOff + data.size) shellOff &&
  bytesSliceEq exe noteOff note &&
  bytesSliceEq exe textOff text &&
  (match rodata with | none => true | some ro => bytesSliceEq exe roOff ro) &&
  bytesSliceEq exe dataOff data &&
  bytesSliceEq exe shellOff shell &&
  verifyCallsLoop exe textOff calls

private def assembleExeBytes (phdrs : List PhdrSpecClean)
    (noteOff : Nat) (note : ByteArray)
    (textOff : Nat) (text : ByteArray)
    (roOff : Nat) (rodata : Option ByteArray)
    (dataOff : Nat) (data : ByteArray)
    (shellOff : Nat) (shell : ByteArray) : ByteArray :=
  let fileSize := shellOff + shell.size
  let w := wAppend (wEmpty (fileSize + 16)) elf64Ident
  let w := pushU16LE w 2
  let w := pushU16LE w 62
  let w := pushU32LE w 1
  let w := pushU64LE w (fileBase + shellOff)
  let w := pushU64LE w 64
  let w := pushU64LE w 0
  let w := pushU32LE w 0
  let w := pushU16LE w 64
  let w := pushU16LE w 56
  let w := pushU16LE w phdrs.length
  let w := pushU16LE w 64
  let w := pushU16LE w 0
  let w := pushU16LE w 0
  let w := writePhdrsLoop w phdrs
  let w := wAppend (padToClean w noteOff) note
  let w := wAppend (padToClean w textOff) text
  let w := match rodata with
    | some ro => if ro.size > 0 then wAppend (padToClean w roOff) ro else w
    | none => w
  let w := wAppend (padToClean w dataOff) data
  wAppend (padToClean w shellOff) shell

private def buildFrameParts (exeKind : UInt8) (root : String) (arity : Nat)
    (result : ResultKind) (layout : Layout) (dataAddr : Nat) :
    ByteArray × IxCC.X86.Exe.Shell.Program :=
  if exeKind == 0 then
    (IxCC.X86.Exe.Cells.dataBytes arity dataAddr,
     IxCC.X86.Exe.Cells.shell { arity, result, root, layout, data := dataAddr })
  else if exeKind == 1 || exeKind == 3 then
    (IxCC.X86.Exe.Bytes.dataBytes dataAddr,
     IxCC.X86.Exe.Bytes.shell { result, root, layout, data := dataAddr })
  else
    (IxCC.X86.Exe.dataBytes arity dataAddr,
     IxCC.X86.Exe.shell { arity, result, root, layout, data := dataAddr })

private def finishExeBuild (exeKind : UInt8) (root : String) (arity : Nat)
    (result : ResultKind) (layout : Layout) (segments : List (Nat × Nat))
    (exports : List String) (parts : ObjPartsClean) :
    Except String (String × ByteArray) :=
  let roSz := match parts.rodata with | some r => r.size | none => 0
  let hasRodata := roSz > 0
  let phnum := 3 + segments.length + (if hasRodata then 1 else 0)
  let noteOff := 64 + phnum * 56
  let textOff := alignUpClean (noteOff + parts.note.size) 64
  let roOff := if hasRodata then alignUpClean (textOff + parts.text.size) 0x1000
               else textOff + parts.text.size
  let dataOff := if hasRodata then alignUpClean (roOff + roSz) 0x1000
                 else alignUpClean (roOff + roSz) 8
  let (dataBytes, shellProg) :=
    buildFrameParts exeKind root arity result layout (fileBase + dataOff)
  let shellOff := alignUpClean (dataOff + dataBytes.size) 16
  match encodeShellClean shellProg with
  | .error e => .error e
  | .ok (rawShell, exportCalls) =>
    let fileSize := shellOff + rawShell.size
    if !allApartClean fileSize segments then
      .error s!"the file ({fileSize} bytes) does not fit below the stack and region"
    else if hasRodata && !(decide (fileBase + fileSize ≤ rodataBase) &&
        decide (rodataBase + alignUpClean roSz 0x1000 ≤ dataBase) &&
        allRodataApartClean roSz segments) then
      .error s!"the file ({fileSize} bytes) does not fit below the stack and region"
    else
      match patchExportCallsLoop exportCalls parts.offsets textOff parts.text.size shellOff
          exportCalls.size 0 rawShell [] with
      | .error e => .error e
      | .ok (patchedShell, resolvedCalls) =>
        if !callNamesMatchClean resolvedCalls exports then
          .error "the written executable does not pass its check"
        else
          let phdrs := buildPhdrsClean segments noteOff parts.note.size roOff roSz fileSize
          let exe := assembleExeBytes phdrs noteOff parts.note textOff parts.text
            roOff parts.rodata dataOff dataBytes shellOff patchedShell
          if !verifyExeClean exe phdrs noteOff parts.note textOff parts.text
              roOff parts.rodata dataOff dataBytes shellOff patchedShell resolvedCalls then
            .error "the written executable does not pass its check"
          else
            let kindLabel :=
              if exeKind == 0 then "cells-argv"
              else if exeKind == 1 || exeKind == 3 then "stdin-bytes"
              else "plain-argv"
            .ok (kindLabel, exe)

private def buildExeClean (exeKind : UInt8) (obj : ByteArray) (root : String)
    (arity : Nat) (result : ResultKind) (layout : Layout) :
    Except String (String × ByteArray) :=
  if !layout.check then
    .error "the stack must be a multiple of 16 of at least 8192 bytes, the region at least 4096 bytes, and the two together at most 2^40 bytes"
  else if (exeKind == 0 || exeKind == 2) && !(arity ≤ 5) then
    .error s!"the root takes {arity} parameters; the shell passes at most 5"
  else
    let resOk := match result with
      | .nat => true
      | .enum n => decide (0 < n) && decide (n < 2 ^ 31)
    if !resOk then .error "an enumeration result needs at least one constructor"
    else if exeKind > 3 then .error s!"exe: unknown exeKind {exeKind}"
    else
      let segments := layout.segments
      if !segmentsOkClean segments then
        .error "the zero-filled segments must be page-aligned, nonempty, in increasing order without overlap, and below 2^47"
      else
        let exports := [initSymbol, root]
        match parseObjectClean obj exports with
        | .error e => .error e
        | .ok parts => finishExeBuild exeKind root arity result layout segments exports parts

/-! ## Request Decoding & Stage 21 Entry Point -/

private structure ExeMeta where
  stackBytes  : UInt64
  regionBytes : UInt64
  exeKind     : UInt8
  arity       : Nat
  result      : ResultKind
  rootSymbol  : String

private def parseExeTail (tail : ByteArray) : Except String ExeMeta :=
  if tail.size < 27 then .error s!"exe: truncated exeTail ({tail.size} bytes, need >= 27)"
  else match readU64LE tail 0 with
    | none => .error "exe: truncated exeTail header"
    | some stackBytes =>
      match readU64LE tail 8 with
      | none => .error "exe: truncated exeTail header"
      | some regionBytes =>
        match readU32LE tail 19 with
        | none => .error "exe: truncated exeTail header"
        | some enumCtors =>
          match readU32LE tail 23 with
          | none => .error "exe: truncated exeTail header"
          | some symLen =>
            if 27 + symLen != tail.size then
              .error s!"exe: exeTail length mismatch (expected {27 + symLen}, got {tail.size})"
            else
              let exeKind := tail.get! 16
              let arity := (tail.get! 17).toNat
              let resKind := tail.get! 18
              let resOpt : Option ResultKind :=
                match resKind with
                | 0 => some .nat
                | 1 => some (.enum enumCtors)
                | _ => none
              match resOpt with
              | none => .error s!"exe: invalid resultKind tag {resKind}"
              | some result =>
                match String.fromUTF8? (sliceBytes tail 27 (27 + symLen)) with
                | none => .error "exe: invalid UTF-8 rootSymbol"
                | some rootSymbol =>
                  .ok { stackBytes, regionBytes, exeKind, arity, result, rootSymbol }

def stageExeRun (req : ByteArray) : ByteArray :=
  match rBytes req 0 with
  | .err e => encodeError 2 e
  | .ok exeTail o1 =>
    match rBytes req o1 with
    | .err e => encodeError 2 e
    | .ok elfBytes o2 =>
      if o2 != req.size then encodeError 2 s!"exe: trailing bytes ({req.size - o2})"
      else match parseExeTail exeTail with
        | .error e => encodeError 2 e
        | .ok em =>
          let dflt : Layout := {}
          let layout : Layout :=
            { stack := if em.stackBytes == 0 then dflt.stack else em.stackBytes.toNat
              region := if em.regionBytes == 0 then dflt.region else em.regionBytes.toNat }
          match buildExeClean em.exeKind elfBytes em.rootSymbol em.arity em.result layout with
          | .error e => encodeError 1 s!"exe.write: {e}"
          | .ok (kindLabel, exeBytes) =>
            let stats := s!"exe ({kindLabel}): root={em.rootSymbol} arity={em.arity} elf={exeBytes.size}B"
            encodeResponse 0 stats exeBytes

end IxCC.Bootstrap.SelfHost.StageExe
