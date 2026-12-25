import IxOS.Format

/-!
# ELF64 Relocatable Object (`.o`) → `.ixsip` Compiler / Packager (`IxOS.ElfPack`)

Compiles a shell-less x86-64 ELF64 relocatable object `.o`—emitted either by
`ixcc compile <closure.ixe> -o <prog.o>` or by a freestanding C/asm SIP toolchain—into a
validated, position-independent `.ixsip` binary image (`IxOS.Format.IxSipImage`):

1. **Zero external dependencies**: pure `Init` Lean ELF64 parser (`ET_REL`, `EM_X86_64`).
2. **Canonical position-independent `.text` + `.rodata`**:
   - Maps `R_X86_64_PLT32` (4) and `R_X86_64_PC32` (2) relocations targeting the 9 fixed
     runtime service stubs (`ixos_yield`, `ixos_slab_alloc`, `ixos_slab_free`, `ixos_ipc_send`,
     `ixos_ipc_recv`, `ixos_freeze_arena`, `ixos_drop_arena`, `ixos_io`, `ixos_exit`) into
     canonical `E8 00 00 00 00` placeholders + strictly sorted `StubReloc` entries;
   - Statically resolves internal `.text`-to-`.text` PC32 calls and `.text`-to-`.rodata`
     RIP-relative references using the canonical page-aligned layout
     `rodataOffset = alignUp text.length 4096` (so `.rodata` sits on its own `PROT_READ`
     page at a fixed position-independent displacement from `.text` in both `ixosd` and
     standalone ELF64 executables);
   - Fails closed on any unknown external symbol, unsupported relocation type, or invalid
     `call rel32` site.
3. **Multi-entrypoint export**:
   - Supports explicit `--entry sym=targetHex[:pure|monadic]` specs (plus optional `--init sym`
     for `cx_init`), or auto-exports global `STT_FUNC` symbols in `.text`.
   - Validates the resulting `IxSipImage` through the verified `IxOS.Format.validateImage`
     before emitting bytes via `IxOS.Format.encodeImage`.
-/

set_option autoImplicit false

namespace IxOS.ElfPack

open IxOS
open IxOS.Format

/-- Align `n` upward to a multiple of `align` (power-of-2 / positive). -/
def alignUp (n align : Nat) : Nat :=
  if align == 0 then n else ((n + align - 1) / align) * align

/-- Map the 17 canonical IxOS runtime stub C symbol names to `StubId`. -/
def stubOfSymbol? : String → Option StubId
  | "ixos_yield"          => some .yield
  | "ixos_slab_alloc"     => some .slabAlloc
  | "ixos_slab_free"      => some .slabFree
  | "ixos_ipc_send"       => some .ipcSend
  | "ixos_ipc_recv"       => some .ipcRecv
  | "ixos_freeze_arena"   => some .freezeArena
  | "ixos_drop_arena"     => some .dropArena
  | "ixos_io"             => some .io
  | "ixos_exit"           => some .exit
  | "ixos_lookup_entry"   => some .lookupEntry
  | "ixos_spawn"          => some .spawn
  | "ixos_kill"           => some .kill
  | "ixos_load_code"      => some .loadCode
  | "ixos_open_chan"      => some .openChan
  | "ixos_spawn_typed"    => some .spawnTyped
  | "ixos_ipc_recv_any"   => some .ipcRecvAny
  | "ixos_open_chan_peer" => some .openChanPeer
  | _                     => none

/-! ## Little-Endian Helpers Over `ByteArray` -/

private def readU16 (bs : ByteArray) (off : Nat) : Option Nat :=
  if off + 2 ≤ bs.size then
    some ((bs.get! off).toNat + 256 * (bs.get! (off + 1)).toNat)
  else none

private def readU32 (bs : ByteArray) (off : Nat) : Option Nat :=
  if off + 4 ≤ bs.size then
    some (
      (bs.get! off).toNat +
      256 * (bs.get! (off + 1)).toNat +
      65536 * (bs.get! (off + 2)).toNat +
      16777216 * (bs.get! (off + 3)).toNat)
  else none

private def readU64 (bs : ByteArray) (off : Nat) : Option Nat := do
  let lo ← readU32 bs off
  let hi ← readU32 bs (off + 4)
  some (lo + (2 ^ 32) * hi)

private def readI64 (bs : ByteArray) (off : Nat) : Option Int := do
  let u ← readU64 bs off
  if u < 2 ^ 63 then some (Int.ofNat u)
  else some ((Int.ofNat u) - (Int.ofNat (2 ^ 64)))

private def readCString (bs : ByteArray) (off : Nat) : String := Id.run do
  let mut out : ByteArray := ByteArray.empty
  let mut i := off
  while i < bs.size do
    let b := bs.get! i
    if b == 0 then break
    out := out.push b
    i := i + 1
  return String.fromUTF8! out

private def sliceBytes (bs : ByteArray) (off len : Nat) : Option ByteArray :=
  if off + len ≤ bs.size then some (bs.extract off (off + len)) else none

/-! ## Minimal ELF64 Structures -/

structure ElfShdr where
  nameOff : Nat
  shType  : Nat
  flags   : Nat
  addr    : Nat
  offset  : Nat
  size    : Nat
  link    : Nat
  info    : Nat
  addralign : Nat
  entsize : Nat
  name    : String := ""
  deriving Repr, Inhabited

structure ElfSym where
  name    : String
  info    : Nat
  shndx   : Nat
  value   : Nat
  size    : Nat
  deriving Repr, Inhabited

def ElfSym.bind (s : ElfSym) : Nat := s.info / 16
def ElfSym.symType (s : ElfSym) : Nat := s.info % 16

structure ElfRela where
  offset : Nat
  symIdx : Nat
  rType  : Nat
  addend : Int
  deriving Repr, Inhabited

/-- User-supplied entrypoint export specification for `packElfObject`. -/
structure ExportRequest where
  symbol     : String
  targetAddr : Digest
  kind       : EntryKind := .monadic
  params     : List ParamSpec := []
  retType    : Digest := Digest.ofNats 0 0 0 1
  deriving Repr, Inhabited

/-- Packager options for `.o` → `.ixsip`. -/
structure PackOptions where
  envRoot       : Digest := Digest.ofNats 0xE0 0xE1 0xE2 0xE3
  isa           : IsaTier := .x86_64_base
  policy        : CompilePolicyTag := .plainRc
  minStackBytes : UInt32 := 65536
  initSymbol?   : Option String := some "cx_init"
  exports       : List ExportRequest := []
  boundaryTypes : List CanonicalTypeAbi := []
  proof         : AdmissionProof := .devUnsigned
  deriving Repr, Inhabited

/-- Simple deterministic FNV-1a-style 256-bit placeholder digest from a symbol name
(used only when `--entry` omits an explicit 64-hex `targetAddr` during Stage 1 dev). -/
def devDigestOfName (name : String) : Digest := Id.run do
  let bs := name.toUTF8
  let mut h0 : UInt64 := 0xcbf29ce484222325
  let mut h1 : UInt64 := 0x84222325cbf29ce4
  let mut h2 : UInt64 := 0x100000001b301234
  let mut h3 : UInt64 := 0x9e3779b97f4a7c15
  for b in bs.data do
    let v := b.toUInt64
    h0 := (h0 ^^^ v) * 0x100000001b3
    h1 := (h1 ^^^ (v + 0x31)) * 0x100000001b3
    h2 := (h2 ^^^ (v + 0x67)) * 0x100000001b3
    h3 := (h3 ^^^ (v + 0x9d)) * 0x100000001b3
  return { w0 := h0, w1 := h1, w2 := h2, w3 := h3 }

private def parseShdrs (bs : ByteArray) (shoff shentsize shnum shstrndx : Nat) :
    Except String (Array ElfShdr) := do
  if shentsize < 64 then throw "ELF64 shentsize < 64"
  let mut raw : Array ElfShdr := #[]
  for i in List.range shnum do
    let base := shoff + i * shentsize
    let some nameOff := readU32 bs base | throw "truncated shdr name"
    let some shType := readU32 bs (base + 4) | throw "truncated shdr type"
    let some flags := readU64 bs (base + 8) | throw "truncated shdr flags"
    let some addr := readU64 bs (base + 16) | throw "truncated shdr addr"
    let some offset := readU64 bs (base + 24) | throw "truncated shdr offset"
    let some size := readU64 bs (base + 32) | throw "truncated shdr size"
    let some link := readU32 bs (base + 40) | throw "truncated shdr link"
    let some info := readU32 bs (base + 44) | throw "truncated shdr info"
    let some addralign := readU64 bs (base + 48) | throw "truncated shdr align"
    let some entsize := readU64 bs (base + 56) | throw "truncated shdr entsize"
    raw := raw.push { nameOff, shType, flags, addr, offset, size, link, info, addralign, entsize }
  if shstrndx ≥ raw.size then throw "invalid e_shstrndx"
  let strSec := raw[shstrndx]!
  let some strBytes := sliceBytes bs strSec.offset strSec.size | throw "truncated .shstrtab"
  let mut named : Array ElfShdr := #[]
  for s in raw do
    named := named.push { s with name := readCString strBytes s.nameOff }
  return named

private def parseSyms (bs : ByteArray) (shdrs : Array ElfShdr) (symSec : ElfShdr) :
    Except String (Array ElfSym) := do
  if symSec.entsize < 24 then throw "invalid .symtab entsize"
  if symSec.link ≥ shdrs.size then throw "invalid .symtab sh_link"
  let strSec := shdrs[symSec.link]!
  let some strBytes := sliceBytes bs strSec.offset strSec.size | throw "truncated .strtab"
  let count := symSec.size / symSec.entsize
  let mut syms : Array ElfSym := #[]
  for i in List.range count do
    let base := symSec.offset + i * symSec.entsize
    let some nameOff := readU32 bs base | throw "truncated sym name"
    if base + 24 > bs.size then throw "truncated sym entry"
    let info := (bs.get! (base + 4)).toNat
    let some shndx := readU16 bs (base + 6) | throw "truncated sym shndx"
    let some value := readU64 bs (base + 8) | throw "truncated sym value"
    let some size := readU64 bs (base + 16) | throw "truncated sym size"
    syms := syms.push { name := readCString strBytes nameOff, info, shndx, value, size }
  return syms

private def parseRelas (bs : ByteArray) (relaSec : ElfShdr) : Except String (Array ElfRela) := do
  if relaSec.entsize < 24 then throw "invalid .rela.text entsize"
  let count := relaSec.size / relaSec.entsize
  let mut relas : Array ElfRela := #[]
  for i in List.range count do
    let base := relaSec.offset + i * relaSec.entsize
    let some offset := readU64 bs base | throw "truncated rela offset"
    let some rinfo := readU64 bs (base + 8) | throw "truncated rela info"
    let some addend := readI64 bs (base + 16) | throw "truncated rela addend"
    relas := relas.push { offset, symIdx := rinfo / (2 ^ 32), rType := rinfo % (2 ^ 32), addend }
  return relas

private def setU32LE (arr : Array UInt8) (off : Nat) (w : UInt32) : Array UInt8 :=
  let b0 := UInt8.ofNat (w.toNat % 256)
  let b1 := UInt8.ofNat ((w.toNat / 256) % 256)
  let b2 := UInt8.ofNat ((w.toNat / 65536) % 256)
  let b3 := UInt8.ofNat ((w.toNat / 16777216) % 256)
  arr.set! off b0 |>.set! (off + 1) b1 |>.set! (off + 2) b2 |>.set! (off + 3) b3

private def insertSortedReloc (r : StubReloc) : List StubReloc → List StubReloc
  | [] => [r]
  | x :: xs =>
    if r.textOffset.toNat ≤ x.textOffset.toNat then r :: x :: xs
    else x :: insertSortedReloc r xs

/-- Compile/package an x86-64 ELF64 relocatable object `.o` into a validated `.ixsip` image.
Returns `(image, resolvedEntryNames)` where `resolvedEntryNames` pairs each exported symbol
with its 256-bit `targetAddr` for CLI diagnostics. -/
def packElfObject (objBytes : ByteArray) (opts : PackOptions) :
    Except String (IxSipImage × List (String × Digest)) := do
  if objBytes.size < 64 then throw "file too small for ELF64 header"
  if objBytes.get! 0 != 0x7F || objBytes.get! 1 != 0x45 ||
     objBytes.get! 2 != 0x4C || objBytes.get! 3 != 0x46 then
    throw "not an ELF file (bad magic)"
  if objBytes.get! 4 != 2 || objBytes.get! 5 != 1 then
    throw "expected ELF64 little-endian"
  let some eType := readU16 objBytes 16 | throw "truncated e_type"
  let some eMachine := readU16 objBytes 18 | throw "truncated e_machine"
  if eType != 1 then throw s!"expected ET_REL (1), got {eType}"
  if eMachine != 62 then throw s!"expected EM_X86_64 (62), got {eMachine}"
  let some shoff := readU64 objBytes 40 | throw "truncated e_shoff"
  let some shentsize := readU16 objBytes 58 | throw "truncated e_shentsize"
  let some shnum := readU16 objBytes 60 | throw "truncated e_shnum"
  let some shstrndx := readU16 objBytes 62 | throw "truncated e_shstrndx"
  let shdrs ← parseShdrs objBytes shoff shentsize shnum shstrndx

  -- Locate `.text`, optional `.rodata` sections, `.symtab`, and `.rela.text`.
  let mut textIdx? : Option Nat := none
  let mut symIdx? : Option Nat := none
  let mut relaTextIdx? : Option Nat := none
  -- Support merging `.rodata` and `.rodata.*` (e.g., `.rodata.str1.1`) into one `.rodata` blob.
  let mut rodataOffsets : List (Nat × Nat) := [] -- (shndx, offset within merged rodata)
  let mut mergedRodata : ByteArray := ByteArray.empty

  for i in List.range shdrs.size do
    let s := shdrs[i]!
    if s.name == ".text" && s.shType == 1 then
      textIdx? := some i
    else if s.shType == 2 then
      symIdx? := some i
    else if s.name == ".rela.text" && s.shType == 4 then
      relaTextIdx? := some i
    else if (s.name == ".rela.rodata" || s.name.startsWith ".rela.rodata.") && s.shType == 4 && s.size > 0 then
      throw s!"unsupported relocations in '{s.name}' (jump tables or pointer tables in .rodata are forbidden; compile with -fno-jump-tables)"
    else if (s.name == ".rodata" || s.name.startsWith ".rodata.") && s.shType == 1 && s.size > 0 then
      let al := if s.addralign == 0 then 1 else s.addralign
      let padded := alignUp mergedRodata.size al
      while mergedRodata.size < padded do
        mergedRodata := mergedRodata.push 0
      let some secBytes := sliceBytes objBytes s.offset s.size
        | throw s!"truncated section {s.name}"
      rodataOffsets := (i, mergedRodata.size) :: rodataOffsets
      mergedRodata := mergedRodata ++ secBytes

  let some textIdx := textIdx? | throw "missing .text section"
  let some symIdx := symIdx? | throw "missing .symtab section"
  let textSec := shdrs[textIdx]!
  let some textSlice := sliceBytes objBytes textSec.offset textSec.size | throw "truncated .text"
  if textSlice.size == 0 then throw "empty .text section"

  let syms ← parseSyms objBytes shdrs shdrs[symIdx]!
  let rodataBaseOff := alignUp textSlice.size 4096

  let mut textArr : Array UInt8 := textSlice.data
  let mut stubRelocs : List StubReloc := []

  match relaTextIdx? with
  | none => pure ()
  | some rIdx =>
    let relas ← parseRelas objBytes shdrs[rIdx]!
    for rel in relas do
      if rel.symIdx ≥ syms.size then throw s!"relocation symIdx {rel.symIdx} out of bounds"
      let sym := syms[rel.symIdx]!
      -- R_X86_64_PC32 = 2, R_X86_64_PLT32 = 4
      if rel.rType != 2 && rel.rType != 4 then
        throw s!"unsupported x86-64 relocation type {rel.rType} against symbol '{sym.name}' (compile with -fPIE -fno-optimize-sibling-calls, without -fno-plt)"
      if rel.offset + 4 > textArr.size then
        throw s!"relocation offset {rel.offset} out of .text bounds"
      if sym.shndx == 0 then
        -- Undefined external symbol: must be one of the 9 fixed IxOS runtime stubs!
        match stubOfSymbol? sym.name with
        | none =>
          throw s!"forbidden external symbol '{sym.name}' (only the 17 ixos_* runtime stubs are allowed)"
        | some stub =>
          if rel.offset == 0 then throw s!"stub call to '{sym.name}' at offset 0 lacks 0xE8 opcode"
          let callOff := rel.offset - 1
          if textArr[callOff]! != callRel32Opcode then
            throw s!"stub relocation for '{sym.name}' at {rel.offset} must follow 0xE8 (call rel32; compile with -fno-optimize-sibling-calls), found 0x{Nat.toDigits 16 (textArr[callOff]!).toNat |> String.ofList}"
          if rel.addend != -4 then
            throw s!"stub call to '{sym.name}' has non-canonical addend {rel.addend} (expected -4)"
          -- Zero the 4 displacement bytes so pre-relocation `.text` is canonical E8 00 00 00 00.
          textArr := setU32LE textArr rel.offset 0
          stubRelocs := insertSortedReloc { textOffset := UInt32.ofNat callOff, stub := stub } stubRelocs
      else if sym.shndx == textIdx then
        -- Internal `.text`-to-`.text` PC32/PLT32 relocation: statically resolved!
        let target : Int := (sym.value : Int) + rel.addend
        let delta : Int := target - (rel.offset : Int)
        if !fitsInt32 delta then throw s!"internal .text reloc to '{sym.name}' overflows Int32"
        textArr := setU32LE textArr rel.offset (int32ToU32 delta)
      else
        -- Internal `.text`-to-`.rodata` PC32 relocation: statically resolved against `rodataBaseOff`!
        match rodataOffsets.find? (fun p => p.1 == sym.shndx) with
        | some (_, secOffInRodata) =>
          let target : Int := (rodataBaseOff + secOffInRodata + sym.value : Int) + rel.addend
          let delta : Int := target - (rel.offset : Int)
          if !fitsInt32 delta then throw s!"rodata reloc to '{sym.name}' overflows Int32"
          textArr := setU32LE textArr rel.offset (int32ToU32 delta)
        | none =>
          let secName := if sym.shndx < shdrs.size then shdrs[sym.shndx]!.name else s!"#{sym.shndx}"
          throw s!"unsupported relocation to section '{secName}' (symbol '{sym.name}'); SIPs may only reference .text, .rodata, or ixos_* stubs"

  -- Resolve optional `initOffset` (e.g., `cx_init`).
  let findTextSym (name : String) : Option ElfSym :=
    syms.find? fun s => s.name == name && s.shndx == textIdx

  let initOff : UInt32 :=
    match opts.initSymbol? with
    | some initName =>
      match findTextSym initName with
      | some s => UInt32.ofNat s.value
      | none => 0
    | none => 0

  -- Resolve exported entrypoints: explicit list, or auto-discover global functions in `.text`.
  let mut entries : List EntrySpec := []
  let mut resolvedNames : List (String × Digest) := []
  if !opts.exports.isEmpty then
    for req in opts.exports do
      match findTextSym req.symbol with
      | none => throw s!"exported symbol '{req.symbol}' not found in .text"
      | some sym =>
        entries := entries ++
          [{ targetAddr := req.targetAddr
             textOffset := UInt32.ofNat sym.value
             kind := req.kind
             params := req.params
             retType := req.retType }]
        resolvedNames := resolvedNames ++ [(req.symbol, req.targetAddr)]
  else
    for sym in syms do
      -- Global (STB_GLOBAL = 1) function (STT_FUNC = 2) in `.text`, excluding IxCC runtime helpers.
      if sym.shndx == textIdx && sym.bind == 1 && sym.symType == 2 &&
         sym.name != "" && sym.name != "cx_init" && sym.name != "cx_drop" &&
         !sym.name.endsWith ".placed" then
        let ta := devDigestOfName sym.name
        let kind : EntryKind :=
          if stubRelocs.all (fun r => r.stub.isPureAllowed) then .pure else .monadic
        entries := entries ++
          [{ targetAddr := ta
             textOffset := UInt32.ofNat sym.value
             kind := kind
             params := []
             retType := Digest.ofNats 0 0 0 1 }]
        resolvedNames := resolvedNames ++ [(sym.name, ta)]

  if entries.isEmpty then
    throw "no exported entrypoints found in .text (pass --entry <sym>[=<hex64>])"

  let img : IxSipImage :=
    { version := currentVersion
      isa := opts.isa
      policy := opts.policy
      initOffset := initOff
      minStackBytes := opts.minStackBytes
      envRoot := opts.envRoot
      entries := entries
      text := textArr.toList
      rodata := mergedRodata.data.toList
      relocs := stubRelocs
      boundaryTypes := opts.boundaryTypes
      proof := opts.proof }

  if !validateImage img then
    throw "packaged .ixsip image failed IxOS.Format.validateImage (check stack alignment, pure-stub rules, or duplicate targetAddr)"

  return (img, resolvedNames)

end IxOS.ElfPack
