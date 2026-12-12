import IxCC.X86.Exe.Write
import IxCC.X86.Exe.Read
import IxCC.Ixon.PureHash

/-! # Hardened `.ix.cert` v1 ELF64 Certificate Trailer (`BE-1`, `BE-3`)

Implements the red-team-hardened `.ix.cert` v1 ELF64 trailer format:

```text
0x0000 ┌────────────────────────────────────────────────────────────┐
       │ core[0..coreSz): ELF64 header (e_shoff/e_shnum/e_shstrndx  │
       │   patched), PHDRs, .note.ixcc, .text, data, proved shell   │
coreSz ├────────────────────────────────────────────────────────────┤
       │ [coreSz .. alignUp(coreSz, 4096)): strict 0xCC (int3) sled │
pageEnd├────────────────────────────────────────────────────────────┤
       │ .ix.cert (non-alloc SHT_PROGBITS, sh_offset == pageEnd):   │
       │   magic "IXCERT\0\3" | mode 0x01 | kind | route | stack  │
       │   | region | rootNames | claim | cert | env | eqs | shape │
       │   | [in-range theorem address, array-route trap-free only] │
certEnd├────────────────────────────────────────────────────────────┤
       │ .shstrtab ("\x00.ix.cert\x00.shstrtab\x00", 20 bytes)      │
       │ zero pad to 8-byte alignment (0..7 bytes of 0x00)          │
shoff  ├────────────────────────────────────────────────────────────┤
       │ Exact 3-entry ELF64 Section Header Table (192 bytes):      │
       │   [0] SHT_NULL  [1] .ix.cert  [2] .shstrtab (flush at EOF) │
       └────────────────────────────────────────────────────────────┘
```

Properties proved in this module:
- `checkTrailer_core_eq`: zeroing ONLY the 12 shdr bytes `[40..48)`, `[60..62)`,
  `[62..64)` of `image[0..core.size)` reproduces `core` byte-for-byte.
- `checkTrailer_sled_int3`: every byte in the RX page tail
  `[core.size .. alignUp core.size 4096)` is `0xCC` (`int3`), preventing Linux
  `fs/binfmt_elf.c` RX page-tail code smuggling.
- `checkTrailer_payload_eq`: `image[pageEnd .. pageEnd + payload.size)` equals
  `payload` verbatim, starting at a 4096-byte page boundary outside `PT_LOAD[0]`.
- `checkTrailer_flush_eof`: the 3-entry ELF64 section header table ends flush at
  EOF with zero trailing bytes.
- `Payload.decode_encode`: canonical roundtrip for `.ix.cert` v1 payload bytes. -/

set_option autoImplicit false

namespace IxCC

/-- Deterministic static quality metrics computed purely from a replayed
artifact and its checked standalone core executable. -/
structure QualityMetrics where
  /-- Encoded x86-64 `.text` section length in bytes (`a.backend.encoded.text.size`). -/
  codeBytes : Nat
  /-- Static x86 instruction + terminator count across laid-out basic blocks. -/
  staticCost : Nat
  /-- Maximum single-function frame footprint in bytes (checked frame size + 8-byte return address). -/
  maxStackBytes : Nat
  /-- Standalone core ELF64 byte length (`core.size`). -/
  elfBytes : Nat
  /-- Numeric policy tier (`0` = zero-RC / immortal, `1` = plain-RC). -/
  policyTier : Nat
  deriving DecidableEq, Repr, Inhabited

end IxCC

namespace IxCC.X86.Exe.Cert

open IxCC.X86

/-- Page boundary separating `PT_LOAD[0]` from non-alloc `.ix.cert` (4 KiB). -/
def certPageSize : Nat := 0x1000

/-- x86-64 `int3` breakpoint trap byte filling the RX page tail `[coreSz .. pageEnd)`. -/
def trapByte : UInt8 := 0xCC

/-- Exact 8-byte magic header `"IXCERT\0\3"`: format 3, whose mode `0x01` payload records the
trap-allowing route next to the certification level and the certificate's replay route in its
own byte. -/
def certMagic : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x03]

/-- The magic header of format 2 (`"IXCERT\0\2"`), which did not record the replay route:
recognised only to refuse it by name. -/
def certMagicV2 : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x02]

/-- The magic header of format 1 (`"IXCERT\0\1"`), which did not record the trap-allowing route:
recognised only to refuse it by name. -/
def certMagicV1 : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x01]

/-- Packaging mode byte `0x01`: direct `Recheck` witness. -/
def modeRecheck : UInt8 := 0x01

/-- Exact 20-byte `.shstrtab` contents: `"\x00.ix.cert\x00.shstrtab\x00"`. -/
def shstrtabBytes : ByteArray :=
  ByteArray.mk #[
    0x00,
    0x2e, 0x69, 0x78, 0x2e, 0x63, 0x65, 0x72, 0x74, 0x00,
    0x2e, 0x73, 0x68, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00
  ]

/-- ELF64 section header entry size (64 bytes), count (3), and table size (192 bytes). -/
def shdrEntrySize : Nat := 64
def shdrCount : Nat := 3
def shdrTableSize : Nat := shdrCount * shdrEntrySize

/-- Errors produced when attaching, extracting, or validating `.ix.cert` v1 trailers. -/
inductive CertError where
  | coreTooSmall
  | coreHasShdr
  | badShentsize
  | coreTooLarge
  | payloadTooLarge
  | badElf (reason : String)
  | badSled
  | badShstrtab
  | badPadding
  | badMagic
  | oldFormat
  | oldFormatV2
  | unsupportedMode (mode : UInt8)
  | badPayload (reason : String)
  | trailerMismatch
  deriving BEq, Repr, Inhabited

def CertError.render : CertError → String
  | .coreTooSmall => "executable core is smaller than the 64-byte ELF64 header"
  | .coreHasShdr => "executable core already carries ELF section headers"
  | .badShentsize => "executable core ELF header does not set e_shentsize = 64"
  | .coreTooLarge => "executable core exceeds maximum size"
  | .payloadTooLarge => "certificate payload exceeds 4 GiB limit"
  | .badElf r => s!"invalid ELF64 certificate trailer: {r}"
  | .badSled => "RX page tail [coreSz, pageEnd) contains a non-0xCC byte (code smuggling rejected)"
  | .badShstrtab => ".shstrtab bytes do not match exact v1 table"
  | .badPadding => "section header alignment padding contains a non-zero byte"
  | .badMagic => ".ix.cert magic header mismatch (expected IXCERT\\0\\3)"
  | .oldFormat => ".ix.cert format 1 (IXCERT\\0\\1) does not record the trap-allowing route, the \
      target tier or the shape certificate; rebuild it with this ixcc"
  | .oldFormatV2 => ".ix.cert format 2 (IXCERT\\0\\2) does not record the certificate's replay \
      route; rebuild it with this ixcc"
  | .unsupportedMode m => s!"unsupported .ix.cert mode byte {m} (expected 0x01)"
  | .badPayload r => s!"malformed .ix.cert payload: {r}"
  | .trailerMismatch => "certified executable bytes do not match deterministic re-assembly"

/-- Zero ONLY the 12 ELF64 section-header pointer bytes `[40..48)` (`e_shoff`),
`[60..62)` (`e_shnum`), and `[62..64)` (`e_shstrndx`). -/
def zeroShdr (bytes : ByteArray) : ByteArray :=
  if bytes.size < 64 then bytes
  else
    bytes.extract 0 40 ++
      ByteArray.mk (Array.replicate 8 0) ++
      bytes.extract 48 60 ++
      ByteArray.mk (Array.replicate 4 0) ++
      bytes.extract 64 bytes.size

/-- Patch ONLY `[40..48)` (`e_shoff := shoff`), `[60..62)` (`e_shnum := 3`),
and `[62..64)` (`e_shstrndx := 2`) in `core`. -/
def patchShdr (core : ByteArray) (shoff : Nat) : ByteArray :=
  if core.size < 64 then core
  else
    core.extract 0 40 ++
      ByteArray.mk (le64 shoff).toArray ++
      core.extract 48 60 ++
      ByteArray.mk (le16 shdrCount ++ le16 2).toArray ++
      core.extract 64 core.size

/-- Serialize one 64-byte ELF64 section header (`Elf64_Shdr`). -/
def shdrBytes (nameOffset sectionType flags address offset size link info alignment entrySize : Nat) :
    List UInt8 :=
  le32 nameOffset ++ le32 sectionType ++ le64 flags ++ le64 address ++
    le64 offset ++ le64 size ++ le32 link ++ le32 info ++
    le64 alignment ++ le64 entrySize

/-- Exact 192-byte 3-entry ELF64 section header table:
`[0] SHT_NULL`, `[1] .ix.cert` (non-alloc `SHT_PROGBITS` at `pageEnd`),
`[2] .shstrtab` (non-alloc `SHT_STRTAB` at `shstrOff`). -/
def sectionTableBytes (pageEnd payloadSize shstrOff : Nat) : ByteArray :=
  let s0 := shdrBytes 0 0 0 0 0 0 0 0 0 0
  let s1 := shdrBytes 1 1 0 0 pageEnd payloadSize 0 0 8 0
  let s2 := shdrBytes 10 3 0 0 shstrOff shstrtabBytes.size 0 0 1 0
  ByteArray.mk (s0 ++ s1 ++ s2).toArray

/-- Raw assembly of a hardened `.ix.cert` v1 certified executable image from
`core` and `payload`. -/
def attachTrailerRaw (core payload : ByteArray) : ByteArray :=
  let coreSz := core.size
  let pageEnd := alignUp coreSz certPageSize
  let sled := ByteArray.mk (Array.replicate (pageEnd - coreSz) trapByte)
  let shstrOff := pageEnd + payload.size
  let shstrEnd := shstrOff + shstrtabBytes.size
  let shoff := alignUp shstrEnd 8
  let shPad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
  let sht := sectionTableBytes pageEnd payload.size shstrOff
  patchShdr core shoff ++ sled ++ payload ++ shstrtabBytes ++ shPad ++ sht

/-- Attach a hardened `.ix.cert` v1 trailer to a checked standalone executable `core`. -/
def attachTrailer (core payload : ByteArray) : Except CertError ByteArray := do
  unless 64 ≤ core.size do throw .coreTooSmall
  unless zeroShdr core == core do throw .coreHasShdr
  unless ELFRead.natural core 58 2 == some shdrEntrySize do throw .badShentsize
  unless core.size < 2 ^ 40 do throw .coreTooLarge
  unless payload.size < 2 ^ 32 do throw .payloadTooLarge
  pure (attachTrailerRaw core payload)

/-- Check that every byte in `bytes[lo .. hi)` equals `b`. -/
def allByteInRange (bytes : ByteArray) (lo hi : Nat) (b : UInt8) : Bool :=
  if hi ≤ bytes.size && lo ≤ hi then
    (List.range (hi - lo)).all fun k => bytes[lo + k]? == some b
  else false

/-- Strictly parse and extract `(coreSz, payload)` from a hardened `.ix.cert` v1
ELF64 executable image, rejecting any non-`0xCC` RX page-tail byte, non-zero
padding, unexpected section headers, `SHF_ALLOC` flag, unaligned `.ix.cert`, or
trailing bytes past the 3-entry section header table. -/
def extractTrailer (image : ByteArray) : Except CertError (Nat × ByteArray) := do
  let some v := Read.parse image | throw (.badElf "unreadable ELF64 header or program headers")
  let h := v.header
  unless h.sectionEntrySize == shdrEntrySize do
    throw (.badElf s!"e_shentsize = {h.sectionEntrySize}, expected 64")
  unless h.sectionCount == shdrCount do
    throw (.badElf s!"e_shnum = {h.sectionCount}, expected 3")
  unless h.sectionNames == 2 do
    throw (.badElf s!"e_shstrndx = {h.sectionNames}, expected 2")
  unless h.sectionOffset + shdrTableSize == image.size do
    throw (.badElf "section header table does not end flush at EOF")
  let some ph0 := v.programs[0]? | throw (.badElf "missing PT_LOAD[0]")
  unless ph0.kind == 1 && ph0.offset == 0 && ph0.fileSize == ph0.memorySize do
    throw (.badElf "invalid PT_LOAD[0] segment")
  let coreSz := ph0.fileSize
  unless 64 ≤ coreSz && coreSz ≤ image.size do
    throw (.badElf "PT_LOAD[0] fileSize out of range")
  let pageEnd := alignUp coreSz certPageSize
  unless pageEnd ≤ h.sectionOffset do
    throw (.badElf "section table starts before pageEnd")
  let some s0 := ELFRead.sectionHeader image h.sectionOffset
    | throw (.badElf "missing section header 0")
  let some s1 := ELFRead.sectionHeader image (h.sectionOffset + 64)
    | throw (.badElf "missing section header 1")
  let some s2 := ELFRead.sectionHeader image (h.sectionOffset + 128)
    | throw (.badElf "missing section header 2")
  let nullShdr : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  unless s0 == nullShdr do
    throw (.badElf "section header 0 is not SHT_NULL")
  unless s1.nameOffset == 1 && s1.sectionType == 1 && s1.flags == 0 && s1.address == 0 &&
      s1.offset == pageEnd && s1.link == 0 && s1.info == 0 && s1.alignment == 8 &&
      s1.entrySize == 0 do
    throw (.badElf "section header 1 (.ix.cert) violates non-alloc page-aligned layout")
  let certEnd := pageEnd + s1.size
  unless certEnd ≤ h.sectionOffset do
    throw (.badElf ".ix.cert section extends past section header table")
  unless s2.nameOffset == 10 && s2.sectionType == 3 && s2.flags == 0 && s2.address == 0 &&
      s2.offset == certEnd && s2.size == shstrtabBytes.size && s2.link == 0 && s2.info == 0 &&
      s2.alignment == 1 && s2.entrySize == 0 do
    throw (.badElf "section header 2 (.shstrtab) violates exact v1 layout")
  let shstrEnd := certEnd + shstrtabBytes.size
  unless h.sectionOffset == alignUp shstrEnd 8 do
    throw (.badElf "e_shoff is not 8-byte aligned immediately after .shstrtab")
  unless allByteInRange image coreSz pageEnd trapByte do
    throw .badSled
  unless image.extract certEnd shstrEnd == shstrtabBytes do
    throw .badShstrtab
  unless allByteInRange image shstrEnd h.sectionOffset 0 do
    throw .badPadding
  pure (coreSz, image.extract pageEnd certEnd)

/-- Deterministic whole-image check: `image` equals `attachTrailer core payload`
bit-for-bit. -/
def checkTrailer (core payload image : ByteArray) : Bool :=
  match attachTrailer core payload with
  | .ok expected => expected == image
  | .error _ => false

/-! ## `.ix.cert` v1 Payload Codec -/

/-- Executable shell flavor stored in `.ix.cert` v1. -/
inductive ExeKind where
  | plain
  | machine
  /-- A root over standard input (`--stdin`, `X86/Exe/Bytes.lean`). -/
  | bytes
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ExeKind

def toUInt8 : ExeKind → UInt8
  | .plain => 0
  | .machine => 1
  | .bytes => 2

def ofUInt8? : UInt8 → Option ExeKind
  | 0 => some .plain
  | 1 => some .machine
  | 2 => some .bytes
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (k : ExeKind) : ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

end ExeKind

/-- The replay route of a mode `0x01` payload's certificate, recorded as its own byte so the
verifier parses the certificate once by this tag instead of recognising its text: `plain`
(`Recheck.Cert`, zero-RC), `opt` (its LIR-optimised form), `rc` (plain reference counting) and
`rcOpt` (its LIR-optimised form). No route names a big-Nat library. -/
inductive Route where
  | plain
  | opt
  | rc
  | rcOpt
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Route

def toUInt8 : Route → UInt8
  | .plain => 0
  | .opt => 1
  | .rc => 2
  | .rcOpt => 3

def ofUInt8? : UInt8 → Option Route
  | 0 => some .plain
  | 1 => some .opt
  | 2 => some .rc
  | 3 => some .rcOpt
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (r : Route) : ofUInt8? r.toUInt8 = some r := by
  cases r <;> rfl

def render : Route → String
  | .plain => "plain"
  | .opt => "opt"
  | .rc => "rc"
  | .rcOpt => "rc-opt"

end Route

/-- Certification level recorded in a `.ix.cert` trailer (Mode `0x01` byte `[9]` high nibble
and Mode `0x02` header byte `[11]`):
- `replayOnly` (`0`): certificate replay only (stuck-source escape present, e.g. `--bignat`
  or explicit `--uncertified` opt-out).
- `shaped` (`1`): replay + HOOK (a) shape verified (`CompiledSound` /
  `CorrectTodayShippedNoWrong`; no stuck-source escape, source-evaluator relative).
- `grounded` (`2`): replay + HOOK (a) shape + HOOK (b) kernel-meaning grounding verified
  (`Admits ∧ LayoutIs ∧ Tier1 ∧ Tier2`; zero `SrcEval`, zero `goesWrong`). -/
inductive CertLevel where
  | replayOnly
  | shaped
  | grounded
  deriving BEq, DecidableEq, Repr, Inhabited

namespace CertLevel

def toUInt8 : CertLevel → UInt8
  | .replayOnly => 0
  | .shaped => 1
  | .grounded => 2

def ofUInt8? : UInt8 → Option CertLevel
  | 0 => some .replayOnly
  | 1 => some .shaped
  | 2 => some .grounded
  | _ => none

def rank : CertLevel → Nat
  | .replayOnly => 0
  | .shaped => 1
  | .grounded => 2

def max (a b : CertLevel) : CertLevel :=
  if a.rank ≥ b.rank then a else b

def render : CertLevel → String
  | .replayOnly => "replay-only"
  | .shaped => "shaped"
  | .grounded => "grounded"

@[simp] theorem ofUInt8?_toUInt8 (l : CertLevel) : ofUInt8? l.toUInt8 = some l := by
  cases l <;> rfl

/-- The high nibble of the mode `0x01` kind byte: the level in bits 0–1, the trap-allowing route
in bit 2, the x86-64-v3 target in bit 3. -/
def levelNibble (l : CertLevel) (trapAllowed isaV3 : Bool) : UInt8 :=
  l.toUInt8 + (if trapAllowed then 4 else 0) + (if isaV3 then 8 else 0)

theorem pack_kind (k : ExeKind) (l : CertLevel) (t v : Bool) :
    ExeKind.ofUInt8? ((k.toUInt8 + levelNibble l t v * 16) % 16) = some k := by
  cases k <;> cases l <;> cases t <;> cases v <;> rfl

theorem pack_level (k : ExeKind) (l : CertLevel) (t v : Bool) :
    CertLevel.ofUInt8? ((k.toUInt8 + levelNibble l t v * 16) / 16 % 4) = some l := by
  cases k <;> cases l <;> cases t <;> cases v <;> rfl

theorem pack_trap (k : ExeKind) (l : CertLevel) (t v : Bool) :
    decide ((k.toUInt8 + levelNibble l t v * 16) / 16 % 8 ≥ 4) = t := by
  cases k <;> cases l <;> cases t <;> cases v <;> rfl

theorem pack_isa (k : ExeKind) (l : CertLevel) (t v : Bool) :
    decide ((k.toUInt8 + levelNibble l t v * 16) / 16 ≥ 8) = v := by
  cases k <;> cases l <;> cases t <;> cases v <;> rfl

theorem rank_max_left (a b : CertLevel) : a.rank ≤ (max a b).rank := by
  cases a <;> cases b <;> decide

theorem rank_max_right (a b : CertLevel) : b.rank ≤ (max a b).rank := by
  cases a <;> cases b <;> decide

theorem max_eq_right_of_le {a b : CertLevel} (h : a.rank ≤ b.rank) :
    max a b = b := by
  cases a <;> cases b <;> simp [max, rank] at h ⊢

theorem max_eq_replayOnly_iff (a b : CertLevel) :
    max a b = .replayOnly ↔ a = .replayOnly ∧ b = .replayOnly := by
  cases a <;> cases b <;> decide

theorem max_ne_replayOnly_iff (a b : CertLevel) :
    max a b ≠ .replayOnly ↔ a ≠ .replayOnly ∨ b ≠ .replayOnly := by
  cases a <;> cases b <;> decide

end CertLevel

/-- A trap-free claim recorded in a `.ix.cert` payload (`ixcc compile --trap-free`): accepted on
the scalar shape route, or on the array route with the address of the in-range theorem record
that the trap-free decisions read. A verifier re-runs the decisions of the route named. -/
inductive TrapFreeClaim where
  | scalar
  | array (ltThm : Ixon.Address)
  deriving BEq, Repr, Inhabited

/-- Structured contents of the `.ix.cert` v1 section (`mode = 0x01`, direct `Recheck` witness). -/
structure Payload where
  exeKind : ExeKind
  stack : Nat
  region : Nat
  rootNames : List String
  claimBytes : ByteArray
  certBytes : ByteArray
  envBytes : ByteArray
  eqBytes : ByteArray
  certLevel : CertLevel := .replayOnly
  /-- The executable was certified on the trap-allowing route: its source may trap, and it
  reports the trap. Always set for a standard-input executable. -/
  trapAllowed : Bool := false
  /-- The executable was selected for x86-64-v3 (BMI2, ADX) rather than the x86-64 base target:
  the verifier replays for that target and accepts only a program within it. -/
  isaV3 : Bool := false
  /-- The shape producer's certificate (`Shape.Codec.encode`), which the verifier decodes and
  checks at the recorded level and route; empty at `.replayOnly`. -/
  shapeBytes : ByteArray := ByteArray.empty
  /-- The replay route of `certBytes`: the verifier parses the certificate by this tag. -/
  route : Route
  /-- A trap-free claim (`compile --trap-free`), which the verifier re-checks on the route named. -/
  trapFree : Option TrapFreeClaim := none
  deriving BEq, Repr, Inhabited

namespace Payload

/-- Well-formedness bounds for canonical encoding. -/
def WellFormed (p : Payload) : Prop :=
  p.stack < 2 ^ 64 ∧
  p.region < 2 ^ 64 ∧
  p.rootNames.length < 2 ^ 32 ∧
  (∀ s ∈ p.rootNames, s.toUTF8.size < 2 ^ 32) ∧
  p.claimBytes.size < 2 ^ 32 ∧
  p.certBytes.size < 2 ^ 32 ∧
  p.envBytes.size < 2 ^ 32 ∧
  p.eqBytes.size < 2 ^ 32 ∧
  p.shapeBytes.size < 2 ^ 32

private def putBytes (b : ByteArray) : ByteArray :=
  ByteArray.mk (le32 b.size).toArray ++ b

private def putStrings : List String → ByteArray
  | [] => ByteArray.empty
  | s :: rest => putBytes s.toUTF8 ++ putStrings rest

/-- Bits `0x04` (trap-free claimed) and `0x08` (array route) of byte `[9]`. -/
def trapFreeBits : Option TrapFreeClaim → UInt8
  | none => 0
  | some .scalar => 4
  | some (.array _) => 12

/-- The in-range theorem address an array-route claim appends after the equations field. -/
def trapFreeTail : Option TrapFreeClaim → ByteArray
  | some (.array a) => a.hash
  | _ => ByteArray.empty

/-- Canonically serialize a `.ix.cert` v1 payload (`mode = 0x01`).
Byte `[9]` packs `exeKind` in bits 0–1 (`0` = plain, `1` = machine, `2` = bytes), the trap-free
claim in bits 2–3 (`trapFreeBits`) and, in the high nibble, `certLevel` in bits 0–1 (`0` =
replayOnly, `1` = shaped, `2` = grounded), `trapAllowed` in bit 2 and `isaV3` in bit 3. Byte `[10]`
is the replay route (`Route.toUInt8`). An array-route trap-free claim ends the payload with the
32-byte address of its in-range theorem. -/
def encode (p : Payload) : ByteArray :=
  certMagic ++
    ByteArray.mk #[modeRecheck,
      p.exeKind.toUInt8 + trapFreeBits p.trapFree +
        CertLevel.levelNibble p.certLevel p.trapAllowed p.isaV3 * 16,
      p.route.toUInt8] ++
    ByteArray.mk (le64 p.stack ++ le64 p.region ++ le32 p.rootNames.length).toArray ++
    putStrings p.rootNames ++
    putBytes p.claimBytes ++
    putBytes p.certBytes ++
    putBytes p.envBytes ++
    putBytes p.eqBytes ++
    putBytes p.shapeBytes ++
    trapFreeTail p.trapFree

private def getLenBytes (bs : ByteArray) (pos : Nat) : Except CertError (ByteArray × Nat) := do
  let some n := ELFRead.natural bs pos 4 | throw (.badPayload "truncated 32-bit length")
  let start := pos + 4
  let stop := start + n
  unless stop ≤ bs.size do throw (.badPayload "truncated length-prefixed field")
  pure (bs.extract start stop, stop)

private def getStrings (bs : ByteArray) : Nat → Nat → Except CertError (List String × Nat)
  | 0, pos => pure ([], pos)
  | n + 1, pos => do
    let (raw, pos') ← getLenBytes bs pos
    let some s := String.fromUTF8? raw | throw (.badPayload "invalid UTF-8 in root name")
    let (rest, pos'') ← getStrings bs n pos'
    pure (s :: rest, pos'')

/-- Strictly decode a `.ix.cert` v1 payload, rejecting bad magic, unsupported
mode, truncated fields, invalid UTF-8, or trailing bytes. -/
def decode (bs : ByteArray) : Except CertError Payload := do
  unless bs.size ≥ 31 do throw (.badPayload "payload shorter than 31-byte header")
  if bs.extract 0 8 == certMagicV1 then throw .oldFormat
  if bs.extract 0 8 == certMagicV2 then throw .oldFormatV2
  unless bs.extract 0 8 == certMagic do throw .badMagic
  let some mode := bs[8]? | throw .badMagic
  unless mode == modeRecheck do throw (.unsupportedMode mode)
  let some kindByte := bs[9]? | throw (.badPayload "missing exeKind byte")
  let some exeKind := ExeKind.ofUInt8? (kindByte % 4) | throw (.badPayload "invalid exeKind byte")
  let tfBits := kindByte % 16 / 4
  if tfBits == 2 then throw (.badPayload "array-route bit set without the trap-free bit")
  let some certLevel := CertLevel.ofUInt8? (kindByte / 16 % 4)
    | throw (.badPayload "invalid certLevel nibble in exeKind byte")
  let trapAllowed := kindByte / 16 % 8 ≥ 4
  let isaV3 := kindByte / 16 ≥ 8
  let some routeByte := bs[10]? | throw (.badPayload "missing route byte")
  let some route := Route.ofUInt8? routeByte | throw (.badPayload "invalid route byte")
  let some stack := ELFRead.natural bs 11 8 | throw (.badPayload "truncated stack field")
  let some region := ELFRead.natural bs 19 8 | throw (.badPayload "truncated region field")
  let some rootCount := ELFRead.natural bs 27 4 | throw (.badPayload "truncated root count")
  unless rootCount ≤ 1024 do throw (.badPayload "excessive root count")
  let (rootNames, p1) ← getStrings bs rootCount 31
  let (claimBytes, p2) ← getLenBytes bs p1
  let (certBytes, p3) ← getLenBytes bs p2
  let (envBytes, p4) ← getLenBytes bs p3
  let (eqBytes, p5) ← getLenBytes bs p4
  let (shapeBytes, p6) ← getLenBytes bs p5
  let trapFree ← match tfBits with
    | 1 => pure (some .scalar)
    | 3 =>
      let some a := Ixon.Address.ofBytes? (bs.extract p6 bs.size)
        | throw (.badPayload "array-route trap-free claim without a 32-byte in-range theorem address")
      pure (some (.array a))
    | _ => pure none
  let stop := p6 + (trapFreeTail trapFree).size
  unless stop == bs.size do throw (.badPayload "trailing bytes in .ix.cert payload")
  pure { exeKind, stack, region, rootNames, claimBytes, certBytes, envBytes, eqBytes, certLevel,
         trapAllowed, isaV3, shapeBytes, route, trapFree }

end Payload

/-! ## Soundness Theorems for `.ix.cert` v1 Trailer Layout -/

private theorem size_le16 (n : Nat) : (le16 n).length = 2 := by
  simp [le16]

private theorem size_le32 (n : Nat) : (le32 n).length = 4 := by
  simp [le32]

private theorem size_le64 (n : Nat) : (le64 n).length = 8 := by
  simp [le64]

private theorem size_shdrBytes (a b c d e f g h i j : Nat) :
    (shdrBytes a b c d e f g h i j).length = 64 := by
  simp [shdrBytes, size_le32, size_le64]

theorem size_sectionTableBytes (pageEnd payloadSize shstrOff : Nat) :
    (sectionTableBytes pageEnd payloadSize shstrOff).size = shdrTableSize := by
  unfold sectionTableBytes shdrTableSize shdrCount shdrEntrySize
  show (shdrBytes 0 0 0 0 0 0 0 0 0 0 ++
    shdrBytes 1 1 0 0 pageEnd payloadSize 0 0 8 0 ++
    shdrBytes 10 3 0 0 shstrOff shstrtabBytes.size 0 0 1 0).toArray.size = 3 * 64
  simp only [List.size_toArray, List.length_append, size_shdrBytes]

private theorem byteArray_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size :=
  ByteArray.size_append

private theorem byteArray_mk_size (arr : Array UInt8) : (ByteArray.mk arr).size = arr.size := rfl

private theorem byteArray_extract_size (a : ByteArray) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ a.size) :
    (a.extract lo hi).size = hi - lo := by
  rw [ByteArray.size_extract]
  omega

theorem size_patchShdr {core : ByteArray} (h : 64 ≤ core.size) (shoff : Nat) :
    (patchShdr core shoff).size = core.size := by
  have hlt : ¬ core.size < 64 := by omega
  unfold patchShdr
  rw [ite_eq_right hlt]
  simp only [byteArray_size_append, byteArray_mk_size, List.size_toArray, List.length_append,
    size_le64, size_le16]
  rw [byteArray_extract_size core 0 40 (by omega) (by omega)]
  rw [byteArray_extract_size core 48 60 (by omega) (by omega)]
  rw [byteArray_extract_size core 64 core.size (by omega) (Nat.le_refl _)]
  omega

private theorem byteArray_getElem_append_left {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    (a ++ b).data[i]? = a.data[i]? := by
  rw [ByteArray.data_append, Array.getElem?_append_left hi]

private theorem byteArray_getElem_append_right {a b : ByteArray} {i : Nat} (hi : a.size ≤ i) :
    (a ++ b).data[i]? = b.data[i - a.size]? := by
  rw [ByteArray.data_append, Array.getElem?_append_right hi]
  rfl

private theorem byteArray_getElem?_extract {a : ByteArray} {lo hi i : Nat}
    (hlo : lo ≤ hi) (hhi : hi ≤ a.size) (hi' : i < hi - lo) :
    (a.extract lo hi).data[i]? = a.data[lo + i]? := by
  rw [ByteArray.data_extract, Array.getElem?_extract]
  have h1 : i < min hi a.data.size - lo := by
    change hi ≤ a.data.size at hhi
    omega
  rw [ite_eq_left h1]

private theorem byteArray_ext_getElem? {a b : ByteArray}
    (hsz : a.size = b.size) (hget : ∀ i < a.size, a.data[i]? = b.data[i]?) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have h := hget i hi1
    rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at h
    exact Option.some.inj h

theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  have hsz : ((a ++ b).extract 0 a.size).size = a.size := by
    rw [byteArray_extract_size (a ++ b) 0 a.size (Nat.zero_le _) (by rw [byteArray_size_append]; omega)]
    omega
  apply byteArray_ext_getElem? hsz
  intro i hi
  have hi' : i < a.size := by rw [hsz] at hi; exact hi
  rw [byteArray_getElem?_extract (Nat.zero_le _) (by rw [byteArray_size_append]; omega) (by omega)]
  simp only [Nat.zero_add]
  exact byteArray_getElem_append_left hi'

theorem byteArray_extract_append_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have htot : a.size + b.size ≤ (a ++ b ++ c).size := by
    simp only [byteArray_size_append]; omega
  have hsz : ((a ++ b ++ c).extract a.size (a.size + b.size)).size = b.size := by
    rw [byteArray_extract_size _ _ _ (by omega) htot]; omega
  apply byteArray_ext_getElem? hsz
  intro i hi
  have hi' : i < b.size := by rw [hsz] at hi; exact hi
  rw [byteArray_getElem?_extract (by omega) htot (by omega)]
  rw [byteArray_getElem_append_left (by rw [byteArray_size_append]; omega)]
  rw [byteArray_getElem_append_right (by omega)]
  have : a.size + i - a.size = i := by omega
  rw [this]

/-- Zeroing the 12 shdr bytes of `patchShdr core shoff` recovers `core` identically
whenever `core` itself had zeroed shdr bytes (`zeroShdr core = core`). -/
theorem zeroShdr_patchShdr {core : ByteArray} (h64 : 64 ≤ core.size)
    (hz : zeroShdr core = core) (shoff : Nat) :
    zeroShdr (patchShdr core shoff) = core := by
  suffices h : zeroShdr (patchShdr core shoff) = zeroShdr core by rw [h, hz]
  have hlt : ¬ core.size < 64 := by omega
  have hpSz : (patchShdr core shoff).size = core.size := size_patchShdr h64 shoff
  have hzeroSz (x : ByteArray) (hx : 64 ≤ x.size) : (zeroShdr x).size = x.size := by
    unfold zeroShdr
    rw [ite_eq_right (by omega)]
    simp only [byteArray_size_append, byteArray_mk_size, Array.size_replicate]
    rw [byteArray_extract_size x 0 40 (by omega) (by omega)]
    rw [byteArray_extract_size x 48 60 (by omega) (by omega)]
    rw [byteArray_extract_size x 64 x.size (by omega) (Nat.le_refl _)]
    omega
  have hzSz : (zeroShdr (patchShdr core shoff)).size = core.size := by
    rw [hzeroSz _ (by omega), hpSz]
  have h1 : (ByteArray.mk (le64 shoff).toArray).size = 8 := by
    rw [byteArray_mk_size, List.size_toArray, size_le64]
  have h2 : (ByteArray.mk (le16 shdrCount ++ le16 2).toArray).size = 4 := by
    rw [byteArray_mk_size, List.size_toArray, List.length_append, size_le16, size_le16]
  have hz1 : (ByteArray.mk (Array.replicate 8 (0 : UInt8))).size = 8 := by
    rw [byteArray_mk_size, Array.size_replicate]
  have hz2 : (ByteArray.mk (Array.replicate 4 (0 : UInt8))).size = 4 := by
    rw [byteArray_mk_size, Array.size_replicate]
  apply byteArray_ext_getElem? (by rw [hzSz, hzeroSz core h64])
  intro i hi
  have hiCore : i < core.size := by rw [hzSz] at hi; exact hi
  have heq_region (x : ByteArray) (hx : 64 ≤ x.size) (j : Nat) (hj : j < x.size) :
      (zeroShdr x).data[j]? =
        if j < 40 then x.data[j]?
        else if j < 48 then some 0
        else if j < 60 then x.data[j]?
        else if j < 64 then some 0
        else x.data[j]? := by
    unfold zeroShdr
    rw [ite_eq_right (by omega)]
    have s1 : (x.extract 0 40).size = 40 := byteArray_extract_size x 0 40 (by omega) (by omega)
    have s2 : (x.extract 48 60).size = 12 := byteArray_extract_size x 48 60 (by omega) (by omega)
    by_cases c1 : j < 40
    · simp only [c1, ↓reduceIte]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2, hz2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1]; omega)]
      rw [byteArray_getElem_append_left (by omega)]
      rw [byteArray_getElem?_extract (by omega) (by omega) (by omega)]
      simp
    · by_cases c2 : j < 48
      · simp only [c1, c2, ↓reduceIte]
        rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2, hz2]; omega)]
        rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2]; omega)]
        rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1]; omega)]
        rw [byteArray_getElem_append_right (by omega)]
        rw [s1]; simp only [Array.getElem?_replicate]; rw [ite_eq_left (by omega)]
      · by_cases c3 : j < 60
        · simp only [c1, c2, c3, ↓reduceIte]
          rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2, hz2]; omega)]
          rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2]; omega)]
          rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, hz1]; omega)]
          rw [byteArray_size_append, s1, hz1]
          rw [byteArray_getElem?_extract (by omega) (by omega) (by omega)]
          have : 48 + (j - (40 + 8)) = j := by omega
          rw [this]
        · by_cases c4 : j < 64
          · simp only [c1, c2, c3, c4, ↓reduceIte]
            rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, hz1, s2, hz2]; omega)]
            rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, hz1, s2]; omega)]
            simp only [byteArray_size_append, s1, hz1, s2, Array.getElem?_replicate]
            rw [ite_eq_left (by omega)]
          · simp only [c1, c2, c3, c4, ↓reduceIte]
            rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, hz1, s2, hz2]; omega)]
            simp only [byteArray_size_append, s1, hz1, s2, hz2]
            rw [byteArray_getElem?_extract (by omega) (Nat.le_refl _) (by omega)]
            have : 64 + (j - (40 + 8 + 12 + 4)) = j := by omega
            rw [this]
  have hpatch_at (j : Nat) (hj : j < core.size)
      (hkeep : j < 40 ∨ (48 ≤ j ∧ j < 60) ∨ 64 ≤ j) :
      (patchShdr core shoff).data[j]? = core.data[j]? := by
    unfold patchShdr
    rw [ite_eq_right hlt]
    have s1 : (core.extract 0 40).size = 40 := byteArray_extract_size core 0 40 (by omega) (by omega)
    have s2 : (core.extract 48 60).size = 12 := byteArray_extract_size core 48 60 (by omega) (by omega)
    rcases hkeep with c1 | ⟨c2l, c2h⟩ | c3
    · rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1]; omega)]
      rw [byteArray_getElem_append_left (by omega)]
      rw [byteArray_getElem?_extract (by omega) (by omega) (by omega)]
      simp
    · rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2]; omega)]
      rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, h1]; omega)]
      rw [byteArray_size_append, s1, h1]
      rw [byteArray_getElem?_extract (by omega) (by omega) (by omega)]
      have : 48 + (j - (40 + 8)) = j := by omega
      rw [this]
    · rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
      simp only [byteArray_size_append, s1, h1, s2, h2]
      rw [byteArray_getElem?_extract (by omega) (Nat.le_refl _) (by omega)]
      have : 64 + (j - (40 + 8 + 12 + 4)) = j := by omega
      rw [this]
  rw [heq_region (patchShdr core shoff) (by omega) i (by omega)]
  rw [heq_region core h64 i hiCore]
  by_cases c1 : i < 40
  · simp only [c1, ↓reduceIte]; exact hpatch_at i hiCore (Or.inl c1)
  · by_cases c2 : i < 48
    · simp only [c1, c2, ↓reduceIte]
    · by_cases c3 : i < 60
      · simp only [c1, c2, c3, ↓reduceIte]; exact hpatch_at i hiCore (Or.inr (Or.inl ⟨by omega, c3⟩))
      · by_cases c4 : i < 64
        · simp only [c1, c2, c3, c4, ↓reduceIte]
        · simp only [c1, c2, c3, c4, ↓reduceIte]; exact hpatch_at i hiCore (Or.inr (Or.inr (by omega)))

/-- `attachTrailer` always passes `checkTrailer`. -/
theorem checkTrailer_attachTrailer {core payload img : ByteArray}
    (h : attachTrailer core payload = .ok img) :
    checkTrailer core payload img = true := by
  simp [checkTrailer, h]

/-- `checkTrailer` implies `attachTrailer` produced `img` verbatim. -/
theorem checkTrailer_eq_attachTrailer {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) :
    attachTrailer core payload = .ok img := by
  unfold checkTrailer at h
  cases ha : attachTrailer core payload with
  | error e => simp [ha] at h
  | ok expected =>
    simp only [ha, beq_iff_eq] at h
    subst h
    rfl

theorem attachTrailer_parts {core payload img : ByteArray}
    (h : attachTrailer core payload = .ok img) :
    64 ≤ core.size ∧
    zeroShdr core = core ∧
    ELFRead.natural core 58 2 = some shdrEntrySize ∧
    core.size < 2 ^ 40 ∧
    payload.size < 2 ^ 32 ∧
    img = attachTrailerRaw core payload := by
  unfold attachTrailer at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      split at h
      · rename_i h3
        split at h
        · rename_i h4
          split at h
          · rename_i h5
            injection h with himg
            exact ⟨h1, eq_of_beq h2, eq_of_beq h3, h4, h5, himg.symm⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Core integrity theorem**: if `checkTrailer core payload img = true`, then
zeroing ONLY the 12 ELF64 shdr bytes of `img[0..core.size)` reproduces `core`
byte-for-byte. -/
theorem checkTrailer_core_eq {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) :
    zeroShdr (img.extract 0 core.size) = core := by
  obtain ⟨h64, hz, _, _, _, rfl⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  unfold attachTrailerRaw
  dsimp only
  let shoff := alignUp (alignUp core.size certPageSize + payload.size + shstrtabBytes.size) 8
  let p := patchShdr core shoff
  have hpSz : p.size = core.size := size_patchShdr h64 shoff
  have hassoc :
      p ++ ByteArray.mk (Array.replicate (alignUp core.size certPageSize - core.size) trapByte) ++
        payload ++ shstrtabBytes ++
        ByteArray.mk (Array.replicate (shoff - (alignUp core.size certPageSize + payload.size + shstrtabBytes.size)) 0) ++
        sectionTableBytes (alignUp core.size certPageSize) payload.size (alignUp core.size certPageSize + payload.size) =
      p ++ (ByteArray.mk (Array.replicate (alignUp core.size certPageSize - core.size) trapByte) ++
        payload ++ shstrtabBytes ++
        ByteArray.mk (Array.replicate (shoff - (alignUp core.size certPageSize + payload.size + shstrtabBytes.size)) 0) ++
        sectionTableBytes (alignUp core.size certPageSize) payload.size (alignUp core.size certPageSize + payload.size)) := by
    simp [ByteArray.append_assoc]
  change zeroShdr ((p ++ _ ++ _ ++ _ ++ _ ++ _).extract 0 core.size) = core
  rw [hassoc, ← hpSz, byteArray_extract_append_left]
  exact zeroShdr_patchShdr h64 hz shoff

/-- **RX page-tail anti-smuggling theorem**: if `checkTrailer core payload img = true`,
then EVERY byte in `[core.size .. alignUp core.size 4096)` is strictly `0xCC` (`int3`),
so zero `.ix.cert` bytes can ever be mapped executable by Linux `binfmt_elf`. -/
theorem checkTrailer_sled_int3 {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) :
    ∀ i, core.size ≤ i → i < alignUp core.size certPageSize →
      img.data[i]? = some trapByte := by
  obtain ⟨h64, _, _, _, _, rfl⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  intro i hlo hhi
  unfold attachTrailerRaw
  dsimp only
  let pageEnd := alignUp core.size certPageSize
  let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
  let p := patchShdr core shoff
  let sled := ByteArray.mk (Array.replicate (pageEnd - core.size) trapByte)
  have hpSz : p.size = core.size := size_patchShdr h64 shoff
  have hsledSz : sled.size = pageEnd - core.size := by rw [byteArray_mk_size, Array.size_replicate]
  change (p ++ sled ++ payload ++ shstrtabBytes ++ _ ++ _).data[i]? = some trapByte
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz, hsledSz]; omega)]
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz, hsledSz]; omega)]
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz, hsledSz]; omega)]
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz, hsledSz]; omega)]
  rw [byteArray_getElem_append_right (by rw [hpSz]; exact hlo)]
  rw [hpSz]
  simp only [sled, Array.getElem?_replicate]
  rw [ite_eq_left (by omega)]

/-- **Page-aligned payload integrity theorem**: if `checkTrailer core payload img = true`,
then `img[pageEnd .. pageEnd + payload.size)` equals `payload` verbatim, and `pageEnd`
is 4096-byte aligned and `≥ core.size`. -/
theorem checkTrailer_payload_eq {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) :
    let pageEnd := alignUp core.size certPageSize
    core.size ≤ pageEnd ∧ pageEnd % certPageSize = 0 ∧
    img.extract pageEnd (pageEnd + payload.size) = payload := by
  obtain ⟨h64, _, _, _, _, rfl⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  have hpe_ge : core.size ≤ alignUp core.size certPageSize := by
    simp only [alignUp, certPageSize]; omega
  have hpe_mod : alignUp core.size certPageSize % certPageSize = 0 := by
    simp only [alignUp, certPageSize]; omega
  refine ⟨hpe_ge, hpe_mod, ?_⟩
  unfold attachTrailerRaw
  dsimp only
  let pageEnd := alignUp core.size certPageSize
  let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
  let p := patchShdr core shoff
  let sled := ByteArray.mk (Array.replicate (pageEnd - core.size) trapByte)
  have hpSz : p.size = core.size := size_patchShdr h64 shoff
  have hsledSz : sled.size = pageEnd - core.size := by rw [byteArray_mk_size, Array.size_replicate]
  have hprefSz : (p ++ sled).size = pageEnd := by
    rw [byteArray_size_append, hpSz, hsledSz]; omega
  have hassoc :
      p ++ sled ++ payload ++ shstrtabBytes ++
        ByteArray.mk (Array.replicate (shoff - (pageEnd + payload.size + shstrtabBytes.size)) 0) ++
        sectionTableBytes pageEnd payload.size (pageEnd + payload.size) =
      (p ++ sled) ++ payload ++
        (shstrtabBytes ++
          ByteArray.mk (Array.replicate (shoff - (pageEnd + payload.size + shstrtabBytes.size)) 0) ++
          sectionTableBytes pageEnd payload.size (pageEnd + payload.size)) := by
    simp [ByteArray.append_assoc]
  change (p ++ sled ++ payload ++ shstrtabBytes ++ _ ++ _).extract pageEnd (pageEnd + payload.size) = payload
  rw [hassoc, ← hprefSz, byteArray_extract_append_mid]

/-- **Flush-EOF theorem**: if `checkTrailer core payload img = true`, the exact
3-entry ELF64 section header table ends flush at EOF with zero trailing bytes. -/
theorem checkTrailer_flush_eof {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) :
    let pageEnd := alignUp core.size certPageSize
    let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
    img.size = shoff + shdrTableSize := by
  obtain ⟨h64, _, _, _, _, rfl⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  unfold attachTrailerRaw
  dsimp only
  let pageEnd := alignUp core.size certPageSize
  let shstrEnd := pageEnd + payload.size + shstrtabBytes.size
  let shoff := alignUp shstrEnd 8
  change (patchShdr core shoff ++ _ ++ payload ++ shstrtabBytes ++ _ ++ _).size = shoff + shdrTableSize
  simp only [byteArray_size_append, byteArray_mk_size, Array.size_replicate]
  rw [size_patchShdr h64 shoff, size_sectionTableBytes]
  have hpe_ge : core.size ≤ pageEnd := by simp only [pageEnd, alignUp, certPageSize]; omega
  have hsh_ge : pageEnd + payload.size + shstrtabBytes.size ≤ shoff := by
    simp only [shoff, shstrEnd, alignUp]; omega
  change core.size + (pageEnd - core.size) + payload.size + shstrtabBytes.size +
    (shoff - (pageEnd + payload.size + shstrtabBytes.size)) + shdrTableSize = shoff + shdrTableSize
  omega

/-- Byte-level characterization of `patchShdr`: unchanged outside the 12 ELF64
section-header pointer bytes `[40..48)`, `[60..62)`, `[62..64)`. -/
theorem patchShdr_data_getElem? {core : ByteArray} (h64 : 64 ≤ core.size) (shoff j : Nat)
    (hj : j < core.size) :
    (patchShdr core shoff).data[j]? =
      if j < 40 then core.data[j]?
      else if j < 48 then (le64 shoff)[j - 40]?
      else if j < 60 then core.data[j]?
      else if j < 64 then (le16 shdrCount ++ le16 2)[j - 60]?
      else core.data[j]? := by
  have hlt : ¬ core.size < 64 := by omega
  unfold patchShdr
  rw [ite_eq_right hlt]
  have s1 : (core.extract 0 40).size = 40 := byteArray_extract_size core 0 40 (by omega) (by omega)
  have s2 : (core.extract 48 60).size = 12 := byteArray_extract_size core 48 60 (by omega) (by omega)
  have h1 : (ByteArray.mk (le64 shoff).toArray).size = 8 := by
    rw [byteArray_mk_size, List.size_toArray, size_le64]
  have h2 : (ByteArray.mk (le16 shdrCount ++ le16 2).toArray).size = 4 := by
    rw [byteArray_mk_size, List.size_toArray, List.length_append, size_le16, size_le16]
  by_cases c1 : j < 40
  · simp only [c1, ↓reduceIte]
    rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
    rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2]; omega)]
    rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1]; omega)]
    rw [byteArray_getElem_append_left (by omega)]
    rw [byteArray_getElem?_extract (by omega) (by omega) (by omega)]
    simp
  · by_cases c2 : j < 48
    · simp only [c1, c2, ↓reduceIte]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2]; omega)]
      rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1]; omega)]
      rw [byteArray_getElem_append_right (by omega)]
      rw [s1]; exact List.getElem?_toArray
    · by_cases c3 : j < 60
      · simp only [c1, c2, c3, ↓reduceIte]
        rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
        rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2]; omega)]
        rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, h1]; omega)]
        rw [byteArray_size_append, s1, h1]
        rw [byteArray_getElem?_extract (by omega) (by omega) (by omega)]
        have : 48 + (j - (40 + 8)) = j := by omega
        rw [this]
      · by_cases c4 : j < 64
        · simp only [c1, c2, c3, c4, ↓reduceIte]
          rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
          rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, h1, s2]; omega)]
          simp only [byteArray_size_append, s1, h1, s2]
          have : j - (40 + 8 + 12) = j - 60 := by omega
          rw [this]; exact List.getElem?_toArray
        · simp only [c1, c2, c3, c4, ↓reduceIte]
          rw [byteArray_getElem_append_right (by simp only [byteArray_size_append, s1, h1, s2, h2]; omega)]
          simp only [byteArray_size_append, s1, h1, s2, h2]
          rw [byteArray_getElem?_extract (by omega) (Nat.le_refl _) (by omega)]
          have : 64 + (j - (40 + 8 + 12 + 4)) = j := by omega
          rw [this]

/-- In a trailered image passing `checkTrailer`, every byte of `[0..core.size)`
equals `patchShdr core shoff`. -/
theorem checkTrailer_getElem?_core {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) {i : Nat} (hi : i < core.size) :
    let shoff := alignUp (alignUp core.size certPageSize + payload.size + shstrtabBytes.size) 8
    img.data[i]? = (patchShdr core shoff).data[i]? := by
  obtain ⟨h64, _, _, _, _, rfl⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  unfold attachTrailerRaw
  dsimp only
  let pageEnd := alignUp core.size certPageSize
  let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
  let p := patchShdr core shoff
  have hpSz : p.size = core.size := size_patchShdr h64 shoff
  change (p ++ _ ++ payload ++ shstrtabBytes ++ _ ++ _).data[i]? = p.data[i]?
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz]; omega)]
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz]; omega)]
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz]; omega)]
  rw [byteArray_getElem_append_left (by simp only [byteArray_size_append, hpSz]; omega)]
  rw [byteArray_getElem_append_left (by rw [hpSz]; exact hi)]

/-- In a trailered image passing `checkTrailer`, every byte of `core` outside the
12 ELF64 shdr pointer bytes `[40..48)` and `[60..64)` is preserved verbatim. -/
theorem checkTrailer_bytes_eq {core payload img : ByteArray}
    (h : checkTrailer core payload img = true) {i : Nat} (hi : i < core.size)
    (hkeep : i < 40 ∨ (48 ≤ i ∧ i < 60) ∨ 64 ≤ i) :
    img.data[i]? = core.data[i]? := by
  obtain ⟨h64, _, _, _, _, _⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  rw [checkTrailer_getElem?_core h hi, patchShdr_data_getElem? h64 _ i hi]
  rcases hkeep with c1 | ⟨c2l, c2h⟩ | c3
  · simp [c1]
  · have h1 : ¬ i < 40 := by omega
    have h2 : ¬ i < 48 := by omega
    simp [h1, h2, c2h]
  · have h1 : ¬ i < 40 := by omega
    have h2 : ¬ i < 48 := by omega
    have h3 : ¬ i < 60 := by omega
    have h4 : ¬ i < 64 := by omega
    simp [h1, h2, h3, h4]

/-! ## `.ix.cert` Mode `0x02` Succinct / Aggregated Payload Codec

Separates the two cryptographic identities of a shipped `.ix.cert` mode `0x02`
ELF64 executable:
- **Inner `coreHash` (`coreHashOf shipped = some (BLAKE3(zeroShdr(core)))`)**:
  the protocol-independent identity of the compiled machine code proved in-circuit.
- **Outer `envelopeHash` (`envelopeHashOf shipped = BLAKE3(shipped)`)**:
  the CAS address of a specific proof-carrying executable pinning both `coreHash`
  and the exact `CertMode02Payload` bytes (certificate kind, proof protocol,
  layout, static quality metrics, opaque proof bytes, and verification bundle).

Wire format (`mode = 0x02`, fixed 196-byte header followed by two 32-bit
length-prefixed opaque byte fields, zero trailing bytes):
- `[0..8)`: `"IXCERT\0\3"` (`certMagic`)
- `[8]`: `0x02` (`modeSuccinct`)
- `[9]`: `certKind` (`0x00 = soundness`, `0x01 = production`)
- `[10]`: `proofProtocol` (`0x00 = bn254Plonk`, `0x01 = bls12381Groth16`, `0x02 = goldilocksIxAggr2`)
- `[11]`: `certLevel` (`0x00 = replayOnly`, `0x01 = shaped`, `0x02 = grounded`)
- `[12..44)`: `coreHash` (32 bytes)
- `[44..76)`: `claimEnvAddr` (32 bytes)
- `[76..108)`: `roleTableAddr` (32 bytes)
- `[108..140)`: `targetAddr` (32 bytes)
- `[140..148)`: `layout.stack` (`le64`)
- `[148..156)`: `layout.region` (`le64`)
- `[156..164)`: `metrics.codeBytes` (`le64`)
- `[164..172)`: `metrics.staticCost` (`le64`)
- `[172..180)`: `metrics.maxStackBytes` (`le64`)
- `[180..188)`: `metrics.elfBytes` (`le64`)
- `[188..196)`: `metrics.policyTier` (`le64`)
- `[196..]`: `le32 proofBytes.size ++ proofBytes ++ le32 bundleBytes.size ++ bundleBytes` -/

/-- Packaging mode byte `0x02`: succinct / aggregated proof envelope. -/
def modeSuccinct : UInt8 := 0x02

/-- Fixed byte length of the `.ix.cert` mode `0x02` header preceding the two
length-prefixed opaque byte payloads. -/
def mode02HeaderSize : Nat := 196

/-- Cryptographic proof / compression protocol carried in a `.ix.cert` mode `0x02` payload. -/
inductive ProofProtocol where
  | bn254Plonk
  | bls12381Groth16
  | goldilocksIxAggr2
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ProofProtocol

def toUInt8 : ProofProtocol → UInt8
  | .bn254Plonk => 0
  | .bls12381Groth16 => 1
  | .goldilocksIxAggr2 => 2

def ofUInt8? : UInt8 → Option ProofProtocol
  | 0 => some .bn254Plonk
  | 1 => some .bls12381Groth16
  | 2 => some .goldilocksIxAggr2
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (p : ProofProtocol) : ofUInt8? p.toUInt8 = some p := by
  cases p <;> rfl

end ProofProtocol

/-- Certificate tier carried in a `.ix.cert` mode `0x02` payload:
`soundness` (in-band replay-backed envelope, checked by `verify-exe` at the
recorded `certLevel`: replay-only, HOOK (a) shape, or HOOK (a)+(b) grounding;
succinct cryptographic `proofBytes` remain empty and fail closed until wired)
or `production` (reserved for canonical reproducible production proofs, currently
rejected fail-closed). -/
inductive CertKind where
  | soundness
  | production
  deriving BEq, DecidableEq, Repr, Inhabited

namespace CertKind

def toUInt8 : CertKind → UInt8
  | .soundness => 0
  | .production => 1

def ofUInt8? : UInt8 → Option CertKind
  | 0 => some .soundness
  | 1 => some .production
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (k : CertKind) : ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

end CertKind

/-- Structured contents of the `.ix.cert` mode `0x02` section. -/
structure CertMode02Payload where
  /-- Inner protocol-independent core identity `BLAKE3(zeroShdr(core))`. -/
  coreHash : Ixon.Address
  /-- Committed environment Merkle root (`claim.env`). -/
  claimEnvAddr : Ixon.Address
  /-- Committed role-table content address (`claim.roleTable`). -/
  roleTableAddr : Ixon.Address
  /-- Compiled target constant content address (`claim.target`). -/
  targetAddr : Ixon.Address
  /-- Memory layout (`stack` and `region` sizes) bound by `LayoutIs`. -/
  layout : Layout
  /-- Deterministic static quality metrics returned by `verifySound`. -/
  metrics : IxCC.QualityMetrics
  /-- Soundness-only vs. canonical production certificate. -/
  certKind : CertKind
  /-- Proof / compression protocol carried in `proofBytes`. -/
  proofProtocol : ProofProtocol
  /-- Opaque succinct / aggregated proof bytes. -/
  proofBytes : ByteArray
  /-- Opaque minimal verification bundle bytes. -/
  bundleBytes : ByteArray
  /-- Recorded certification level (`replayOnly`, `shaped`, or `grounded`), encoded at byte `[11]`. -/
  certLevel : CertLevel := .replayOnly
  deriving BEq, Repr, Inhabited

/-- Canonical field bounds for `.ix.cert` mode `0x02` encoding. -/
def CertMode02Payload.WellFormed (p : CertMode02Payload) : Prop :=
  p.layout.stack < 2 ^ 64 ∧
  p.layout.region < 2 ^ 64 ∧
  p.metrics.codeBytes < 2 ^ 64 ∧
  p.metrics.staticCost < 2 ^ 64 ∧
  p.metrics.maxStackBytes < 2 ^ 64 ∧
  p.metrics.elfBytes < 2 ^ 64 ∧
  p.metrics.policyTier < 2 ^ 64 ∧
  p.proofBytes.size < 2 ^ 32 ∧
  p.bundleBytes.size < 2 ^ 32

private def putU32Mode02 (n : Nat) : ByteArray :=
  ByteArray.mk (le32 n).toArray

private def putU64Mode02 (n : Nat) : ByteArray :=
  ByteArray.mk (le64 n).toArray

/-- Canonically serialize a `.ix.cert` mode `0x02` payload. -/
def encodeMode02Payload (p : CertMode02Payload) : ByteArray :=
  certMagic ++
    ByteArray.mk #[modeSuccinct, p.certKind.toUInt8, p.proofProtocol.toUInt8, p.certLevel.toUInt8] ++
    p.coreHash.hash ++
    p.claimEnvAddr.hash ++
    p.roleTableAddr.hash ++
    p.targetAddr.hash ++
    putU64Mode02 p.layout.stack ++
    putU64Mode02 p.layout.region ++
    putU64Mode02 p.metrics.codeBytes ++
    putU64Mode02 p.metrics.staticCost ++
    putU64Mode02 p.metrics.maxStackBytes ++
    putU64Mode02 p.metrics.elfBytes ++
    putU64Mode02 p.metrics.policyTier ++
    putU32Mode02 p.proofBytes.size ++
    p.proofBytes ++
    putU32Mode02 p.bundleBytes.size ++
    p.bundleBytes

private def getLenBytesMode02 (bs : ByteArray) (pos : Nat) : Except CertError (ByteArray × Nat) := do
  let some n := ELFRead.natural bs pos 4 | throw (.badPayload "truncated 32-bit length")
  let start := pos + 4
  let stop := start + n
  unless stop ≤ bs.size do throw (.badPayload "truncated length-prefixed field")
  pure (bs.extract start stop, stop)

/-- Strictly decode a `.ix.cert` mode `0x02` payload, rejecting bad magic,
wrong mode byte, invalid enum tags, non-zero reserved byte, truncated fields,
or trailing bytes. -/
def decodeMode02Payload (bs : ByteArray) : Except CertError CertMode02Payload := do
  unless mode02HeaderSize ≤ bs.size do
    throw (.badPayload "mode 0x02 payload shorter than 196-byte header")
  unless bs.extract 0 8 == certMagic do throw .badMagic
  let some mode := bs[8]? | throw .badMagic
  unless mode == modeSuccinct do throw (.unsupportedMode mode)
  let some kindByte := bs[9]? | throw (.badPayload "missing certKind byte")
  let some certKind := CertKind.ofUInt8? kindByte | throw (.badPayload "invalid certKind byte")
  let some protoByte := bs[10]? | throw (.badPayload "missing proofProtocol byte")
  let some proofProtocol := ProofProtocol.ofUInt8? protoByte
    | throw (.badPayload "invalid proofProtocol byte")
  let some levelByte := bs[11]? | throw (.badPayload "missing certLevel byte")
  let some certLevel := CertLevel.ofUInt8? levelByte
    | throw (.badPayload "invalid certLevel byte in mode 0x02 header")
  let some coreHash := Ixon.Address.ofBytes? (bs.extract 12 44)
    | throw (.badPayload "invalid coreHash")
  let some claimEnvAddr := Ixon.Address.ofBytes? (bs.extract 44 76)
    | throw (.badPayload "invalid claimEnvAddr")
  let some roleTableAddr := Ixon.Address.ofBytes? (bs.extract 76 108)
    | throw (.badPayload "invalid roleTableAddr")
  let some targetAddr := Ixon.Address.ofBytes? (bs.extract 108 140)
    | throw (.badPayload "invalid targetAddr")
  let some stack := ELFRead.natural bs 140 8 | throw (.badPayload "truncated layout.stack")
  let some region := ELFRead.natural bs 148 8 | throw (.badPayload "truncated layout.region")
  let some codeBytes := ELFRead.natural bs 156 8 | throw (.badPayload "truncated metrics.codeBytes")
  let some staticCost := ELFRead.natural bs 164 8 | throw (.badPayload "truncated metrics.staticCost")
  let some maxStackBytes := ELFRead.natural bs 172 8
    | throw (.badPayload "truncated metrics.maxStackBytes")
  let some elfBytes := ELFRead.natural bs 180 8 | throw (.badPayload "truncated metrics.elfBytes")
  let some policyTier := ELFRead.natural bs 188 8 | throw (.badPayload "truncated metrics.policyTier")
  let (proofBytes, p1) ← getLenBytesMode02 bs 196
  let (bundleBytes, p2) ← getLenBytesMode02 bs p1
  unless p2 == bs.size do throw (.badPayload "trailing bytes in mode 0x02 payload")
  pure {
    coreHash
    claimEnvAddr
    roleTableAddr
    targetAddr
    layout := { stack, region }
    metrics := { codeBytes, staticCost, maxStackBytes, elfBytes, policyTier }
    certKind
    proofProtocol
    proofBytes
    bundleBytes
    certLevel
  }

/-- Inner protocol-independent identity `BLAKE3(zeroShdr(core))` extracted from
a shipped `.ix.cert` trailered ELF64 executable via strict `extractTrailer`. -/
def coreHashOf (shipped : ByteArray) : Option Ixon.Address :=
  match extractTrailer shipped with
  | .ok (coreSz, _) => some (Ixon.Address.blake3Pure (zeroShdr (shipped.extract 0 coreSz)))
  | .error _ => none

/-- Outer CAS envelope identity `BLAKE3(shipped)` of a shipped `.ix.cert`
trailered ELF64 executable, pinning both `coreHash` and the exact `.ix.cert`
payload bytes (proof protocol, certificate kind, metrics, proof, bundle). -/
def envelopeHashOf (shipped : ByteArray) : Ixon.Address :=
  Ixon.Address.blake3Pure shipped

/-- Minimal ELF64 header and `PT_LOAD[0]` well-formedness on an un-trailered
core image required for `extractTrailer` to recover `(core.size, payload)`
after `attachTrailer` (automatically satisfied by every `X86.Exe.Checked` core). -/
def CoreElfHeaderOk (core : ByteArray) : Prop :=
  ∃ view, Read.parse core = some view ∧
    64 ≤ view.header.programOffset ∧
    ∃ ph0, view.programs[0]? = some ph0 ∧
      ph0.kind = 1 ∧ ph0.offset = 0 ∧
      ph0.fileSize = core.size ∧ ph0.memorySize = core.size

/-! ## Mode `0x02` Round-Trip and Hash-Identity Soundness Theorems -/

private theorem m02_getElem?_eq_data (a : ByteArray) (i : Nat) : a[i]? = a.data[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a i h, Array.getElem?_eq_getElem (show i < a.data.size from h),
      ByteArray.getElem_eq_getElem_data]
  · rw [getElem?_neg a i h, Array.getElem?_eq_none (show a.data.size ≤ i from Nat.le_of_not_lt h)]

private theorem m02_natural_congr {a b : ByteArray} {off : Nat} :
    ∀ w, (∀ j < w, a[off + j]? = b[off + j]?) →
      ELFRead.natural a off w = ELFRead.natural b off w
  | 0, _ => rfl
  | w + 1, h => by
    unfold ELFRead.natural
    rw [m02_natural_congr w (fun j hj => h j (by omega)), h w (by omega)]

private theorem m02_slice_congr {a b : ByteArray} {off len : Nat}
    (ha : off + len ≤ a.size) (hb : off + len ≤ b.size)
    (h : ∀ j < len, a[off + j]? = b[off + j]?) :
    ELFRead.slice a off len = ELFRead.slice b off len := by
  unfold ELFRead.slice
  rw [ite_eq_left ha, ite_eq_left hb]
  congr 1
  apply byteArray_ext_getElem?
  · rw [byteArray_extract_size a off (off + len) (by omega) ha,
      byteArray_extract_size b off (off + len) (by omega) hb]
  · intro i hi
    have hi' : i < len := by
      rw [byteArray_extract_size a off (off + len) (by omega) ha] at hi; omega
    rw [byteArray_getElem?_extract (by omega) ha (by omega),
      byteArray_getElem?_extract (by omega) hb (by omega)]
    rw [← m02_getElem?_eq_data, ← m02_getElem?_eq_data]
    exact h i hi'

private theorem m02_natural_of_le_mod {a : ByteArray} {off v : Nat} :
    ∀ w, (∀ j < w, a[off + j]? = some (UInt8.ofNat (v / 256 ^ j))) →
      ELFRead.natural a off w = some (v % 256 ^ w)
  | 0, _ => by simp [ELFRead.natural, Nat.mod_one]
  | w + 1, h => by
    unfold ELFRead.natural
    rw [m02_natural_of_le_mod w (fun j hj => h j (by omega)), h w (by omega)]
    simp only [bind, Option.bind, pure, Option.some.injEq, UInt8.toNat_ofNat']
    have hpow : 256 ^ (w + 1) = 256 ^ w * 256 := Nat.pow_succ _ _
    have hdiv := Nat.div_add_mod (v % (256 ^ w * 256)) (256 ^ w)
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hdiv
    rw [hpow, ← hdiv, Nat.mul_comm (256 ^ w), Nat.add_comm]

private theorem m02_natural_of_le {a : ByteArray} {off w v : Nat} (hv : v < 256 ^ w)
    (h : ∀ j < w, a[off + j]? = some (UInt8.ofNat (v / 256 ^ j))) :
    ELFRead.natural a off w = some v := by
  rw [m02_natural_of_le_mod w h, Nat.mod_eq_of_lt hv]

private theorem m02_le16_getElem? (v j : Nat) (hj : j < 2) :
    (le16 v)[j]? = some (UInt8.ofNat (v / 256 ^ j)) := by
  match j with
  | 0 => simp [le16]
  | 1 => simp [le16]

private theorem m02_le32_getElem? (v j : Nat) (hj : j < 4) :
    (le32 v)[j]? = some (UInt8.ofNat (v / 256 ^ j)) := by
  simp [le32, hj]

private theorem m02_le64_getElem? (v j : Nat) (hj : j < 8) :
    (le64 v)[j]? = some (UInt8.ofNat (v / 256 ^ j)) := by
  simp [le64, hj]

private theorem size_putU32Mode02 (n : Nat) : (putU32Mode02 n).size = 4 := by
  simp [putU32Mode02, byteArray_mk_size, size_le32]

private theorem size_putU64Mode02 (n : Nat) : (putU64Mode02 n).size = 8 := by
  simp [putU64Mode02, byteArray_mk_size, size_le64]

private theorem m02_extract_mid_eq {pre mid post : ByteArray} {lo hi : Nat}
    (hlo : pre.size = lo) (hhi : pre.size + mid.size = hi) :
    (pre ++ mid ++ post).extract lo hi = mid := by
  subst hlo; subst hhi
  exact byteArray_extract_append_mid pre mid post

private theorem m02_getElem?_mid {pre mid post : ByteArray} {k : Nat} (hk : k < mid.size) :
    (pre ++ mid ++ post)[pre.size + k]? = mid.data[k]? := by
  rw [m02_getElem?_eq_data]
  rw [byteArray_getElem_append_left (by rw [byteArray_size_append]; omega)]
  rw [byteArray_getElem_append_right (by omega)]
  rw [Nat.add_sub_cancel_left]

private theorem m02_natural_append_le64 (pre post : ByteArray) (v : Nat) (hv : v < 2 ^ 64) :
    ELFRead.natural (pre ++ putU64Mode02 v ++ post) pre.size 8 = some v := by
  apply m02_natural_of_le (by show v < 256 ^ 8; omega)
  intro j hj
  rw [m02_getElem?_mid (by rw [size_putU64Mode02]; exact hj)]
  exact (List.getElem?_toArray).trans (m02_le64_getElem? v j hj)

private theorem m02_natural_append_le32 (pre post : ByteArray) (v : Nat) (hv : v < 2 ^ 32) :
    ELFRead.natural (pre ++ putU32Mode02 v ++ post) pre.size 4 = some v := by
  apply m02_natural_of_le (by show v < 256 ^ 4; omega)
  intro j hj
  rw [m02_getElem?_mid (by rw [size_putU32Mode02]; exact hj)]
  exact (List.getElem?_toArray).trans (m02_le32_getElem? v j hj)

private theorem m02_ba_beq_self (a : ByteArray) : (a == a) = true := by
  show (a.data == a.data) = true; simp

private theorem m02_decode_of_fields {bs : ByteArray} {p : CertMode02Payload} {p1 p2 : Nat}
    (hHdrLe : mode02HeaderSize ≤ bs.size)
    (hMagic : bs.extract 0 8 = certMagic)
    (hByte8 : bs[8]? = some modeSuccinct)
    (hByte9 : bs[9]? = some p.certKind.toUInt8)
    (hByte10 : bs[10]? = some p.proofProtocol.toUInt8)
    (hByte11 : bs[11]? = some p.certLevel.toUInt8)
    (hCoreExt : bs.extract 12 44 = p.coreHash.hash)
    (hEnvExt : bs.extract 44 76 = p.claimEnvAddr.hash)
    (hRoleExt : bs.extract 76 108 = p.roleTableAddr.hash)
    (hTgtExt : bs.extract 108 140 = p.targetAddr.hash)
    (hNatStack : ELFRead.natural bs 140 8 = some p.layout.stack)
    (hNatRegion : ELFRead.natural bs 148 8 = some p.layout.region)
    (hNatCode : ELFRead.natural bs 156 8 = some p.metrics.codeBytes)
    (hNatCost : ELFRead.natural bs 164 8 = some p.metrics.staticCost)
    (hNatMaxStack : ELFRead.natural bs 172 8 = some p.metrics.maxStackBytes)
    (hNatElf : ELFRead.natural bs 180 8 = some p.metrics.elfBytes)
    (hNatTier : ELFRead.natural bs 188 8 = some p.metrics.policyTier)
    (hGetProof : getLenBytesMode02 bs 196 = .ok (p.proofBytes, p1))
    (hGetBundle : getLenBytesMode02 bs p1 = .ok (p.bundleBytes, p2))
    (hBsSize : bs.size = p2) :
    decodeMode02Payload bs = .ok p := by
  unfold decodeMode02Payload
  rw [ite_eq_left hHdrLe]
  rw [hMagic, m02_ba_beq_self, ite_eq_left rfl]
  rw [hByte8]; dsimp only
  rw [show (modeSuccinct == modeSuccinct) = true by simp, ite_eq_left rfl]
  rw [hByte9]; dsimp only
  rw [CertKind.ofUInt8?_toUInt8]; dsimp only
  rw [hByte10]; dsimp only
  rw [ProofProtocol.ofUInt8?_toUInt8]; dsimp only
  rw [hByte11]; dsimp only
  rw [CertLevel.ofUInt8?_toUInt8]; dsimp only
  rw [hCoreExt, Ixon.Address.ofBytes?_hash]; dsimp only
  rw [hEnvExt, Ixon.Address.ofBytes?_hash]; dsimp only
  rw [hRoleExt, Ixon.Address.ofBytes?_hash]; dsimp only
  rw [hTgtExt, Ixon.Address.ofBytes?_hash]; dsimp only
  rw [hNatStack, hNatRegion, hNatCode, hNatCost, hNatMaxStack, hNatElf, hNatTier]; dsimp only
  show (getLenBytesMode02 bs 196 >>= fun x =>
    getLenBytesMode02 bs x.2 >>= fun y =>
    if y.2 == bs.size then pure _ else throw _) = Except.ok p
  rw [hGetProof]
  change (getLenBytesMode02 bs p1 >>= fun y =>
    if y.2 == bs.size then pure _ else throw _) = Except.ok p
  rw [hGetBundle]
  change (if p2 == bs.size then Except.ok _ else throw _) = Except.ok p
  rw [hBsSize, show (p2 == p2) = true by simp, ite_eq_left rfl]

/-- **Exact `.ix.cert` mode `0x02` round-trip theorem**: decoding an encoded
well-formed `CertMode02Payload` recovers the payload identically. -/
theorem decodeMode02Payload_encodeMode02Payload {p : CertMode02Payload}
    (hwf : p.WellFormed) :
    decodeMode02Payload (encodeMode02Payload p) = .ok p := by
  obtain ⟨hStack, hRegion, hCode, hCost, hMaxStack, hElf, hTier, hProof, hBundle⟩ := hwf
  let bs := encodeMode02Payload p
  let bFlags : ByteArray := ByteArray.mk #[modeSuccinct, p.certKind.toUInt8, p.proofProtocol.toUInt8, p.certLevel.toUInt8]
  let bCore := p.coreHash.hash
  let bEnv := p.claimEnvAddr.hash
  let bRole := p.roleTableAddr.hash
  let bTgt := p.targetAddr.hash
  let bStack := putU64Mode02 p.layout.stack
  let bRegion := putU64Mode02 p.layout.region
  let bCode := putU64Mode02 p.metrics.codeBytes
  let bCost := putU64Mode02 p.metrics.staticCost
  let bMaxStack := putU64Mode02 p.metrics.maxStackBytes
  let bElf := putU64Mode02 p.metrics.elfBytes
  let bTier := putU64Mode02 p.metrics.policyTier
  let bProofLen := putU32Mode02 p.proofBytes.size
  let bProof := p.proofBytes
  let bBundleLen := putU32Mode02 p.bundleBytes.size
  let bBundle := p.bundleBytes
  have hSzMagic : certMagic.size = 8 := rfl
  have hSzFlags : bFlags.size = 4 := rfl
  have hSzCore : bCore.size = 32 := p.coreHash.hash_size
  have hSzEnv : bEnv.size = 32 := p.claimEnvAddr.hash_size
  have hSzRole : bRole.size = 32 := p.roleTableAddr.hash_size
  have hSzTgt : bTgt.size = 32 := p.targetAddr.hash_size
  have hSzStack : bStack.size = 8 := size_putU64Mode02 _
  have hSzRegion : bRegion.size = 8 := size_putU64Mode02 _
  have hSzCode : bCode.size = 8 := size_putU64Mode02 _
  have hSzCost : bCost.size = 8 := size_putU64Mode02 _
  have hSzMaxStack : bMaxStack.size = 8 := size_putU64Mode02 _
  have hSzElf : bElf.size = 8 := size_putU64Mode02 _
  have hSzTier : bTier.size = 8 := size_putU64Mode02 _
  have hSzProofLen : bProofLen.size = 4 := size_putU32Mode02 _
  have hSzBundleLen : bBundleLen.size = 4 := size_putU32Mode02 _
  have hBsSize : bs.size = 204 + bProof.size + bBundle.size := by
    change (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++
      bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
      bProofLen ++ bProof ++ bBundleLen ++ bBundle).size = 204 + bProof.size + bBundle.size
    simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore,
      hSzEnv, hSzRole, hSzTgt, hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack, hSzElf,
      hSzTier, hSzProofLen, hSzBundleLen]
    omega
  have hMagic : bs.extract 0 8 = certMagic := by
    have hsplit : bs = certMagic ++ (bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++
        bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
        bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    rw [hsplit, ← hSzMagic, byteArray_extract_append_left]
  have hFlagsSplit : bs = certMagic ++ bFlags ++ (bCore ++ bEnv ++ bRole ++ bTgt ++
      bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
      bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
    simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
      bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
      ByteArray.append_assoc]
  have hByte8 : bs[8]? = some modeSuccinct := by
    rw [hFlagsSplit]
    exact m02_getElem?_mid (pre := certMagic) (mid := bFlags) (k := 0) (by omega)
  have hByte9 : bs[9]? = some p.certKind.toUInt8 := by
    rw [hFlagsSplit]
    exact m02_getElem?_mid (pre := certMagic) (mid := bFlags) (k := 1) (by omega)
  have hByte10 : bs[10]? = some p.proofProtocol.toUInt8 := by
    rw [hFlagsSplit]
    exact m02_getElem?_mid (pre := certMagic) (mid := bFlags) (k := 2) (by omega)
  have hByte11 : bs[11]? = some p.certLevel.toUInt8 := by
    rw [hFlagsSplit]
    exact m02_getElem?_mid (pre := certMagic) (mid := bFlags) (k := 3) (by omega)
  have hCoreExt : bs.extract 12 44 = bCore := by
    have hsplit : bs = (certMagic ++ bFlags) ++ bCore ++ (bEnv ++ bRole ++ bTgt ++
        bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
        bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    rw [hsplit]
    exact m02_extract_mid_eq
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags])
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore])
  have hEnvExt : bs.extract 44 76 = bEnv := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore) ++ bEnv ++ (bRole ++ bTgt ++
        bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
        bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    rw [hsplit]
    exact m02_extract_mid_eq
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore])
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv])
  have hRoleExt : bs.extract 76 108 = bRole := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv) ++ bRole ++ (bTgt ++
        bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
        bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    rw [hsplit]
    exact m02_extract_mid_eq
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv])
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole])
  have hTgtExt : bs.extract 108 140 = bTgt := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole) ++ bTgt ++
        (bStack ++ bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    rw [hsplit]
    exact m02_extract_mid_eq
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole])
      (by simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt])
  have hNatStack : ELFRead.natural bs 140 8 = some p.layout.stack := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt) ++ bStack ++
        (bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt).size = 140 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.layout.stack hStack
  have hNatRegion : ELFRead.natural bs 148 8 = some p.layout.region := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack) ++
        bRegion ++ (bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack).size = 148 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt, hSzStack]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.layout.region hRegion
  have hNatCode : ELFRead.natural bs 156 8 = some p.metrics.codeBytes := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
        bRegion) ++ bCode ++ (bCost ++ bMaxStack ++ bElf ++ bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion).size = 156 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt, hSzStack, hSzRegion]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.metrics.codeBytes hCode
  have hNatCost : ELFRead.natural bs 164 8 = some p.metrics.staticCost := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
        bRegion ++ bCode) ++ bCost ++ (bMaxStack ++ bElf ++ bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++ bCode).size = 164 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
        hSzStack, hSzRegion, hSzCode]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.metrics.staticCost hCost
  have hNatMaxStack : ELFRead.natural bs 172 8 = some p.metrics.maxStackBytes := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
        bRegion ++ bCode ++ bCost) ++ bMaxStack ++ (bElf ++ bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
        bCode ++ bCost).size = 172 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
        hSzStack, hSzRegion, hSzCode, hSzCost]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.metrics.maxStackBytes hMaxStack
  have hNatElf : ELFRead.natural bs 180 8 = some p.metrics.elfBytes := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
        bRegion ++ bCode ++ bCost ++ bMaxStack) ++ bElf ++ (bTier ++
         bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
        bCode ++ bCost ++ bMaxStack).size = 180 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
        hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.metrics.elfBytes hElf
  have hNatTier : ELFRead.natural bs 188 8 = some p.metrics.policyTier := by
    have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
        bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf) ++ bTier ++
        (bProofLen ++ bProof ++ bBundleLen ++ bBundle) := by
      simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
        bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
        ByteArray.append_assoc]
    have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
        bCode ++ bCost ++ bMaxStack ++ bElf).size = 188 := by
      simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
        hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack, hSzElf]
    rw [hsplit, ← hpre]
    exact m02_natural_append_le64 _ _ p.metrics.policyTier hTier
  have hGetProof : getLenBytesMode02 bs 196 = .ok (bProof, 200 + bProof.size) := by
    have hNatLen : ELFRead.natural bs 196 4 = some bProof.size := by
      have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
          bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier) ++ bProofLen ++
          (bProof ++ bBundleLen ++ bBundle) := by
        simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
          bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
          ByteArray.append_assoc]
      have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
          bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier).size = 196 := by
        simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
          hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack, hSzElf, hSzTier]
      rw [hsplit, ← hpre]
      exact m02_natural_append_le32 _ _ bProof.size hProof
    have hExt : bs.extract 200 (200 + bProof.size) = bProof := by
      have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
          bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++ bProofLen) ++ bProof ++
          (bBundleLen ++ bBundle) := by
        simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
          bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
          ByteArray.append_assoc]
      have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
          bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++ bProofLen).size = 200 := by
        simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
          hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack, hSzElf, hSzTier, hSzProofLen]
      rw [hsplit]
      exact m02_extract_mid_eq hpre (by rw [hpre])
    unfold getLenBytesMode02
    rw [hNatLen]; dsimp only
    rw [ite_eq_left (by omega)]
    show Except.ok (bs.extract 200 (200 + bProof.size), 200 + bProof.size) = _
    rw [hExt]
  have hGetBundle : getLenBytesMode02 bs (200 + bProof.size) =
      .ok (bBundle, 204 + bProof.size + bBundle.size) := by
    have hNatLen : ELFRead.natural bs (200 + bProof.size) 4 = some bBundle.size := by
      have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
          bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++ bProofLen ++ bProof) ++
          bBundleLen ++ bBundle := by
        simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
          bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
          ByteArray.append_assoc]
      have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
          bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++ bProofLen ++ bProof).size =
          200 + bProof.size := by
        simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
          hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack, hSzElf, hSzTier, hSzProofLen]
      rw [hsplit, ← hpre]
      exact m02_natural_append_le32 _ _ bBundle.size hBundle
    have hExt : bs.extract (200 + bProof.size + 4) (200 + bProof.size + 4 + bBundle.size) = bBundle := by
      have hsplit : bs = (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++
          bRegion ++ bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++ bProofLen ++ bProof ++
          bBundleLen) ++ bBundle ++ ByteArray.empty := by
        simp [bs, encodeMode02Payload, bFlags, bCore, bEnv, bRole, bTgt, bStack, bRegion,
          bCode, bCost, bMaxStack, bElf, bTier, bProofLen, bProof, bBundleLen, bBundle,
          ByteArray.append_assoc, ByteArray.append_empty]
      have hpre : (certMagic ++ bFlags ++ bCore ++ bEnv ++ bRole ++ bTgt ++ bStack ++ bRegion ++
          bCode ++ bCost ++ bMaxStack ++ bElf ++ bTier ++ bProofLen ++ bProof ++ bBundleLen).size =
          200 + bProof.size + 4 := by
        simp only [byteArray_size_append, hSzMagic, hSzFlags, hSzCore, hSzEnv, hSzRole, hSzTgt,
          hSzStack, hSzRegion, hSzCode, hSzCost, hSzMaxStack, hSzElf, hSzTier, hSzProofLen, hSzBundleLen]
      rw [hsplit]
      exact m02_extract_mid_eq hpre (by rw [hpre])
    unfold getLenBytesMode02
    rw [hNatLen]; dsimp only
    rw [ite_eq_left (by omega)]
    have hstop : 200 + bProof.size + 4 + bBundle.size = 204 + bProof.size + bBundle.size := by omega
    show Except.ok (bs.extract (200 + bProof.size + 4) (200 + bProof.size + 4 + bBundle.size),
      200 + bProof.size + 4 + bBundle.size) = _
    rw [hExt, hstop]
  have hHdrLe : mode02HeaderSize ≤ bs.size := by
    have : mode02HeaderSize = 196 := rfl; omega
  exact m02_decode_of_fields hHdrLe hMagic hByte8 hByte9 hByte10 hByte11
    hCoreExt hEnvExt hRoleExt hTgtExt hNatStack hNatRegion hNatCode hNatCost
    hNatMaxStack hNatElf hNatTier hGetProof hGetBundle hBsSize

/-- Canonical injectivity of `.ix.cert` mode `0x02` encoding on well-formed payloads. -/
theorem encodeMode02Payload_injective {p₁ p₂ : CertMode02Payload}
    (h₁ : p₁.WellFormed) (h₂ : p₂.WellFormed)
    (heq : encodeMode02Payload p₁ = encodeMode02Payload p₂) : p₁ = p₂ := by
  have hd := congrArg decodeMode02Payload heq
  rw [decodeMode02Payload_encodeMode02Payload h₁,
    decodeMode02Payload_encodeMode02Payload h₂] at hd
  exact Except.ok.inj hd

private theorem m02_option_bind_eq {α β : Type} {o : Option α} {f : α → Option β} {a : α}
    (h : o = some a) : (o >>= f) = f a := by
  rw [h]; rfl

private theorem m02_option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem m02_option_mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self,
      m02_option_mapM_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem m02_read_parse_trailer {core payload shipped : ByteArray}
    (h : checkTrailer core payload shipped = true)
    {view : Read.View} (hp : Read.parse core = some view)
    (hpo : 64 ≤ view.header.programOffset) :
    let pageEnd := alignUp core.size certPageSize
    let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
    ∃ view', Read.parse shipped = some view' ∧
      view'.header.entry = view.header.entry ∧
      view'.programs = view.programs ∧
      view'.header.sectionOffset = shoff ∧
      view'.header.sectionEntrySize = shdrEntrySize ∧
      view'.header.sectionCount = shdrCount ∧
      view'.header.sectionNames = 2 := by
  obtain ⟨h64, _, hshent, hcoreLt, hpayLt, _⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  have hflush := checkTrailer_flush_eof h
  let pageEnd := alignUp core.size certPageSize
  let shoff := alignUp (pageEnd + payload.size + shstrtabBytes.size) 8
  have hflush' : shipped.size = shoff + shdrTableSize := hflush
  have hpe : core.size ≤ pageEnd := by simp only [pageEnd, alignUp, certPageSize]; omega
  have hsh : pageEnd + payload.size + shstrtabBytes.size ≤ shoff := by
    simp only [shoff, alignUp]; omega
  have hshipGe : core.size ≤ shipped.size := by
    have : shdrTableSize = 192 := rfl; omega
  have hkeep : ∀ i < core.size, (i < 40 ∨ (48 ≤ i ∧ i < 60) ∨ 64 ≤ i) →
      shipped[i]? = core[i]? := fun i hi hk => by
    rw [m02_getElem?_eq_data, m02_getElem?_eq_data]
    exact checkTrailer_bytes_eq h hi hk
  unfold Read.parse at hp
  obtain ⟨hdr, hhdr, hp⟩ := m02_option_bind_eq_some hp
  obtain ⟨_, hreq, hp⟩ := m02_option_bind_eq_some hp
  obtain ⟨progs, hprogs, hp⟩ := m02_option_bind_eq_some hp
  simp only [Option.pure_def, Option.some.injEq] at hp
  subst hp
  unfold ELFRead.require at hreq
  split at hreq
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨hpent, hpcnt⟩, hpfit⟩ := hcond
    unfold ELFRead.header at hhdr
    obtain ⟨v0, hv0, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v1, hv1, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v2, hv2, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v3, hv3, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v4, hv4, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v5, hv5, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v6, hv6, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v7, hv7, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v8, hv8, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v9, hv9, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v10, hv10, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v11, hv11, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v12, hv12, hhdr⟩ := m02_option_bind_eq_some hhdr
    obtain ⟨v13, hv13, hhdr⟩ := m02_option_bind_eq_some hhdr
    simp only [Option.pure_def, Option.some.injEq] at hhdr
    subst hhdr
    have hv11Eq : v11 = shdrEntrySize := Option.some.inj (hv11.symm.trans hshent)
    have hshLt64 : shoff < 256 ^ 8 := by
      have h1 : shstrtabBytes.size = 20 := rfl
      have h2 : pageEnd ≤ core.size + certPageSize := by
        simp only [pageEnd, alignUp, certPageSize]; omega
      have h3 : shoff ≤ pageEnd + payload.size + shstrtabBytes.size + 8 := by
        simp only [shoff, alignUp]; omega
      have h4 : certPageSize = 4096 := rfl
      omega
    have hnat40 : ELFRead.natural shipped 40 8 = some shoff := by
      apply m02_natural_of_le hshLt64
      intro j hj
      rw [m02_getElem?_eq_data, checkTrailer_getElem?_core h (by omega),
        patchShdr_data_getElem? h64 _ (40 + j) (by omega)]
      have h1 : ¬ 40 + j < 40 := by omega
      have h2 : 40 + j < 48 := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      exact m02_le64_getElem? shoff j hj
    have hnat60 : ELFRead.natural shipped 60 2 = some shdrCount := by
      apply m02_natural_of_le (by show shdrCount < 256 ^ 2; decide)
      intro j hj
      rw [m02_getElem?_eq_data, checkTrailer_getElem?_core h (by omega),
        patchShdr_data_getElem? h64 _ (60 + j) (by omega)]
      have h1 : ¬ 60 + j < 40 := by omega
      have h2 : ¬ 60 + j < 48 := by omega
      have h3 : ¬ 60 + j < 60 := by omega
      have h4 : 60 + j < 64 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp [le16]; omega)]
      exact m02_le16_getElem? shdrCount j hj
    have hnat62 : ELFRead.natural shipped 62 2 = some 2 := by
      apply m02_natural_of_le (by decide)
      intro j hj
      rw [m02_getElem?_eq_data, checkTrailer_getElem?_core h (by omega),
        patchShdr_data_getElem? h64 _ (62 + j) (by omega)]
      have h1 : ¬ 62 + j < 40 := by omega
      have h2 : ¬ 62 + j < 48 := by omega
      have h3 : ¬ 62 + j < 60 := by omega
      have h4 : 62 + j < 64 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      have hsub : 62 + j - 60 = 2 + j := by omega
      rw [hsub, List.getElem?_append_right (by simp [le16])]
      have hlen : (le16 shdrCount).length = 2 := rfl
      rw [hlen, Nat.add_sub_cancel_left]
      exact m02_le16_getElem? 2 j hj
    have hs0 : ELFRead.slice shipped 0 16 = some v0 :=
      (m02_slice_congr (by omega) (by omega) (fun j hj => hkeep (0 + j) (by omega) (.inl (by omega)))).trans hv0
    have hs1 : ELFRead.natural shipped 16 2 = some v1 :=
      (m02_natural_congr 2 (fun j hj => hkeep (16 + j) (by omega) (.inl (by omega)))).trans hv1
    have hs2 : ELFRead.natural shipped 18 2 = some v2 :=
      (m02_natural_congr 2 (fun j hj => hkeep (18 + j) (by omega) (.inl (by omega)))).trans hv2
    have hs3 : ELFRead.natural shipped 20 4 = some v3 :=
      (m02_natural_congr 4 (fun j hj => hkeep (20 + j) (by omega) (.inl (by omega)))).trans hv3
    have hs4 : ELFRead.natural shipped 24 8 = some v4 :=
      (m02_natural_congr 8 (fun j hj => hkeep (24 + j) (by omega) (.inl (by omega)))).trans hv4
    have hs5 : ELFRead.natural shipped 32 8 = some v5 :=
      (m02_natural_congr 8 (fun j hj => hkeep (32 + j) (by omega) (.inl (by omega)))).trans hv5
    have hs7 : ELFRead.natural shipped 48 4 = some v7 :=
      (m02_natural_congr 4 (fun j hj => hkeep (48 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv7
    have hs8 : ELFRead.natural shipped 52 2 = some v8 :=
      (m02_natural_congr 2 (fun j hj => hkeep (52 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv8
    have hs9 : ELFRead.natural shipped 54 2 = some v9 :=
      (m02_natural_congr 2 (fun j hj => hkeep (54 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv9
    have hs10 : ELFRead.natural shipped 56 2 = some v10 :=
      (m02_natural_congr 2 (fun j hj => hkeep (56 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv10
    have hs11 : ELFRead.natural shipped 58 2 = some v11 :=
      (m02_natural_congr 2 (fun j hj => hkeep (58 + j) (by omega) (.inr (.inl ⟨by omega, by omega⟩)))).trans hv11
    let hdr' : ELFRead.Header := ⟨v0, v1, v2, v3, v4, v5, shoff, v7, v8, v9, v10, v11, shdrCount, 2⟩
    have hhdr' : ELFRead.header shipped = some hdr' := by
      unfold ELFRead.header
      simp only [hs0, hs1, hs2, hs3, hs4, hs5, hnat40, hs7, hs8, hs9, hs10, hs11, hnat60, hnat62,
        bind, Option.bind, Option.pure_def]
      rfl
    have hph_eq : ∀ i ∈ List.range v10,
        Read.programHeader shipped (v5 + 56 * i) = Read.programHeader core (v5 + 56 * i) := by
      intro i hi
      have hilt : i < v10 := List.mem_range.mp hi
      have hpo' : 64 ≤ v5 := hpo
      have hfit' : v5 + 56 * i + 56 ≤ core.size := by
        have : v5 + 56 * v10 ≤ core.size := hpfit
        omega
      have hk : ∀ d w, d + w ≤ 56 →
          ELFRead.natural shipped (v5 + 56 * i + d) w = ELFRead.natural core (v5 + 56 * i + d) w := by
        intro d w hdw
        exact m02_natural_congr w (fun j hj => hkeep (v5 + 56 * i + d + j) (by omega) (.inr (.inr (by omega))))
      unfold Read.programHeader
      rw [m02_natural_congr 4 (fun j hj => hkeep (v5 + 56 * i + j) (by omega) (.inr (.inr (by omega)))),
        hk 4 4 (by omega), hk 8 8 (by omega), hk 16 8 (by omega), hk 24 8 (by omega),
        hk 32 8 (by omega), hk 40 8 (by omega), hk 48 8 (by omega)]
    have hprogs' : (List.range v10).mapM (fun i => Read.programHeader shipped (v5 + 56 * i)) = some progs :=
      (m02_option_mapM_congr _ hph_eq).trans hprogs
    have hreq' : ELFRead.require (hdr'.programEntrySize == 56 && decide (hdr'.programCount ≤ 16) &&
        decide (hdr'.programOffset + 56 * hdr'.programCount ≤ shipped.size)) = some () := by
      unfold ELFRead.require
      have hfitC : v5 + 56 * v10 ≤ core.size := hpfit
      have hc : (hdr'.programEntrySize == 56 && decide (hdr'.programCount ≤ 16) &&
          decide (hdr'.programOffset + 56 * hdr'.programCount ≤ shipped.size)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨hpent, hpcnt⟩, by change v5 + 56 * v10 ≤ shipped.size; omega⟩
      rw [hc]; rfl
    refine ⟨⟨hdr', progs⟩, ?_, rfl, rfl, rfl, hv11Eq, rfl, rfl⟩
    unfold Read.parse
    rw [m02_option_bind_eq hhdr', m02_option_bind_eq hreq']
    change ((List.range v10).mapM fun i => Read.programHeader shipped (v5 + 56 * i)) >>= _ = _
    rw [m02_option_bind_eq hprogs']; rfl
  · cases hreq

private theorem m02_sectionHeader_at_shdrBytes {img : ByteArray} {off a b c d e f g h i j : Nat}
    (hbytes : ∀ k < 64, img[off + k]? = (shdrBytes a b c d e f g h i j)[k]?)
    (ha : a < 256 ^ 4) (hb : b < 256 ^ 4) (hc : c < 256 ^ 8) (hd : d < 256 ^ 8)
    (he : e < 256 ^ 8) (hf : f < 256 ^ 8) (hg : g < 256 ^ 4) (hh : h < 256 ^ 4)
    (hi : i < 256 ^ 8) (hj : j < 256 ^ 8) :
    ELFRead.sectionHeader img off = some ⟨a, b, c, d, e, f, g, h, i, j⟩ := by
  have hl4 (n : Nat) : (le32 n).length = 4 := by simp [le32]
  have hl8 (n : Nat) : (le64 n).length = 8 := by simp [le64]
  have hfld (lo w : Nat) (val : Nat) (hval : val < 256 ^ w)
      (heq : ∀ k < w, (shdrBytes a b c d e f g h i j)[lo + k]? = some (UInt8.ofNat (val / 256 ^ k)))
      (hhi : lo + w ≤ 64) :
      ELFRead.natural img (off + lo) w = some val := by
    apply m02_natural_of_le hval
    intro k hk
    have h1 := hbytes (lo + k) (by omega)
    rw [Nat.add_assoc]
    exact h1.trans (heq k hk)
  have hf0 : ELFRead.natural img off 4 = some a := by
    have := hfld 0 4 a ha (fun k hk => by
      simp only [Nat.zero_add, shdrBytes]
      repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
      exact m02_le32_getElem? a k hk) (by decide)
    simpa using this
  have hf1 : ELFRead.natural img (off + 4) 4 = some b := by
    apply hfld 4 4 b hb _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4]), hl4, Nat.add_sub_cancel_left]
    exact m02_le32_getElem? b k hk
  have hf2 : ELFRead.natural img (off + 8) 8 = some c := by
    apply hfld 8 8 c hc _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4]), List.length_append, hl4, hl4]
    have : 8 + k - (4 + 4) = k := by omega
    rw [this]; exact m02_le64_getElem? c k hk
  have hf3 : ELFRead.natural img (off + 16) 8 = some d := by
    apply hfld 16 8 d hd _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 16 + k - (4 + 4 + 8) = k := by omega
    rw [this]; exact m02_le64_getElem? d k hk
  have hf4 : ELFRead.natural img (off + 24) 8 = some e := by
    apply hfld 24 8 e he _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 24 + k - (4 + 4 + 8 + 8) = k := by omega
    rw [this]; exact m02_le64_getElem? e k hk
  have hf5 : ELFRead.natural img (off + 32) 8 = some f := by
    apply hfld 32 8 f hf _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 32 + k - (4 + 4 + 8 + 8 + 8) = k := by omega
    rw [this]; exact m02_le64_getElem? f k hk
  have hf6 : ELFRead.natural img (off + 40) 4 = some g := by
    apply hfld 40 4 g hg _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 40 + k - (4 + 4 + 8 + 8 + 8 + 8) = k := by omega
    rw [this]; exact m02_le32_getElem? g k hk
  have hf7 : ELFRead.natural img (off + 44) 4 = some h := by
    apply hfld 44 4 h hh _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 44 + k - (4 + 4 + 8 + 8 + 8 + 8 + 4) = k := by omega
    rw [this]; exact m02_le32_getElem? h k hk
  have hf8 : ELFRead.natural img (off + 48) 8 = some i := by
    apply hfld 48 8 i hi _ (by decide)
    intro k hk
    simp only [shdrBytes]
    repeat rw [List.getElem?_append_left (by simp [hl4, hl8]; omega)]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 48 + k - (4 + 4 + 8 + 8 + 8 + 8 + 4 + 4) = k := by omega
    rw [this]; exact m02_le64_getElem? i k hk
  have hf9 : ELFRead.natural img (off + 56) 8 = some j := by
    apply hfld 56 8 j hj _ (by decide)
    intro k hk
    simp only [shdrBytes]
    rw [List.getElem?_append_right (by simp [hl4, hl8])]
    simp only [List.length_append, hl4, hl8]
    have : 56 + k - (4 + 4 + 8 + 8 + 8 + 8 + 4 + 4 + 8) = k := by omega
    rw [this]; exact m02_le64_getElem? j k hk
  unfold ELFRead.sectionHeader
  simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, bind, Option.bind, Option.pure_def]

private theorem m02_extractTrailer_of_fields {shipped payload : ByteArray} {view : Read.View}
    {ph0 : Read.ProgramHeader}
    {coreSz pageEnd paySz shstrOff shstrEnd shoff : Nat}
    (hpShip : Read.parse shipped = some view)
    (hshoff : view.header.sectionOffset = shoff)
    (hshent : view.header.sectionEntrySize = shdrEntrySize)
    (hshcnt : view.header.sectionCount = shdrCount)
    (hshstr : view.header.sectionNames = 2)
    (hflush : shipped.size = shoff + shdrTableSize)
    (hph0 : view.programs[0]? = some ph0)
    (hph0Kind : ph0.kind = 1) (hph0Off : ph0.offset = 0)
    (hph0Fs : ph0.fileSize = coreSz) (hph0Ms : ph0.memorySize = coreSz)
    (hpeDef : pageEnd = alignUp coreSz certPageSize)
    (hshstrOffDef : shstrOff = pageEnd + paySz)
    (hshstrEndDef : shstrEnd = shstrOff + shstrtabBytes.size)
    (hshoffDef : shoff = alignUp shstrEnd 8)
    (h64 : 64 ≤ coreSz) (hcoreLe : coreSz ≤ shoff + shdrTableSize)
    (hpeLe : pageEnd ≤ shoff) (hshstrLe : shstrOff ≤ shoff)
    (hs0 : ELFRead.sectionHeader shipped shoff = some ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (hs1 : ELFRead.sectionHeader shipped (shoff + 64) = some ⟨1, 1, 0, 0, pageEnd, paySz, 0, 0, 8, 0⟩)
    (hs2 : ELFRead.sectionHeader shipped (shoff + 128) = some ⟨10, 3, 0, 0, shstrOff, shstrtabBytes.size, 0, 0, 1, 0⟩)
    (hsled : allByteInRange shipped coreSz pageEnd trapByte = true)
    (hshstrEq : shipped.extract shstrOff shstrEnd = shstrtabBytes)
    (hpad : allByteInRange shipped shstrEnd shoff 0 = true)
    (hpayEq : shipped.extract pageEnd shstrOff = payload) :
    extractTrailer shipped = .ok (coreSz, payload) := by
  have hnull : ((⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : ELFRead.SectionHeader) ==
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = true := by decide
  have hshoffEq : (shoff == alignUp shstrEnd 8) = true := by rw [hshoffDef]; simp
  have hshstrChk : (shipped.extract shstrOff shstrEnd == shstrtabBytes) = true := by
    rw [hshstrEq]; exact m02_ba_beq_self shstrtabBytes
  have hcoreChk : (decide (64 ≤ ph0.fileSize) && decide (ph0.fileSize ≤ shoff + shdrTableSize)) = true := by
    simp [hph0Fs, h64, hcoreLe]
  have hph0Chk : (ph0.kind == 1 && ph0.offset == 0 && ph0.fileSize == ph0.memorySize) = true := by
    simp [hph0Kind, hph0Off, hph0Fs, hph0Ms]
  have hs1Chk : ((1 : Nat) == 1 && (1 : Nat) == 1 && (0 : Nat) == 0 && (0 : Nat) == 0 &&
      pageEnd == pageEnd && (0 : Nat) == 0 && (0 : Nat) == 0 && (8 : Nat) == 8 && (0 : Nat) == 0) = true := by simp
  have hs2Chk : ((10 : Nat) == 10 && (3 : Nat) == 3 && (0 : Nat) == 0 && (0 : Nat) == 0 &&
      shstrOff == shstrOff && shstrtabBytes.size == shstrtabBytes.size && (0 : Nat) == 0 && (0 : Nat) == 0 &&
      (1 : Nat) == 1 && (0 : Nat) == 0) = true := by simp
  unfold extractTrailer
  rw [hpShip]; dsimp only
  rw [hshoff, hshent, hshcnt, hshstr, hflush]
  simp only [show (shdrEntrySize == shdrEntrySize) = true by simp,
    show (shdrCount == shdrCount) = true by simp,
    show ((2 : Nat) == 2) = true by simp,
    show (shoff + shdrTableSize == shoff + shdrTableSize) = true by simp, ↓reduceIte]
  rw [hph0]; dsimp only
  simp only [hph0Chk, hcoreChk, ↓reduceIte]
  rw [hph0Fs, ← hpeDef, ite_eq_left hpeLe]
  rw [hs0]; dsimp only
  rw [hs1]; dsimp only
  rw [hs2]; dsimp only
  simp only [hnull, hs1Chk, ↓reduceIte]
  rw [← hshstrOffDef, ite_eq_left hshstrLe]
  simp only [hs2Chk, ↓reduceIte]
  rw [← hshstrEndDef]
  simp only [hshoffEq, hsled, hshstrChk, hpad, ↓reduceIte]
  show Except.ok (coreSz, shipped.extract pageEnd shstrOff) = Except.ok (coreSz, payload)
  rw [hpayEq]

/-- **Generic trailer extraction round-trip** for any core satisfying
`CoreElfHeaderOk core` and any payload attached via `checkTrailer`. -/
theorem extractTrailer_of_coreElfHeaderOk {core payload shipped : ByteArray}
    (hcore : CoreElfHeaderOk core) (h : checkTrailer core payload shipped = true) :
    extractTrailer shipped = .ok (core.size, payload) := by
  obtain ⟨view, hpCore, hpo, ph0, hph0Core, hph0Kind, hph0Off, hph0Fs, hph0Ms⟩ := hcore
  obtain ⟨h64, _, _, hcoreLt, hpayLt, himgEq⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer h)
  have hflush := checkTrailer_flush_eof h
  obtain ⟨view', hpShip, -, hprogsEq, hshoff, hshent, hshcnt, hshstr⟩ :=
    m02_read_parse_trailer h hpCore hpo
  have hph0 : view'.programs[0]? = some ph0 := by rw [hprogsEq]; exact hph0Core
  let pageEnd := alignUp core.size certPageSize
  let shstrOff := pageEnd + payload.size
  let shstrEnd := shstrOff + shstrtabBytes.size
  let shoff := alignUp shstrEnd 8
  have hshstrSz : shstrtabBytes.size = 20 := rfl
  have hpageSz : certPageSize = 4096 := rfl
  have hshtSz : shdrTableSize = 192 := rfl
  have hpeLe : core.size ≤ pageEnd := by simp only [pageEnd, alignUp, certPageSize]; omega
  have hshLe : shstrEnd ≤ shoff := by simp only [shoff, alignUp]; omega
  have hflush' : shipped.size = shoff + shdrTableSize := hflush
  have hpreSz : (patchShdr core shoff ++
      ByteArray.mk (Array.replicate (pageEnd - core.size) trapByte) ++
      payload ++ shstrtabBytes ++
      ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)).size = shoff := by
    simp only [byteArray_size_append, size_patchShdr h64 shoff, byteArray_mk_size, Array.size_replicate]
    omega
  have hshtByte : ∀ k < 192, shipped[shoff + k]? = (sectionTableBytes pageEnd payload.size shstrOff).data[k]? := by
    intro k hk
    rw [himgEq, m02_getElem?_eq_data]
    unfold attachTrailerRaw
    dsimp only
    let pre := patchShdr core shoff ++
      ByteArray.mk (Array.replicate (pageEnd - core.size) trapByte) ++
      payload ++ shstrtabBytes ++
      ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
    have hpreEq : pre.data.size = shoff := hpreSz
    change (pre ++ sectionTableBytes pageEnd payload.size shstrOff).data[shoff + k]? = _
    rw [ByteArray.data_append, Array.getElem?_append_right (by omega), hpreEq, Nat.add_sub_cancel_left]
  have hs0 : ELFRead.sectionHeader shipped shoff = some ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    apply m02_sectionHeader_at_shdrBytes _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro k hk
    rw [hshtByte k (by omega)]
    unfold sectionTableBytes
    rw [List.getElem?_toArray]
    rw [List.getElem?_append_left (by simp [shdrBytes, le32, le64]; omega)]
    rw [List.getElem?_append_left (by simp [shdrBytes, le32, le64]; omega)]
  have hpeBound : pageEnd ≤ core.size + 4096 := by
    change alignUp core.size certPageSize ≤ core.size + 4096
    simp only [alignUp, certPageSize]; omega
  have hs1 : ELFRead.sectionHeader shipped (shoff + 64) =
      some ⟨1, 1, 0, 0, pageEnd, payload.size, 0, 0, 8, 0⟩ := by
    apply m02_sectionHeader_at_shdrBytes _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro k hk
    rw [Nat.add_assoc, hshtByte (64 + k) (by omega)]
    unfold sectionTableBytes
    rw [List.getElem?_toArray]
    rw [List.getElem?_append_left (by simp [shdrBytes, le32, le64]; omega)]
    rw [List.getElem?_append_right (by simp [shdrBytes, le32, le64])]
    have hlen : (shdrBytes 0 0 0 0 0 0 0 0 0 0).length = 64 := by simp [shdrBytes, le32, le64]
    rw [hlen, Nat.add_sub_cancel_left]
  have hs2 : ELFRead.sectionHeader shipped (shoff + 128) =
      some ⟨10, 3, 0, 0, shstrOff, shstrtabBytes.size, 0, 0, 1, 0⟩ := by
    apply m02_sectionHeader_at_shdrBytes _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro k hk
    rw [Nat.add_assoc, hshtByte (128 + k) (by omega)]
    unfold sectionTableBytes
    rw [List.getElem?_toArray]
    rw [List.getElem?_append_right (by simp [shdrBytes, le32, le64])]
    have hlen : (shdrBytes 0 0 0 0 0 0 0 0 0 0 ++
        shdrBytes 1 1 0 0 pageEnd payload.size 0 0 8 0).length = 128 := by
      simp [shdrBytes, le32, le64]
    rw [hlen, Nat.add_sub_cancel_left]
  have hsled : allByteInRange shipped core.size pageEnd trapByte = true := by
    unfold allByteInRange
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    rw [List.all_eq_true]
    intro k hk
    have hlt : k < pageEnd - core.size := List.mem_range.mp hk
    have hget : shipped[core.size + k]? = some trapByte := by
      rw [m02_getElem?_eq_data]
      exact checkTrailer_sled_int3 h (core.size + k) (by omega) (by omega)
    simp [hget]
  have hshstrEq : shipped.extract shstrOff shstrEnd = shstrtabBytes := by
    rw [himgEq]
    unfold attachTrailerRaw
    dsimp only
    let p := patchShdr core shoff
    let sled := ByteArray.mk (Array.replicate (pageEnd - core.size) trapByte)
    let pad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
    let sht := sectionTableBytes pageEnd payload.size shstrOff
    have hpSz : p.size = core.size := size_patchShdr h64 shoff
    have hrep1 : sled.size = pageEnd - core.size := Array.size_replicate
    have haSz : (p ++ sled ++ payload).size = shstrOff := by
      simp only [byteArray_size_append, hpSz, hrep1]; omega
    have hassoc : p ++ sled ++ payload ++ shstrtabBytes ++ pad ++ sht =
        (p ++ sled ++ payload) ++ shstrtabBytes ++ (pad ++ sht) := by
      simp [ByteArray.append_assoc]
    change (p ++ sled ++ payload ++ shstrtabBytes ++ pad ++ sht).extract shstrOff (shstrOff + shstrtabBytes.size) = _
    rw [hassoc, ← haSz, byteArray_extract_append_mid]
  have hpad : allByteInRange shipped shstrEnd shoff 0 = true := by
    unfold allByteInRange
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    rw [List.all_eq_true]
    intro k hk
    have hlt : k < shoff - shstrEnd := List.mem_range.mp hk
    have hget : shipped[shstrEnd + k]? = some 0 := by
      rw [himgEq, m02_getElem?_eq_data]
      unfold attachTrailerRaw
      dsimp only
      let p := patchShdr core shoff
      let sled := ByteArray.mk (Array.replicate (pageEnd - core.size) trapByte)
      let pad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
      have hpSz : p.size = core.size := size_patchShdr h64 shoff
      have hrep1 : sled.size = pageEnd - core.size := Array.size_replicate
      have h1Sz : (p ++ sled ++ payload ++ shstrtabBytes).data.size = shstrEnd := by
        change (p ++ sled ++ payload ++ shstrtabBytes).size = shstrEnd
        simp only [byteArray_size_append, hpSz, hrep1]; omega
      have h2Sz : (p ++ sled ++ payload ++ shstrtabBytes ++ pad).data.size = shoff := by
        change (p ++ sled ++ payload ++ shstrtabBytes ++ pad).size = shoff
        rw [byteArray_size_append]
        have hrep2 : pad.size = shoff - shstrEnd := Array.size_replicate
        change (p ++ sled ++ payload ++ shstrtabBytes).data.size + pad.size = shoff
        rw [h1Sz, hrep2]; omega
      change (p ++ sled ++ payload ++ shstrtabBytes ++ pad ++ _).data[shstrEnd + k]? = some 0
      rw [ByteArray.data_append, Array.getElem?_append_left (by omega)]
      rw [ByteArray.data_append, Array.getElem?_append_right (by omega), h1Sz, Nat.add_sub_cancel_left]
      simp only [pad, Array.getElem?_replicate, ite_eq_left hlt]
    simp [hget]
  exact m02_extractTrailer_of_fields hpShip hshoff hshent hshcnt hshstr hflush'
    hph0 hph0Kind hph0Off hph0Fs hph0Ms rfl rfl rfl rfl h64 (by omega) (by omega) (by omega)
    hs0 hs1 hs2 hsled hshstrEq hpad (checkTrailer_payload_eq h).2.2

/-- **Inner core-hash recovery**: for any well-formed core and any attached
`.ix.cert` trailer payload, `coreHashOf shipped = some (BLAKE3 core)`. -/
theorem coreHashOf_of_checkTrailer {core payload shipped : ByteArray}
    (hcore : CoreElfHeaderOk core) (h : checkTrailer core payload shipped = true) :
    coreHashOf shipped = some (Ixon.Address.blake3Pure core) := by
  unfold coreHashOf
  rw [extractTrailer_of_coreElfHeaderOk hcore h]
  dsimp only
  rw [checkTrailer_core_eq h]

/-- **Injectivity of trailered mode `0x02` images**: identical shipped bytes
uniquely determine both the inner `core` bytes and the decoded `CertMode02Payload`. -/
theorem checkTrailer_mode02_injective
    {core₁ core₂ shipped₁ shipped₂ : ByteArray}
    {p₁ p₂ : CertMode02Payload}
    (hc₁ : CoreElfHeaderOk core₁) (hc₂ : CoreElfHeaderOk core₂)
    (hwf₁ : p₁.WellFormed) (hwf₂ : p₂.WellFormed)
    (h₁ : checkTrailer core₁ (encodeMode02Payload p₁) shipped₁ = true)
    (h₂ : checkTrailer core₂ (encodeMode02Payload p₂) shipped₂ = true)
    (hship : shipped₁ = shipped₂) :
    core₁ = core₂ ∧ p₁ = p₂ := by
  have he₁ := extractTrailer_of_coreElfHeaderOk hc₁ h₁
  have he₂ := extractTrailer_of_coreElfHeaderOk hc₂ h₂
  rw [hship] at he₁
  have hpair : (core₁.size, encodeMode02Payload p₁) = (core₂.size, encodeMode02Payload p₂) :=
    Except.ok.inj (he₁.symm.trans he₂)
  obtain ⟨hsz, hpay⟩ := Prod.mk.inj hpair
  have hcoreEq : core₁ = core₂ := by
    rw [← checkTrailer_core_eq h₁, ← checkTrailer_core_eq h₂, hship, hsz]
  exact ⟨hcoreEq, encodeMode02Payload_injective hwf₁ hwf₂ hpay⟩

/-- **Mode `0x02` inner vs. outer hash separation theorem**:
for any core (`CoreElfHeaderOk core`) shipped under two well-formed mode `0x02`
payloads `p₁`, `p₂` (e.g., carrying different `ProofProtocol`s or `CertKind`s):
1. `coreHashOf shipped₁ = some (BLAKE3 core) = coreHashOf shipped₂` — the inner
   core identity is invariant across proof protocols and payload bytes;
2. `extractTrailer` followed by `decodeMode02Payload` recovers `p₁` and `p₂`
   canonically;
3. `envelopeHashOf shipped = BLAKE3 shipped` uniquely pins the exact
   `CertMode02Payload` (protocol, certificate kind, metrics, proof bytes, bundle
   bytes), barring a BLAKE3 collision on distinct shipped images. -/
theorem checkTrailer_mode02_hashes
    {core shipped₁ shipped₂ : ByteArray}
    {p₁ p₂ : CertMode02Payload}
    (hcore : CoreElfHeaderOk core)
    (hwf₁ : p₁.WellFormed) (hwf₂ : p₂.WellFormed)
    (h₁ : checkTrailer core (encodeMode02Payload p₁) shipped₁ = true)
    (h₂ : checkTrailer core (encodeMode02Payload p₂) shipped₂ = true) :
    coreHashOf shipped₁ = some (Ixon.Address.blake3Pure core) ∧
    coreHashOf shipped₂ = some (Ixon.Address.blake3Pure core) ∧
    coreHashOf shipped₁ = coreHashOf shipped₂ ∧
    (extractTrailer shipped₁ >>= fun (_, bs) => decodeMode02Payload bs) = .ok p₁ ∧
    (extractTrailer shipped₂ >>= fun (_, bs) => decodeMode02Payload bs) = .ok p₂ ∧
    envelopeHashOf shipped₁ = Ixon.Address.blake3Pure shipped₁ ∧
    envelopeHashOf shipped₂ = Ixon.Address.blake3Pure shipped₂ ∧
    (envelopeHashOf shipped₁ = envelopeHashOf shipped₂ →
      p₁ = p₂ ∨
      (shipped₁ ≠ shipped₂ ∧ Ixon.Address.blake3Pure shipped₁ = Ixon.Address.blake3Pure shipped₂)) := by
  have hc₁ := coreHashOf_of_checkTrailer hcore h₁
  have hc₂ := coreHashOf_of_checkTrailer hcore h₂
  have he₁ := extractTrailer_of_coreElfHeaderOk hcore h₁
  have he₂ := extractTrailer_of_coreElfHeaderOk hcore h₂
  refine ⟨hc₁, hc₂, hc₁.trans hc₂.symm, ?_, ?_, rfl, rfl, ?_⟩
  · simp [bind, Except.bind, he₁, decodeMode02Payload_encodeMode02Payload hwf₁]
  · simp [bind, Except.bind, he₂, decodeMode02Payload_encodeMode02Payload hwf₂]
  · intro henv
    by_cases hship : shipped₁ = shipped₂
    · exact .inl (checkTrailer_mode02_injective hcore hcore hwf₁ hwf₂ h₁ h₂ hship).2
    · exact .inr ⟨hship, henv⟩

/-- **Two-core outer envelope pinning theorem**: across arbitrary cores `core₁`,
`core₂` and mode `0x02` payloads `p₁`, `p₂`, matching outer `envelopeHashOf`
uniquely pins BOTH the inner core (hence `coreHashOf`) AND the exact
`CertMode02Payload`, barring a BLAKE3 collision on distinct shipped images. -/
theorem checkTrailer_mode02_envelope_pins
    {core₁ core₂ shipped₁ shipped₂ : ByteArray}
    {p₁ p₂ : CertMode02Payload}
    (hc₁ : CoreElfHeaderOk core₁) (hc₂ : CoreElfHeaderOk core₂)
    (hwf₁ : p₁.WellFormed) (hwf₂ : p₂.WellFormed)
    (h₁ : checkTrailer core₁ (encodeMode02Payload p₁) shipped₁ = true)
    (h₂ : checkTrailer core₂ (encodeMode02Payload p₂) shipped₂ = true)
    (henv : envelopeHashOf shipped₁ = envelopeHashOf shipped₂) :
    (core₁ = core₂ ∧ coreHashOf shipped₁ = coreHashOf shipped₂ ∧ p₁ = p₂) ∨
    (shipped₁ ≠ shipped₂ ∧ Ixon.Address.blake3Pure shipped₁ = Ixon.Address.blake3Pure shipped₂) := by
  by_cases hship : shipped₁ = shipped₂
  · obtain ⟨hce, hpe⟩ := checkTrailer_mode02_injective hc₁ hc₂ hwf₁ hwf₂ h₁ h₂ hship
    exact .inl ⟨hce, by rw [hship], hpe⟩
  · exact .inr ⟨hship, henv⟩

end IxCC.X86.Exe.Cert
