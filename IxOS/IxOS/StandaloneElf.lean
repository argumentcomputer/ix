import IxOS.Format
import IxOS.ElfPack

/-!
# Standalone Static Linux x86-64 ELF64 Emitter from `.ixsip` (`IxOS.StandaloneElf`)

Optionally wraps any validated `.ixsip` image (`IxOS.Format.IxSipImage`) into a tiny,
self-contained, zero-libc static Linux x86-64 ELF64 executable (`ET_EXEC`), so the exact
same compiled SIP `.text`/`.rodata` can either:
1. Be loaded into the living multi-core `ixosd` daemon (`ixosctl load prog.ixsip`), OR
2. Run directly on Linux as a standalone binary (`./prog.elf`)!

## Exact Virtual Memory Layout (W^X, Page-Aligned)

- `0x400000` (`PT_LOAD`, `PF_R | PF_X`):
  - `[0x400000 .. 0x4000E8)`: ELF64 header (64B) + 3 program headers (168B)
  - `[0x400100 .. 0x4003A0)`: Minimal standalone micro-shell (`_start` + 17 Linux syscall stubs
    at fixed 32-byte slots `[0x400180 + 32 * stubId]`, matching `StubId` 0..16)
  - `[0x401000 .. 0x401000 + textLen)`: `.text` patched via single-pass `patchImageTextFast`
    (exact match to `IxOS.Format.patchImageText 0x401000 standaloneStubAddr img`, with zero
    `Int`, zero `NatLib`, and `O(1)` stack)!
- `0x401000 + alignUp(textLen, 4096)` (`PT_LOAD`, `PF_R` — non-executable, non-writable):
  - `.rodata` (exact same page-aligned offset right after `.text` as in `ixosd`, so every
    RIP-relative `.rodata` reference works identically without re-patching!)
- `0x600000` (`PT_LOAD`, `PF_R | PF_W`, `filesz = 0`, `memsz = 0x100000`):
  - Zero-initialized 1 MiB initial region (`r15 = ctx = 0x600040`, matching `IxCC.Rt.Layout`).
-/

set_option autoImplicit false

namespace IxOS.StandaloneElf

open IxOS
open IxOS.Format
open IxOS.ElfPack

private def vaddrBase : UInt64 := 0x400000
private def startVaddr : UInt64 := 0x400100
private def stubsBaseVaddr : UInt64 := 0x400180
private def stubStride : UInt64 := 32
private def textVaddr : UInt64 := 0x401000
private def heapVaddr : UInt64 := 0x600000
private def heapSize : UInt64 := 0x100000 -- 1 MiB

/-- Fixed virtual address of each standalone stub (`StubId` 0..16, zero `NatLib`). -/
def standaloneStubAddr (s : StubId) : UInt64 :=
  stubsBaseVaddr + stubStride * s.toUInt8.toUInt64

private def padRevToLen (accRev : List UInt8) (targetLen : UInt64) (fill : UInt8 := 0) :
    List UInt8 :=
  let len := listLenU64 accRev
  if u64Le targetLen len then accRev
  else repeatByteRev fill (targetLen - len) accRev

private def pushStubSlotRev (code : List UInt8) (accRev : List UInt8) : List UInt8 :=
  let len := listLenU64 code
  let a1 := revAcc accRev code
  if u64Le stubStride len then a1
  else repeatByteRev 0x90 (stubStride - len) a1

private def pushStubSlotsRev (accRev : List UInt8) : List (List UInt8) → List UInt8
  | [] => accRev
  | c :: rest => pushStubSlotsRev (pushStubSlotRev c accRev) rest

private def listGetU64? {α : Type} : List α → UInt64 → Option α
  | [], _ => none
  | x :: xs, idx =>
    if u64Eq idx 0 then some x else listGetU64? xs (idx - 1)

/-- Pure-`UInt64` signed 32-bit displacement `target - nextRip` (zero `Int`, zero `NatLib`). -/
private def rel32Disp (nextRip target : UInt64) : Option UInt32 :=
  let limPos : UInt64 := 0x80000000
  if u64Le nextRip target then
    let diff := target - nextRip
    if u64Lt diff limPos then some diff.toUInt32 else none
  else
    let neg := nextRip - target
    if u64Le neg limPos then some ((0 : UInt32) - neg.toUInt32) else none

private def patchRelocsFromFast (loadBase : UInt64) (stubTable : StubId → UInt64)
    (cur : UInt64) (accRev : List UInt8) (rem : List UInt8) :
    List StubReloc → Option (List UInt8)
  | [] => some (appRev accRev rem)
  | r :: rs =>
    let off := r.textOffset.toUInt64
    if u64Lt off cur then none
    else
      match takeU64Rev (off - cur) accRev rem with
      | none => none
      | some (acc', rem') =>
        match rem' with
        | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
          if u8Eq b0 callRel32Opcode && u8Eq b1 0 && u8Eq b2 0 && u8Eq b3 0 && u8Eq b4 0 then
            let p1 := loadBase + off
            let nextRip := p1 + 5
            if u64Lt p1 loadBase || u64Lt nextRip p1 then none
            else
              match rel32Disp nextRip (stubTable r.stub) with
              | none => none
              | some w =>
                let d0 := (w &&& 0xFF).toUInt8
                let d1 := ((w >>> 8) &&& 0xFF).toUInt8
                let d2 := ((w >>> 16) &&& 0xFF).toUInt8
                let d3 := ((w >>> 24) &&& 0xFF).toUInt8
                patchRelocsFromFast loadBase stubTable (off + 5)
                  (d3 :: d2 :: d1 :: d0 :: b0 :: acc') rest rs
          else none
        | _ => none

/-- Single-pass `O(textLen + relocCount)`, `O(1)`-stack, zero-`NatLib` load-time relocation
patcher matching `IxOS.Format.patchImageText`. -/
def patchImageTextFast (loadBase : UInt64) (stubTable : StubId → UInt64)
    (img : IxSipImage) : Option (List UInt8) :=
  if !validateImageFast img then none
  else patchRelocsFromFast loadBase stubTable 0 [] img.text img.relocs

/-- Push the 17 standalone Linux micro-stubs (each ≤ 32 bytes, NOP-padded to 32 bytes)
onto `accRev` in a single pass:
- `0: yield` → `ret`
- `1: slabAlloc` → Linux `mmap(NULL, 65536, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0)`
- `2: slabFree` → Linux `munmap(rdi, 65536)`
- `3..6, 9..16` → return `-ENOSYS` (`-38`)
- `7: io(op=rdi, fd=rsi, buf=rdx, len=rcx)` → `op=1` Linux `write`, `op=0` Linux `read`, else `-38`
- `8: exit(code=rdi)` → Linux `exit_group(rdi)` (`rax = 231; syscall; ud2`) -/
private def pushStandaloneStubsRev (accRev : List UInt8) : List UInt8 :=
  let s0 : List UInt8 := [0xC3]
  let s1Compact : List UInt8 :=
    [ 0x31, 0xFF
    , 0xBE, 0x00, 0x00, 0x01, 0x00
    , 0x6A, 0x03, 0x5A
    , 0x6A, 0x22, 0x41, 0x5A
    , 0x49, 0x83, 0xC8, 0xFF
    , 0x45, 0x31, 0xC9
    , 0x6A, 0x09, 0x58
    , 0x0F, 0x05
    , 0xC3 ]
  let s2 : List UInt8 :=
    [ 0xBE, 0x00, 0x00, 0x01, 0x00
    , 0x6A, 0x0B, 0x58
    , 0x0F, 0x05
    , 0xC3 ]
  let sEnosys : List UInt8 :=
    [ 0x48, 0xC7, 0xC0, 0xDA, 0xFF, 0xFF, 0xFF
    , 0xC3 ]
  let s7 : List UInt8 :=
    [ 0x48, 0x83, 0xFF, 0x01
    , 0x77, 0x0F
    , 0x48, 0x89, 0xF8
    , 0x48, 0x89, 0xF7
    , 0x48, 0x89, 0xD6
    , 0x48, 0x89, 0xCA
    , 0x0F, 0x05
    , 0xC3
    , 0x6A, 0xDA, 0x58
    , 0xC3 ]
  let s8 : List UInt8 :=
    [ 0xB8, 0xE7, 0x00, 0x00, 0x00
    , 0x0F, 0x05
    , 0x0F, 0x0B ]
  pushStubSlotsRev accRev
    [ s0, s1Compact, s2
    , sEnosys, sEnosys, sEnosys, sEnosys
    , s7, s8
    , sEnosys, sEnosys, sEnosys, sEnosys
    , sEnosys, sEnosys, sEnosys, sEnosys ]

/-- Build `_start` at `0x400100` (fits inside `[0x400100 .. 0x400180)` = 128 bytes):
Initializes the full `IxCC.Rt.Layout` ctx block (`r15 = ctx = heapVaddr + 64`), aligns `rsp`
to 16 bytes, invokes optional `initVaddr?` (`cx_init`), calls `entry0Vaddr` with
`rdi = heapVaddr`, and exits with `exit_group(rax)`. -/
private def pushStartCodeRev (entry0Vaddr : UInt64) (initVaddr? : Option UInt64)
    (baseAcc : List UInt8) : Except String (List UInt8) := do
  -- Prefix (53 bytes)
  let p0 := revAcc [] [ 0x48, 0x83, 0xE4, 0xF0, 0xBF ]
  let p1 := pushU32LERev heapVaddr.toUInt32 p0
  let p2 := revAcc p1 [ 0x4C, 0x8D, 0x7F, 0x40, 0x49, 0xC7, 0x47, 0xD0 ]
  let p3 := pushU32LERev 65536 p2
  let p4 := revAcc p3 [ 0x49, 0xC7, 0x47, 0xD8 ]
  let p5 := pushU32LERev (heapVaddr + 640).toUInt32 p4
  let p6 := revAcc p5 [ 0x49, 0xC7, 0x47, 0xE0 ]
  let p7 := pushU32LERev (heapVaddr + heapSize).toUInt32 p6
  let p8 := revAcc p7 [ 0x49, 0xC7, 0x47, 0xE8 ]
  let p9 := pushU32LERev heapVaddr.toUInt32 p8
  let p10 := revAcc p9 [ 0x49, 0xC7, 0x47, 0xF0 ]
  let prefixRev := pushU32LERev 1000000 p10
  let prefixLen : UInt64 := 53

  let (afterInitRev, initLen) ← match initVaddr? with
    | none => .ok (prefixRev, (0 : UInt64))
    | some iv =>
      -- mov esi, heapSize (5B); mov edx, 65536 (5B); call rel32 (5B); mov edi, heapVaddr (5B)
      let i1 := pushU32LERev heapSize.toUInt32 (0xBE :: prefixRev)
      let i2 := pushU32LERev 65536 (0xBA :: i1)
      let nextRip := startVaddr + prefixLen + 15
      match rel32Disp nextRip iv with
      | none => .error "initOffset displacement overflows Int32"
      | some w =>
        let i3 := pushU32LERev w (0xE8 :: i2)
        let i4 := pushU32LERev heapVaddr.toUInt32 (0xBF :: i3)
        .ok (i4, (20 : UInt64))

  let zRev := revAcc afterInitRev
    [ 0x31, 0xF6       -- xor esi, esi
    , 0x31, 0xD2       -- xor edx, edx
    , 0x31, 0xC9       -- xor ecx, ecx
    , 0x45, 0x31, 0xC0 -- xor r8d, r8d
    , 0x45, 0x31, 0xC9 -- xor r9d, r9d
    ]
  let callNextRip := startVaddr + prefixLen + initLen + 12 + 5
  let some dispW := rel32Disp callNextRip entry0Vaddr
    | throw "entry0 displacement overflows Int32"
  let c1 := pushU32LERev dispW (0xE8 :: zRev)
  let codeRev := revAcc c1
    [ 0x48, 0x89, 0xC7
    , 0xB8, 0xE7, 0x00, 0x00, 0x00
    , 0x0F, 0x05
    , 0x0F, 0x0B ]
  let codeLen := listLenU64 codeRev
  let slotLimit := stubsBaseVaddr - startVaddr
  if u64Lt slotLimit codeLen then
    throw (strConcat ["_start code (", u64ToDecStr codeLen, "B) exceeds 128B slot"])
  let paddedCodeRev := repeatByteRev 0x90 (slotLimit - codeLen) codeRev
  return revAcc baseAcc (listRev paddedCodeRev)

private def pushPhdrRev (pType pFlags : UInt32)
    (pOffset pVaddr pFilesz pMemsz pAlign : UInt64) (accRev : List UInt8) : List UInt8 :=
  let a1 := pushU32LERev pType accRev
  let a2 := pushU32LERev pFlags a1
  let a3 := pushU64LERev pOffset a2
  let a4 := pushU64LERev pVaddr a3
  let a5 := pushU64LERev pVaddr a4
  let a6 := pushU64LERev pFilesz a5
  let a7 := pushU64LERev pMemsz a6
  pushU64LERev pAlign a7

/-- Emit a self-contained zero-libc static Linux x86-64 ELF64 executable from any validated
`.ixsip` image (`IxSipImage`), executing entrypoint `entryIdx` (default `0`). -/
def emitStandaloneElf (img : IxSipImage) (entryIdx : Nat := 0) : Except String ByteArray := do
  if !validateImageFast img then
    throw "refusing to emit standalone ELF for invalid .ixsip image"
  let entryIdxU64 := UInt64.ofNat entryIdx
  let some entry := listGetU64? img.entries entryIdxU64
    | throw (strConcat [
        "entryIdx ", u64ToDecStr entryIdxU64,
        " out of range (image has ", u64ToDecStr (listLenU64 img.entries), " entries)"])
  let some patchedText := patchImageTextFast textVaddr standaloneStubAddr img
    | throw "patchImageText failed for standalone ELF stub table"
  let entry0Vaddr := textVaddr + entry.textOffset.toUInt64
  let initVaddr? : Option UInt64 :=
    if !u64Eq img.initOffset.toUInt64 0 &&
       !u64Eq img.initOffset.toUInt64 entry.textOffset.toUInt64 then
      some (textVaddr + img.initOffset.toUInt64)
    else none

  let textFileOff := textVaddr - vaddrBase -- 0x1000
  let textLen := listLenU64 patchedText
  let textEndOff := textFileOff + textLen
  let rodataFileOff := alignUpU64 textEndOff 4096
  let rodataVaddr := vaddrBase + rodataFileOff
  let rodataLen := listLenU64 img.rodata
  let hasRodata := u64Lt 0 rodataLen
  let phnum : UInt16 := if hasRodata then 3 else 2

  -- Single-pass reverse byte accumulation for the entire ELF64 image
  let e0 := revAcc []
    [ 0x7F, 0x45, 0x4C, 0x46 -- magic
    , 2, 1, 1, 0             -- ELF64, LE, v1, SysV
    , 0, 0, 0, 0, 0, 0, 0, 0 ]
  let e1 := pushU16LERev 2 e0                 -- ET_EXEC
  let e2 := pushU16LERev 62 e1                -- EM_X86_64
  let e3 := pushU32LERev 1 e2                 -- EV_CURRENT
  let e4 := pushU64LERev startVaddr e3        -- e_entry
  let e5 := pushU64LERev 64 e4                -- e_phoff
  let e6 := pushU64LERev 0 e5                 -- e_shoff
  let e7 := pushU32LERev 0 e6                 -- e_flags
  let e8 := pushU16LERev 64 e7                -- e_ehsize
  let e9 := pushU16LERev 56 e8                -- e_phentsize
  let e10 := pushU16LERev phnum e9            -- e_phnum
  let e11 := pushU16LERev 0 e10               -- e_shentsize
  let e12 := pushU16LERev 0 e11               -- e_shnum
  let ehdrRev := pushU16LERev 0 e12           -- e_shstrndx

  -- Program headers:
  -- 1. RX code segment: [0 .. textEndOff) -> vaddr 0x400000
  let ph1 := pushPhdrRev 1 5 0 vaddrBase textEndOff textEndOff 4096 ehdrRev
  -- 2. Optional R rodata segment: [rodataFileOff .. rodataFileOff + rodataLen)
  let ph2 :=
    if hasRodata then
      pushPhdrRev 1 4 rodataFileOff rodataVaddr rodataLen rodataLen 4096 ph1
    else ph1
  -- 3. RW heap/ctx BSS segment: filesz=0, memsz=heapSize at 0x600000
  let ph3 := pushPhdrRev 1 6 0 heapVaddr 0 heapSize 4096 ph2

  let preStartRev := padRevToLen ph3 (startVaddr - vaddrBase) 0
  let afterStartRev ← pushStartCodeRev entry0Vaddr initVaddr? preStartRev
  let afterStubsRev := pushStandaloneStubsRev afterStartRev
  let preTextRev := padRevToLen afterStubsRev textFileOff 0x90
  let codeBlobRev := revAcc preTextRev patchedText
  let fullRev :=
    if hasRodata then
      revAcc (padRevToLen codeBlobRev rodataFileOff 0) img.rodata
    else codeBlobRev
  return ByteArray.mk (listRev fullRev).toArray

end IxOS.StandaloneElf
