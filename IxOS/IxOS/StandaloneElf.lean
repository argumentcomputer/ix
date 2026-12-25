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
  - `[0x400100 .. 0x400300)`: Minimal standalone micro-shell (`_start` + 9 Linux syscall stubs
    at fixed 32-byte slots `[0x400180 + 32 * stubId]`, matching `StubId` 0..8)
  - `[0x401000 .. 0x401000 + textLen)`: `.text` patched directly via our **verified**
    `IxOS.Format.patchImageText 0x401000 standaloneStubAddr img`!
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

private def vaddrBase : Nat := 0x400000
private def startVaddr : Nat := 0x400100
private def stubsBaseVaddr : Nat := 0x400180
private def stubStride : Nat := 32
private def textVaddr : Nat := 0x401000
private def heapVaddr : Nat := 0x600000
private def heapSize  : Nat := 0x100000 -- 1 MiB

/-- Fixed virtual address of each of the 9 standalone stubs (`StubId` 0..8). -/
def standaloneStubAddr (s : StubId) : UInt64 :=
  UInt64.ofNat (stubsBaseVaddr + stubStride * s.toUInt8.toNat)

private def padToLen (bs : List UInt8) (targetLen : Nat) (fill : UInt8 := 0) : List UInt8 :=
  if bs.length ≥ targetLen then bs
  else bs ++ List.replicate (targetLen - bs.length) fill

private def emitStubSlot (code : List UInt8) : List UInt8 :=
  padToLen code stubStride 0x90 -- pad with NOP

/-- Build the 9 standalone Linux micro-stubs (each ≤ 32 bytes, padded to 32 bytes):
- `0: yield` → `ret`
- `1: slabAlloc` → Linux `mmap(NULL, 65536, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0)`
- `2: slabFree` → Linux `munmap(rdi, 65536)`
- `3..6: ipcSend / ipcRecv / freezeArena / dropArena` → return `-ENOSYS` (`-38`)
- `7: io(op=rdi, fd=rsi, buf=rdx, len=rcx)` → `op=1` Linux `write`, `op=0` Linux `read`, else `-38`
- `8: exit(code=rdi)` → Linux `exit_group(rdi)` (`rax = 231; syscall; ud2`) -/
private def buildStandaloneStubs : List UInt8 :=
  -- 0: ixos_yield -> ret
  let s0 : List UInt8 := [0xC3]
  -- 1: ixos_slab_alloc -> mmap(0, 65536, PROT_RW=3, MAP_PRIV|ANON=0x22, -1, 0)
  let s1Compact : List UInt8 :=
    [ 0x31, 0xFF                         -- xor edi, edi (2)
    , 0xBE, 0x00, 0x00, 0x01, 0x00       -- mov esi, 65536 (5)
    , 0x6A, 0x03, 0x5A                   -- push 3; pop rdx (3)
    , 0x6A, 0x22, 0x41, 0x5A             -- push 0x22; pop r10 (4)
    , 0x49, 0x83, 0xC8, 0xFF             -- or r8, -1 (4)
    , 0x45, 0x31, 0xC9                   -- xor r9d, r9d (3)
    , 0x6A, 0x09, 0x58                   -- push 9; pop rax (3)
    , 0x0F, 0x05                         -- syscall (2)
    , 0xC3                               -- ret (1) -> total 27 bytes!
    ]
  -- 2: ixos_slab_free(rdi = base) -> munmap(rdi, 65536)
  let s2 : List UInt8 :=
    [ 0xBE, 0x00, 0x00, 0x01, 0x00       -- mov esi, 65536
    , 0x6A, 0x0B, 0x58                   -- push 11 (__NR_munmap); pop rax
    , 0x0F, 0x05                         -- syscall
    , 0xC3                               -- ret
    ]
  -- 3..6: -ENOSYS (-38)
  let sEnosys : List UInt8 :=
    [ 0x48, 0xC7, 0xC0, 0xDA, 0xFF, 0xFF, 0xFF -- mov rax, -38
    , 0xC3                                     -- ret
    ]
  -- 7: ixos_io(rdi = op [0=read, 1=write], rsi = fd, rdx = buf, rcx = len)
  --   cmp rdi, 1 (48 83 FF 01) -> ja .enosys (77 10)
  --   mov rax, rdi (48 89 F8)  [op=0 -> __NR_read=0, op=1 -> __NR_write=1!]
  --   mov rdi, rsi (48 89 F7)
  --   mov rsi, rdx (48 89 D6)
  --   mov rdx, rcx (48 89 CA)
  --   syscall (0F 05); ret (C3)  -- 14 bytes after ja!
  --   .enosys: mov rax, -38; ret
  let s7 : List UInt8 :=
    [ 0x48, 0x83, 0xFF, 0x01             -- cmp rdi, 1 (4)
    , 0x77, 0x0F                         -- ja +15 (2)
    , 0x48, 0x89, 0xF8                   -- mov rax, rdi (3)
    , 0x48, 0x89, 0xF7                   -- mov rdi, rsi (3)
    , 0x48, 0x89, 0xD6                   -- mov rsi, rdx (3)
    , 0x48, 0x89, 0xCA                   -- mov rdx, rcx (3)
    , 0x0F, 0x05                         -- syscall (2)
    , 0xC3                               -- ret (1) -> 3+3+3+3+2+1 = 15 bytes!
    , 0x6A, 0xDA, 0x58                   -- push -38; pop rax (3)
    , 0xC3                               -- ret (1) -> total 25 bytes!
    ]
  -- 8: ixos_exit(rdi = code) -> exit_group(rdi)
  let s8 : List UInt8 :=
    [ 0xB8, 0xE7, 0x00, 0x00, 0x00       -- mov eax, 231 (__NR_exit_group)
    , 0x0F, 0x05                         -- syscall
    , 0x0F, 0x0B                         -- ud2
    ]
  emitStubSlot s0 ++ emitStubSlot s1Compact ++ emitStubSlot s2 ++
  emitStubSlot sEnosys ++ emitStubSlot sEnosys ++ emitStubSlot sEnosys ++ emitStubSlot sEnosys ++
  emitStubSlot s7 ++ emitStubSlot s8 ++
  emitStubSlot sEnosys ++ emitStubSlot sEnosys ++ emitStubSlot sEnosys ++
  emitStubSlot sEnosys ++ emitStubSlot sEnosys ++ emitStubSlot sEnosys ++
  emitStubSlot sEnosys ++ emitStubSlot sEnosys

/-- Build `_start` at `0x400100` (fits inside `[0x400100 .. 0x400180)` = 128 bytes):
Initializes the full `IxCC.Rt.Layout` ctx block (`r15 = ctx = heapVaddr + 64`), aligns `rsp`
to 16 bytes, invokes optional `initVaddr?` (`cx_init`), calls `entry0Vaddr` with
`rdi = heapVaddr`, and exits with `exit_group(rax)`. -/
private def buildStartCode (entry0Vaddr : Nat) (initVaddr? : Option Nat) :
    Except String (List UInt8) := do
  -- Prefix (45 bytes):
  --   and rsp, -16                          (48 83 E4 F0)            [4]
  --   mov edi, heapVaddr                    (BF <4B>)                [5]
  --   lea r15, [rdi + 64]                   (4C 8D 7F 40)            [4]
  --   mov qword ptr [r15 - 48], 65536       (49 C7 47 D0 00 00 01 00)[8]
  --   mov qword ptr [r15 - 40], heap+640    (49 C7 47 D8 <4B>)       [8]
  --   mov qword ptr [r15 - 32], heap+size   (49 C7 47 E0 <4B>)       [8]
  --   mov qword ptr [r15 - 24], heap        (49 C7 47 E8 <4B>)       [8]
  --   mov qword ptr [r15 - 16], 1000000     (49 C7 47 F0 40 42 0F 00)[8] -> 53 bytes
  let prefixBytes : List UInt8 :=
    [ 0x48, 0x83, 0xE4, 0xF0
    , 0xBF ] ++ putU32LE (UInt32.ofNat heapVaddr) ++
    [ 0x4C, 0x8D, 0x7F, 0x40
    , 0x49, 0xC7, 0x47, 0xD0 ] ++ putU32LE (UInt32.ofNat 65536) ++
    [ 0x49, 0xC7, 0x47, 0xD8 ] ++ putU32LE (UInt32.ofNat (heapVaddr + 640)) ++
    [ 0x49, 0xC7, 0x47, 0xE0 ] ++ putU32LE (UInt32.ofNat (heapVaddr + heapSize)) ++
    [ 0x49, 0xC7, 0x47, 0xE8 ] ++ putU32LE (UInt32.ofNat heapVaddr) ++
    [ 0x49, 0xC7, 0x47, 0xF0 ] ++ putU32LE (UInt32.ofNat 1000000)
  let initCall : List UInt8 ← match initVaddr? with
    | none => pure []
    | some iv => do
      -- mov esi, heapSize (5B); mov edx, 65536 (5B); call rel32 (5B); mov edi, heapVaddr (5B)
      let pre := [ 0xBE ] ++ putU32LE (UInt32.ofNat heapSize) ++
                 [ 0xBA ] ++ putU32LE (UInt32.ofNat 65536)
      let nextRip : Int := (startVaddr + prefixBytes.length + pre.length + 5 : Nat)
      let dInit : Int := (iv : Int) - nextRip
      if !fitsInt32 dInit then throw "initOffset displacement overflows Int32"
      pure (pre ++ [0xE8] ++ putU32LE (int32ToU32 dInit) ++
            [0xBF] ++ putU32LE (UInt32.ofNat heapVaddr))
  let zeroRegs : List UInt8 :=
    [ 0x31, 0xF6       -- xor esi, esi
    , 0x31, 0xD2       -- xor edx, edx
    , 0x31, 0xC9       -- xor ecx, ecx
    , 0x45, 0x31, 0xC0 -- xor r8d, r8d
    , 0x45, 0x31, 0xC9 -- xor r9d, r9d
    ]
  let callNextRip : Int := (startVaddr + prefixBytes.length + initCall.length + zeroRegs.length + 5 : Nat)
  let delta : Int := (entry0Vaddr : Int) - callNextRip
  if !fitsInt32 delta then throw "entry0 displacement overflows Int32"
  let disp := putU32LE (int32ToU32 delta)
  let code : List UInt8 :=
    prefixBytes ++ initCall ++ zeroRegs ++
    [ 0xE8 ] ++ disp ++
    [ 0x48, 0x89, 0xC7
    , 0xB8, 0xE7, 0x00, 0x00, 0x00
    , 0x0F, 0x05
    , 0x0F, 0x0B ]
  if code.length > stubsBaseVaddr - startVaddr then
    throw s!"_start code ({code.length}B) exceeds 128B slot"
  return padToLen code (stubsBaseVaddr - startVaddr) 0x90

private def buildPhdr (pType pFlags pOffset pVaddr pFilesz pMemsz pAlign : Nat) : List UInt8 :=
  putU32LE (UInt32.ofNat pType) ++
  putU32LE (UInt32.ofNat pFlags) ++
  putU64LE (UInt64.ofNat pOffset) ++
  putU64LE (UInt64.ofNat pVaddr) ++
  putU64LE (UInt64.ofNat pVaddr) ++
  putU64LE (UInt64.ofNat pFilesz) ++
  putU64LE (UInt64.ofNat pMemsz) ++
  putU64LE (UInt64.ofNat pAlign)

/-- Emit a self-contained zero-libc static Linux x86-64 ELF64 executable from any validated
`.ixsip` image (`IxSipImage`), executing entrypoint `entryIdx` (default `0`). -/
def emitStandaloneElf (img : IxSipImage) (entryIdx : Nat := 0) : Except String ByteArray := do
  if !validateImage img then
    throw "refusing to emit standalone ELF for invalid .ixsip image"
  let some entry := img.entries[entryIdx]?
    | throw s!"entryIdx {entryIdx} out of range (image has {img.entries.length} entries)"
  let some patchedText := patchImageText (UInt64.ofNat textVaddr) standaloneStubAddr img
    | throw "patchImageText failed for standalone ELF stub table"
  let entry0Vaddr := textVaddr + entry.textOffset.toNat
  let initVaddr? : Option Nat :=
    if img.initOffset != 0 && img.initOffset != entry.textOffset then
      some (textVaddr + img.initOffset.toNat)
    else none
  let startCode ← buildStartCode entry0Vaddr initVaddr?
  let stubsCode := buildStandaloneStubs

  let textFileOff := textVaddr - vaddrBase -- 0x1000
  let textEndOff := textFileOff + patchedText.length
  let rodataFileOff := ElfPack.alignUp textEndOff 4096
  let rodataVaddr := vaddrBase + rodataFileOff
  let hasRodata := !img.rodata.isEmpty
  let phnum : Nat := if hasRodata then 3 else 2

  -- ELF64 Header (64 bytes)
  let ehdr : List UInt8 :=
    [ 0x7F, 0x45, 0x4C, 0x46 -- magic
    , 2, 1, 1, 0             -- ELF64, LE, v1, SysV
    , 0, 0, 0, 0, 0, 0, 0, 0 ] ++
    putU16LE 2 ++                          -- ET_EXEC
    putU16LE 62 ++                         -- EM_X86_64
    putU32LE 1 ++                          -- EV_CURRENT
    putU64LE (UInt64.ofNat startVaddr) ++  -- e_entry
    putU64LE 64 ++                         -- e_phoff
    putU64LE 0 ++                          -- e_shoff
    putU32LE 0 ++                          -- e_flags
    putU16LE 64 ++                         -- e_ehsize
    putU16LE 56 ++                         -- e_phentsize
    putU16LE (UInt16.ofNat phnum) ++       -- e_phnum
    putU16LE 0 ++                          -- e_shentsize
    putU16LE 0 ++                          -- e_shnum
    putU16LE 0                             -- e_shstrndx

  -- Program headers:
  -- 1. RX code segment: [0 .. textEndOff) -> vaddr 0x400000
  let phCode := buildPhdr 1 5 0 vaddrBase textEndOff textEndOff 4096
  -- 2. Optional R rodata segment: [rodataFileOff .. rodataFileOff + rodataLen)
  let phRodata :=
    if hasRodata then
      buildPhdr 1 4 rodataFileOff rodataVaddr img.rodata.length img.rodata.length 4096
    else []
  -- 3. RW heap/ctx BSS segment: filesz=0, memsz=heapSize at 0x600000
  let phHeap := buildPhdr 1 6 0 heapVaddr 0 heapSize 4096

  let headerAndPhdrs := ehdr ++ phCode ++ phRodata ++ phHeap
  let preStart := padToLen headerAndPhdrs (startVaddr - vaddrBase) 0
  let preText := padToLen (preStart ++ startCode ++ stubsCode) textFileOff 0x90
  let codeBlob := preText ++ patchedText
  let fullBytes :=
    if hasRodata then
      padToLen codeBlob rodataFileOff 0 ++ img.rodata
    else codeBlob
  return ByteArray.mk fullBytes.toArray

end IxOS.StandaloneElf
