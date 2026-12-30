/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Bootstrap.B2M16MiniLir
import IxCC.Bootstrap.Capstone
import IxCC.Crypto.B2M16
import IxCC.Verifiers.ConIxVerify

/-!
# `IxCC.Bootstrap.VerifyExeMiniLir`: Stage-2 Cryptographic `B2M16` Envelope & Pinned-Root `MiniLir` Verifier

Extends `ConIxVerify.conIxStage2CheckProg` with **cryptographic `B2M16` envelope,
`zeroShdr`, `PT_NOTE == 1`, `E9 09 [0x00, 0x06]` digest, and optional pinned
`coreB2m16Root` verification** directly inside `MiniLir` (compilable on bare-metal
x86-64 by the kernel-`Eq.refl`-emitted `3,235 B` `a1.elf` with zero C/LLVM/Rust/glibc!).

> **Scope note:** `verifyExeProg` (`verify-exe-stage2.elf`) verifies static W^X ELF64
> framing, `0xCC` sled, `B2M16` `.ix.cert` cryptographic envelope integrity, `PT_NOTE == 1`,
> and (when invoked with the 72-byte `"IXPIN01\0" || expectedCoreRoot(64 B)` stdin prefix)
> pins `coreB2m16Root` against a kernel-admitted expected `B2M16` digest. It does **NOT**
> execute Mode-`0x03` `Recheck` + `IxCK` + `Encode` replay or STARK verification (those are
> performed by the full certified `verify-exe` / `VerifyExeGrounded`).

Verifies a candidate static Linux x86-64
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` binary (`con-ix`,
`IxckNativeElf`, `cryptix-whir-prover`, and argument-carrying `F9 00`/`F9 02` ELFs):
1. Static Linux x86-64 `ET_EXEC` ELF64 header, zero `PT_INTERP`, zero `PT_DYNAMIC`,
   strict W^X across all `e_phnum` (`1..256`) program headers, RX `PT_LOAD[0]`,
   non-executable `PT_GNU_STACK` (`flags = 6`), and flush-EOF 3-entry section table;
2. Exactly ONE (`PT_NOTE == 1`; rejects `0` or `> 1` `PT_NOTE` PHDRs) `116 B` `PT_NOTE`
   (`"IXCC\0"`, `type = 0x43495801`, `"ixcc/x86-object-provenance/1\0\x01"`) inside
   `[0 .. coreSz)` carrying the 64-byte `B2M16` `ELF.Provenance.ixir2` digest;
3. Strict `0xCC` (`INT3`) RX page-tail sled over `[coreSz .. alignUp(coreSz, 4096))`,
   exact 3-entry ELF64 section headers (`SHT_NULL`, non-alloc `.ix.cert`, `.shstrtab`),
   exact 20-byte `.shstrtab`, and strict zero alignment padding;
4. Full `E9 09 [0x00, 0x06]` `UnifiedBinaryCertV1` envelope & policy checks
   (`kind ∈ {0x01, 0x02, 0x03}`, exact `bodyLen`, `ctVerified ∈ {0, 1}`,
   `fpContract ∈ {0, 1}`, `seccompEnabled = 1`, optional `0xE1` `CommV1`, exact
   `innerLen`, and `F9 00`/`F9 02` inner prefixes);
5. **Cryptographic `B2M16` Check #1:** `B2M16(body) == header.bodyDigest` (64 B);
6. **Cryptographic `B2M16` Check #2:** `PT_NOTE.ixir2 == body.publicPropertyClaim` (64 B);
7. **Cryptographic `B2M16` Check #3:** `B2M16(zeroShdr(core)) == body.coreB2m16Root` (64 B);
8. **Optional Cryptographic `B2M16` Check #4 (Pinned Mode):** When `stdin` begins with the
   72-byte header `"IXPIN01\0" || expectedCoreRoot(64 B)` followed by the ELF image,
   enforces `B2M16(zeroShdr(core)) == expectedCoreRoot` fail-closed and emits the distinct
   banner `"VERIFY-EXE-STAGE2-B2M16-PINNED-OK\n"`.

### Machine-Checked Theorems (`⊆ [propext, Classical.choice, Quot.sound]`,
### ZERO `sorry` / `admit` / `axiom` / `native_decide` / `bv_decide`):
- `verifyExeMiniLir_wireWF : verifyExeProg.wireWF = true` (`∅` axioms!)
- `verifyExeMiniLir_valid_static_wx`: proves `MiniLir.compileRef verifyExeProg` emits a
  valid zero-libc static W^X Linux x86-64 `ET_EXEC` binary under `IxCC.X86.Exe.Read.parse`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.VerifyExeMiniLir

open IxCC.Bootstrap
open IxCC.Bootstrap.MiniLir
open IxCC.Bootstrap.B2M16MiniLir
open IxCC.Crypto.B2M16

/-! ## Unaligned Memory & 64-Byte Digest Helpers (`labels 260..268`) -/

def lblLoadU64Unal : UInt16 := 260
def lblMemEq64     : UInt16 := 265

/-- Label `260`: read an arbitrary unaligned little-endian `UInt64` at `arena[arg0 .. arg0+8)`. -/
def fnLoadU64Unaligned : List Instr :=
  [ .func lblLoadU64Unal 10
  , .const64 2 0
  , .const64 3 0
  , .const64 4 8
  , .const64 5 1
  , .const64 6 0
  , .label 261
  , .brCmp .uge 262 3 4
  , .add64 7 0 3
  , .load8u 8 7
  , .shl64 8 8 6
  , .or64 2 2 8
  , .add64 3 3 5
  , .add64 6 6 4
  , .jmp 261
  , .label 262
  , .ret 2 ]

/-- Label `265`: compare exact 64 bytes at `arena[arg0..arg0+64)` and `arena[arg1..arg1+64)`.
Works for arbitrary unaligned offsets. Returns `1` on exact match, `0` on any 1-bit mismatch. -/
def fnMemEq64 : List Instr :=
  [ .func lblMemEq64 12
  , .const64 2 0
  , .const64 3 1
  , .const64 4 64
  , .const64 9 0
  , .label 266
  , .brCmp .uge 268 2 4
  , .add64 5 0 2
  , .load8u 7 5
  , .add64 6 1 2
  , .load8u 8 6
  , .brCmp .ne 267 7 8
  , .add64 2 2 3
  , .jmp 266
  , .label 267
  , .ret 9
  , .label 268
  , .ret 3 ]

/-! ## Exact ASCII / Note Constants Derived Purely from Byte Literals -/

private def w64At (bs : ByteArray) (off : Nat) : UInt64 :=
  IxCC.Crypto.B2M16.word64 bs off

private def shstrtabRef : ByteArray := IxCC.X86.Exe.Cert.shstrtabBytes
private def provDomainRef : ByteArray := "ixcc/x86-object-provenance/1".toUTF8

/-- Upper-arena scratch buffer (`0x200300..0x200340`, 64 B) holding the optional
pinned `expectedCoreRoot` parsed from an `"IXPIN01\0"` stdin prefix. -/
def arenaExpectedRoot : UInt64 := 0x200300

/-- 8-byte little-endian magic `"IXPIN01\0"` introducing a 72-byte pinned-root stdin header
(`"IXPIN01\0"` || 64-byte raw expected `coreB2m16Root` || candidate ELF64 bytes). -/
def pinPrefixMagic : UInt64 := 0x0031304E49505849

/-- Exact 8-byte `"IXPIN01\0"` pinned-root stdin prefix bytes. -/
def pinPrefixBytes : ByteArray := "IXPIN01".toUTF8.push 0

/-- Construct a pinned-root stdin stream for `verify-exe-stage2.elf`:
`"IXPIN01\0" || expectedCoreRoot(64 B) || elfBytes`. -/
def mkPinnedStdin (expectedCoreRoot : ByteArray) (elfBytes : ByteArray) : ByteArray :=
  pinPrefixBytes ++ expectedCoreRoot ++ elfBytes

/-- Expected stdout banner emitted on unpinned cryptographic envelope pass (`27` bytes). -/
def verifyExeOkBanner : String := "VERIFY-EXE-STAGE2-B2M16-OK\n"

/-- Expected stdout banner emitted on pinned-`coreB2m16Root` cryptographic pass (`34` bytes). -/
def verifyExePinnedOkBanner : String := "VERIFY-EXE-STAGE2-B2M16-PINNED-OK\n"

/-- Main entry instructions of `verifyExeProg` (split from `b2m16LibSubroutines` so both
halves verify cleanly under default kernel recursion depth). -/
def verifyExeMainInsns : List Instr :=
  -- Entry slots (label 0, 60 slots):
  --   0=zero, 1=one, 2=fileLen, 3=readCap(0x1F0000), 4=chunkSz(65536), 5=nRead, 6=rem
  --   7=tmp0, 8=tmp1, 9=tmp2, 10=ePhoff, 11=eShoff, 12=ePhnum, 13=i, 14=phOff
  --   15=pType, 16=pFlags, 17=pOffset, 18=pFilesz, 19=pMemsz
  --   20=coreSz, 21=hasRx, 22=hasStack, 23=hasNote, 24=noteOff, 25=pageEnd
  --   26=certLen, 27=certEnd, 28=shstrEnd, 29=kind, 30=bodyOff, 31=bodyLen, 32=bodyEnd
  --   33=innerLenOff, 34=innerOff, 35=innerLen
  --   36=const56, 37=const64, 38=const8, 39=const16, 40=const32, 41=const48
  --   42=mask32, 43=mask16, 44=const2, 45=const3, 46=const5, 47=const6
  --   48=constGnuStack, 49=const4, 50=const116, 51=const0xCC, 52=outBuf(0x1F8000), 53=wrRet
  --   54=hasPinnedRoot, 55=shiftSrc, 56=shiftDst, 57=shiftOldLen
  [ .func 0 60
  , .const64 0 0
  , .const64 1 1
  , .const64 2 0
  , .const64 3 0x1F0000
  , .const64 4 65536
  , .call2 7 0 0 lblInitTables
  -- 1. Read stdin to EOF into arena[0 .. fileLen)
  , .label 1
  , .brCmp .uge 99 2 3
  , .sub64 6 3 2
  , .brCmp .ule 2 6 4
  , .mov64 6 4
  , .label 2
  , .sysRead 5 2 6
  , .brCmp .eq 3 5 0
  , .brCmp .ugt 99 5 6
  , .add64 2 2 5
  , .jmp 1
  -- 1b. Optional pinned-root header `"IXPIN01\0" || expectedCoreRoot(64 B) || ELF64`
  , .label 3
  , .const64 36 56
  , .const64 37 64
  , .const64 38 8
  , .const64 39 16
  , .const64 40 32
  , .const64 41 48
  , .const64 42 0xFFFFFFFF
  , .const64 43 0xFFFF
  , .const64 44 2
  , .const64 45 3
  , .const64 46 5
  , .const64 47 6
  , .const64 48 0x6474E551
  , .const64 49 4
  , .const64 50 116
  , .const64 51 0xCC
  , .const64 54 0
  , .brCmp .ult 99 2 38
  , .load64 7 0
  , .const64 8 pinPrefixMagic
  , .brCmp .ne 74 7 8
  -- Pinned-root mode: require >= 72 + 64 = 136 bytes, copy expectedCoreRoot to arenaExpectedRoot, shift ELF to 0
  , .const64 8 136
  , .brCmp .ult 99 2 8
  , .const64 55 8
  , .const64 56 arenaExpectedRoot
  , .const64 57 72
  , .label 70
  , .brCmp .uge 71 55 57
  , .load64 7 55
  , .store64 56 7
  , .add64 55 55 38
  , .add64 56 56 38
  , .jmp 70
  , .label 71
  , .const64 54 1
  , .mov64 57 2
  , .const64 8 72
  , .sub64 2 2 8
  , .const64 55 72
  , .const64 56 0
  , .const64 8 0xFFFFFFFFFFFFFFF8
  , .and64 9 57 8
  , .label 72
  , .brCmp .uge 73 55 9
  , .load64 7 55
  , .store64 56 7
  , .add64 55 55 38
  , .add64 56 56 38
  , .jmp 72
  , .label 73
  , .brCmp .uge 74 55 57
  , .load8u 7 55
  , .store8 56 7
  , .add64 55 55 1
  , .add64 56 56 1
  , .jmp 73
  -- 2. Validate ELF64 header (fileLen >= 64)
  , .label 74
  , .brCmp .ult 99 2 37
  , .load64 7 0
  , .const64 8 0x00FFFFFFFFFFFFFF
  , .and64 7 7 8
  , .const64 8 0x00010102464C457F
  , .brCmp .ne 99 7 8
  , .load64 7 39
  , .and64 7 7 42
  , .const64 8 0x003E0002
  , .brCmp .ne 99 7 8
  , .load64 10 40
  , .brCmp .ne 99 10 37
  , .const64 9 40
  , .load64 11 9
  , .const64 8 7
  , .and64 7 11 8
  , .brCmp .ne 99 7 0
  , .load64 7 41
  , .shr64 7 7 41
  , .brCmp .ne 99 7 36
  , .load64 7 36
  , .and64 12 7 43
  , .shr64 7 7 39
  , .const64 8 0x000200030040
  , .brCmp .ne 99 7 8
  , .brCmp .ult 99 12 1
  , .const64 8 256
  , .brCmp .ugt 99 12 8
  , .brCmp .ugt 99 11 2
  , .sub64 7 2 11
  , .const64 8 192
  , .brCmp .ne 99 7 8
  , .mul64 7 12 36
  , .add64 7 7 10
  , .brCmp .ugt 99 7 2
  -- 3. Scan all ePhnum program headers
  , .const64 13 0
  , .const64 20 0
  , .const64 21 0
  , .const64 22 0
  , .const64 23 0
  , .const64 24 0
  , .label 10
  , .brCmp .uge 20 13 12
  , .mul64 14 13 36
  , .add64 14 14 10
  , .load64 7 14
  , .and64 15 7 42
  , .shr64 16 7 40
  , .brCmp .eq 99 15 44
  , .brCmp .eq 99 15 45
  , .and64 7 16 45
  , .brCmp .eq 99 7 45
  , .add64 9 14 38
  , .load64 17 9
  , .add64 9 14 40
  , .load64 18 9
  , .const64 8 40
  , .add64 9 14 8
  , .load64 19 9
  , .brCmp .ne 14 13 0
  , .brCmp .ne 99 15 1
  , .brCmp .ne 99 17 0
  , .brCmp .ne 99 18 19
  , .brCmp .ult 99 18 37
  , .label 14
  , .brCmp .ne 11 15 1
  , .brCmp .ugt 99 18 19
  , .brCmp .ne 12 16 46
  , .brCmp .ne 12 17 0
  , .brCmp .eq 12 18 0
  , .const64 21 1
  , .label 12
  , .brCmp .eq 15 18 0
  , .brCmp .ugt 99 17 2
  , .sub64 7 2 17
  , .brCmp .ugt 99 18 7
  , .add64 7 17 18
  , .brCmp .ule 15 7 20
  , .mov64 20 7
  , .jmp 15
  , .label 11
  , .brCmp .ne 13 15 48
  , .brCmp .ne 99 16 47
  , .const64 22 1
  , .jmp 15
  , .label 13
  , .brCmp .ne 15 15 49
  , .brCmp .ne 99 23 0
  , .brCmp .ne 99 18 50
  , .mov64 24 17
  , .const64 23 1
  , .label 15
  , .add64 13 13 1
  , .jmp 10
  -- 4. Post-PHDR checks, Section Header Table [0..2], .shstrtab, zero pad, 0xCC sled
  , .label 20
  , .brCmp .ne 99 21 1
  , .brCmp .ne 99 22 1
  , .brCmp .ne 99 23 1
  , .brCmp .ult 99 20 37
  , .brCmp .ugt 99 20 2
  , .brCmp .ugt 99 24 20
  , .sub64 7 20 24
  , .brCmp .ult 99 7 50
  , .const64 8 4095
  , .add64 25 20 8
  , .const64 8 0xFFFFFFFFFFFFF000
  , .and64 25 25 8
  , .brCmp .ugt 99 25 11
  , .const64 13 0
  , .label 21
  , .brCmp .uge 22 13 37
  , .add64 9 11 13
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .add64 13 13 38
  , .jmp 21
  , .label 22
  , .add64 14 11 37
  , .load64 7 14
  , .const64 8 0x0000000100000001
  , .brCmp .ne 99 7 8
  , .add64 9 14 38
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .add64 9 14 39
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .const64 8 24
  , .add64 9 14 8
  , .load64 7 9
  , .brCmp .ne 99 7 25
  , .add64 9 14 40
  , .load64 26 9
  , .const64 8 40
  , .add64 9 14 8
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .add64 9 14 41
  , .load64 7 9
  , .brCmp .ne 99 7 38
  , .add64 9 14 36
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .sub64 7 11 25
  , .brCmp .ugt 99 26 7
  , .add64 27 25 26
  , .const64 8 128
  , .add64 14 11 8
  , .load64 7 14
  , .const64 8 0x000000030000000A
  , .brCmp .ne 99 7 8
  , .add64 9 14 38
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .add64 9 14 39
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .const64 8 24
  , .add64 9 14 8
  , .load64 7 9
  , .brCmp .ne 99 7 27
  , .add64 9 14 40
  , .load64 7 9
  , .const64 8 20
  , .brCmp .ne 99 7 8
  , .const64 8 40
  , .add64 9 14 8
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .add64 9 14 41
  , .load64 7 9
  , .brCmp .ne 99 7 1
  , .add64 9 14 36
  , .load64 7 9
  , .brCmp .ne 99 7 0
  , .const64 8 20
  , .add64 28 27 8
  , .brCmp .ugt 99 28 11
  , .const64 8 7
  , .add64 7 28 8
  , .const64 8 0xFFFFFFFFFFFFFFF8
  , .and64 7 7 8
  , .brCmp .ne 99 7 11
  , .call2 7 27 0 lblLoadU64Unal
  , .const64 8 (w64At shstrtabRef 0)
  , .brCmp .ne 99 7 8
  , .add64 9 27 38
  , .call2 7 9 0 lblLoadU64Unal
  , .const64 8 (w64At shstrtabRef 8)
  , .brCmp .ne 99 7 8
  , .add64 9 27 39
  , .call2 7 9 0 lblLoadU64Unal
  , .and64 7 7 42
  , .const64 8 (w64At shstrtabRef 16)
  , .brCmp .ne 99 7 8
  , .mov64 13 28
  , .label 27
  , .brCmp .uge 28 13 11
  , .load8u 7 13
  , .brCmp .ne 99 7 0
  , .add64 13 13 1
  , .jmp 27
  , .label 28
  , .mov64 13 20
  , .label 25
  , .brCmp .uge 26 13 25
  , .load8u 7 13
  , .brCmp .ne 99 7 51
  , .add64 13 13 1
  , .jmp 25
  -- 5. Verify exact 116-byte PT_NOTE B2M16 provenance header at noteOff
  , .label 26
  , .call2 7 24 0 lblLoadU64Unal
  , .const64 8 0x0000005E00000005
  , .brCmp .ne 99 7 8
  , .add64 9 24 38
  , .call2 7 9 0 lblLoadU64Unal
  , .const64 8 0x4343584943495801
  , .brCmp .ne 99 7 8
  , .add64 9 24 39
  , .call2 7 9 0 lblLoadU64Unal
  , .const64 8 ((w64At provDomainRef 0 &&& 0xFFFFFFFF) <<< 32)
  , .brCmp .ne 99 7 8
  , .const64 8 24
  , .add64 9 24 8
  , .call2 7 9 0 lblLoadU64Unal
  , .const64 8 (w64At provDomainRef 4)
  , .brCmp .ne 99 7 8
  , .add64 9 24 40
  , .call2 7 9 0 lblLoadU64Unal
  , .const64 8 (w64At provDomainRef 12)
  , .brCmp .ne 99 7 8
  , .const64 8 40
  , .add64 9 24 8
  , .call2 7 9 0 lblLoadU64Unal
  , .const64 8 (w64At provDomainRef 20)
  , .brCmp .ne 99 7 8
  , .add64 9 24 41
  , .load8u 7 9
  , .brCmp .ne 99 7 0
  , .add64 9 9 1
  , .load8u 7 9
  , .brCmp .ne 99 7 1
  , .const64 8 114
  , .add64 9 24 8
  , .load8u 7 9
  , .brCmp .ne 99 7 0
  , .add64 9 9 1
  , .load8u 7 9
  , .brCmp .ne 99 7 0
  -- 6. Verify E9 09 [0x00, 0x06] UnifiedBinaryCertV1 header & CRYPTO CHECK #1: B2M16(body)
  , .const64 8 241
  , .brCmp .ult 99 26 8
  , .load64 7 25
  , .and64 8 7 42
  , .const64 9 0x060009E9
  , .brCmp .ne 99 8 9
  , .shr64 29 7 40
  , .const64 8 0xFF
  , .and64 29 29 8
  , .brCmp .ult 99 29 1
  , .brCmp .ugt 99 29 45
  , .add64 9 25 46
  , .call2 31 9 0 lblLoadU64Unal
  , .const64 8 77
  , .sub64 7 26 8
  , .brCmp .ne 99 31 7
  , .add64 30 25 8
  , .mov64 32 27
  , .call2 7 30 31 lblB2m16Root
  , .const64 8 arenaOutRoot
  , .const64 9 13
  , .add64 9 25 9
  , .call2 7 8 9 lblMemEq64
  , .brCmp .ne 99 7 1
  -- 7. CRYPTO CHECK #2: PT_NOTE ixir2 digest == body.publicPropertyClaim
  , .const64 8 50
  , .add64 8 24 8
  , .add64 9 30 37
  , .call2 7 8 9 lblMemEq64
  , .brCmp .ne 99 7 1
  -- 8. UnifiedPayloadV1 policy & framing checks
  , .const64 8 136
  , .add64 9 30 8
  , .load8u 7 9
  , .brCmp .ugt 99 7 1
  , .add64 9 9 1
  , .load8u 7 9
  , .brCmp .ugt 99 7 1
  , .const64 8 146
  , .add64 9 30 8
  , .load8u 7 9
  , .brCmp .ne 99 7 1
  , .const64 8 155
  , .add64 9 30 8
  , .load8u 7 9
  , .brCmp .ne 41 7 0
  , .add64 33 9 1
  , .jmp 42
  , .label 41
  , .brCmp .ne 99 7 1
  , .const64 8 229
  , .add64 7 30 8
  , .brCmp .ugt 99 7 32
  , .add64 9 9 1
  , .load8u 7 9
  , .const64 8 0xE1
  , .brCmp .ne 99 7 8
  , .const64 8 221
  , .add64 33 30 8
  , .label 42
  , .call2 35 33 0 lblLoadU64Unal
  , .add64 34 33 38
  , .brCmp .ugt 99 34 32
  , .sub64 7 32 34
  , .brCmp .ne 99 35 7
  , .brCmp .eq 60 29 1
  , .brCmp .ult 99 35 44
  , .load8u 7 34
  , .const64 8 0xF9
  , .brCmp .ne 99 7 8
  , .add64 9 34 1
  , .load8u 7 9
  , .brCmp .ne 43 29 44
  , .brCmp .ne 99 7 0
  , .jmp 60
  , .label 43
  , .brCmp .ne 99 7 44
  -- 9. CRYPTO CHECK #3: zeroShdr(core) in-place & B2M16(zeroShdr(core)) == body.coreB2m16Root!
  , .label 60
  , .const64 8 40
  , .store64 8 0
  , .const64 8 60
  , .store8 8 0
  , .add64 8 8 1
  , .store8 8 0
  , .add64 8 8 1
  , .store8 8 0
  , .add64 8 8 1
  , .store8 8 0
  , .call2 7 0 20 lblB2m16Root
  , .const64 8 arenaOutRoot
  , .call2 7 8 30 lblMemEq64
  , .brCmp .ne 99 7 1
  -- 9b. CRYPTO CHECK #4 (Pinned Mode): B2M16(zeroShdr(core)) == expectedCoreRoot!
  , .brCmp .eq 80 54 0
  , .const64 8 arenaOutRoot
  , .const64 9 arenaExpectedRoot
  , .call2 7 8 9 lblMemEq64
  , .brCmp .ne 99 7 1
  -- Emit "VERIFY-EXE-STAGE2-B2M16-PINNED-OK\n" (34 bytes) & exit 0
  , .const64 52 0x1F8000
  , .const64 7 0x452D594649524556   -- "VERIFY-E"
  , .store64 52 7
  , .add64 9 52 38
  , .const64 7 0x45474154532D4558   -- "XE-STAGE"
  , .store64 9 7
  , .add64 9 52 39
  , .const64 7 0x2D36314D32422D32   -- "2-B2M16-"
  , .store64 9 7
  , .const64 8 24
  , .add64 9 52 8
  , .const64 7 0x4F2D44454E4E4950   -- "PINNED-O"
  , .store64 9 7
  , .add64 9 52 40
  , .const64 7 0x4B                 -- 'K'
  , .store8 9 7
  , .add64 9 9 1
  , .const64 7 0x0A                 -- '\n'
  , .store8 9 7
  , .const64 8 34
  , .sysWrite 53 52 8
  , .sysExit 0
  -- 10. Unpinned envelope pass! Emit "VERIFY-EXE-STAGE2-B2M16-OK\n" (27 bytes) & exit 0
  , .label 80
  , .const64 52 0x1F8000
  , .const64 7 0x452D594649524556   -- "VERIFY-E"
  , .store64 52 7
  , .add64 9 52 38
  , .const64 7 0x45474154532D4558   -- "XE-STAGE"
  , .store64 9 7
  , .add64 9 52 39
  , .const64 7 0x2D36314D32422D32   -- "2-B2M16-"
  , .store64 9 7
  , .const64 8 24
  , .add64 9 52 8
  , .const64 7 0x4F
  , .store8 9 7
  , .add64 9 9 1
  , .const64 7 0x4B
  , .store8 9 7
  , .add64 9 9 1
  , .const64 7 0x0A
  , .store8 9 7
  , .const64 8 27
  , .sysWrite 53 52 8
  , .sysExit 0
  -- Fail closed: exit 1 (0 bytes stdout)
  , .label 99
  , .sysExit 1 ]

/-- Complete cryptographic Stage-2 `MiniLir` verifier (`verify_exe_b2m16.mlir`). -/
def verifyExeProg : MiniLir.Program :=
  { entryLabel := 0
    insns := verifyExeMainInsns ++ fnLoadU64Unaligned ++ fnMemEq64 ++ b2m16LibSubroutines }

/-! ## Machine-Checked Well-Formedness & Static W^X Compilation Theorems -/

set_option maxRecDepth 4096 in
/-- **THEOREM (`verifyExeMiniLir_wireWF`):** Pure kernel `rfl` proof (`∅` axioms) that
`verifyExeProg` is wire-well-formed (`entryLabel < 4096`, `insns.length ≤ 65535`, all
slots and labels in bounds). -/
theorem verifyExeMiniLir_wireWF : verifyExeProg.wireWF = true := rfl

set_option maxRecDepth 4096 in
private theorem verifyExeProg_compileCheck : programCompileCheck verifyExeProg = true := by
  decide +kernel

/-- **THEOREM (`verifyExeMiniLir_valid_static_wx`):** `MiniLir.compileRef verifyExeProg`
produces a valid zero-libc, static, W^X Linux x86-64 `ET_EXEC` binary (`PT_INTERP = 0`,
`PT_DYNAMIC = 0`, `e_entry = 0x4000E8`), proved strictly `⊆ [propext, Classical.choice, Quot.sound]`
via `IxCC.Bootstrap.compileRef_valid_static_wx`. -/
theorem verifyExeMiniLir_valid_static_wx :
    ∃ elf view,
      MiniLir.compileRef verifyExeProg = some elf ∧
      IxCC.X86.Exe.Read.parse elf = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7) :=
  compileRef_valid_static_wx_of_compileCheck verifyExeProg_compileCheck

end IxCC.Bootstrap.VerifyExeMiniLir
